-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Availability
public import Unisono.Solutions.Adaptive.CodedActions
public import Unisono.Solutions.Adaptive.CodedEvents
public import Unisono.Solutions.Adaptive.CodedRecovery
public import Unisono.Solutions.Adaptive.UnifiedArrivalFloor
import Unisono.Spec.Skips

/-!
# Misses forced by the frames available at a request

Given the incoming position and transport inventory, price the shortage
at minimum pace or the skips needed to jump past a hole. A request can
certify many misses over several callbacks. Different policies can reach
different buffers, so each continuation uses its own positions and arrivals.
-/
@[expose] public noncomputable section

namespace Unisono.Solutions.Tight.Bellman.Buffer
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive (asked_and_held_of_plays asked_step_eq askedNext_monotone
  askedNext_succ_of_asked block_le codedSolution_held_mono mem_block_iff)

section Path

/-- The first noncontinuous step starting in play always pays the
sample charge on the *next* output, even for a jump without a mute. -/
private theorem miss_after_gap {f : ℕ → Option ℝ} {k : ℕ} {x : ℝ} (hx : f k = some x)
    (h : ¬ PlaysContinuously f k) :
    1 ≤ missedAt f (k+1) := by
  cases hy : f (k+1) with
  | none => exact (Unisono.Spec.missedAt_of_none hy).ge
  | some y =>
    rw [missedAt_of_lastPlayed hy (lastPlayed_succ_some hx), trailing_succ_some hx]
    rcases le_or_gt y x with hle | hlt
    · have h₁ : (1 : ℤ) ≤ ⌊1 - (y - x)⌋ :=
        Int.le_floor.mpr (by push_cast; linarith only [hle])
      omega
    have hge : x + 2 ≤ y := not_lt.mp fun h₂ => h ⟨x,y,hx,hy,hlt,h₂⟩
    have h₁ : (1 : ℤ) ≤ ⌊y - x - 1⌋ :=
      Int.le_floor.mpr (by push_cast; linarith only [hge])
    omega

private theorem absent {u x : ℝ} {la n bs : ℕ} {held : ℕ → Bool}
    (h : bufferBarrier u x la n bs held) :
    ∃ edge : ℕ, x + la ≤ edge ∧ (edge : ℝ) < x + la + n * (1-u) ∧ held edge ≠ true := by
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp h
  unfold firstBarrier at hb
  have ht := List.find?_some hb
  obtain ⟨hc,hf⟩ := Bool.and_eq_true_iff.mp ht
  obtain ⟨hl,hh⟩ := Bool.and_eq_true_iff.mp hc
  exact ⟨b*bs, of_decide_eq_true hl, of_decide_eq_true hh, by simpa using hf⟩

/-- The same certificate works for *every* sequence of decisions in
the callback, including speed changes and discontinuous jumps. -/
theorem forced {u x : ℝ} {la n bs i : ℕ} {held : ℕ → Bool} {f : ℕ → Option ℝ}
    (hl : 0 < la) (hw : bufferBarrier u x la n bs held)
    (hx : f i = some x)
    (step : ∀ j < n, ∀ y z, f (i+j) = some y → f (i+j+1) = some z →
      y < z → z < y+2 → |z-y-1| ≤ u)
    (available : ∀ j < n, ∀ z, f (i+j+1) = some z →
      ∀ edge : ℕ, |(edge : ℝ) - z| < la → held edge) :
    ∃ j < n, 1 ≤ missedAt f (i+j+1) := by
  obtain ⟨edge,hstart,hfinish,hmiss⟩ := absent hw
  have ha : (1 : ℝ) ≤ la := by exact_mod_cast (show 1 ≤ la from hl)
  by_contra h
  have inv (j : ℕ) (hj : j ≤ n) :
      ∃ y, f (i+j) = some y ∧ x + j * (1-u) ≤ y ∧ y + la ≤ edge := by
    induction j with
    | zero => exact ⟨x,hx,by simp,hstart⟩
    | succ j ih =>
      obtain ⟨y,hy,hlo,hhi⟩ := ih (Nat.le_of_succ_le hj)
      have cont : PlaysContinuously f (i+j) :=
        Classical.byContradiction fun he => h ⟨j,hj,miss_after_gap hy he⟩
      obtain ⟨y',z,hy',hz,hlt,hup⟩ := cont
      obtain rfl := Option.some.inj (hy'.symm.trans hy)
      have pace := (abs_le.mp (step j hj _ _ hy hz hlt hup)).1
      refine ⟨z,hz,?_,?_⟩
      · rw [Nat.cast_succ, add_mul, one_mul]
        linarith only [hlo,pace]
      by_contra! hb
      exact hmiss (available j hj z hz edge
        (abs_lt.mpr ⟨by linarith only [hup,hhi,ha], by linarith only [hb]⟩))
  obtain ⟨_,_,lo,hi⟩ := inv n le_rfl
  linarith only [hfinish,lo,hi]

/-- The scan stops at the first recovered frame or at the cap. -/
private theorem missing_run (held : ℕ → Bool) (edge limit : ℕ) :
    let w := ((List.range' edge limit).takeWhile fun j => !held j).length
    w ≤ limit ∧ ∀ m, edge ≤ m → m < edge+w → held m ≠ true := by
  induction limit generalizing edge with
  | zero => simp; omega
  | succ n ih =>
    rw [List.range'_succ, List.takeWhile_cons]
    split
    next h =>
      obtain ⟨hn,hm⟩ := ih (edge+1)
      simp only [List.length_cons]
      refine ⟨Nat.succ_le_succ hn, fun m ha hb => ?_⟩
      rcases ha.eq_or_lt with rfl | hlt
      · simpa using h
      exact hm m hlt (by omega)
    simp
    omega

/-- Either the window stays to the left of the hole or it reaches at
least the first frame beyond it. For a fractional position inside the
hole, its integer part is strictly inside the resampling window. -/
private theorem side_of_hole {la edge width : ℕ} {y : ℝ} (hl : 0 < la) (hw : 0 < width)
    (absent : ∀ m : ℕ, edge ≤ m → m < edge+width → ¬ |(m : ℝ) - y| < la) :
    y + la ≤ edge ∨ (edge : ℝ) + width ≤ y := by
  have h1 : (1 : ℝ) ≤ la := by exact_mod_cast hl
  by_contra! h
  rcases lt_or_ge y edge with hlt | hge
  · exact absent edge le_rfl (by omega)
      (abs_lt.mpr ⟨by linarith only [h1,hlt], by linarith only [h]⟩)
  have hy : 0 ≤ y := (Nat.cast_nonneg _).trans hge
  refine absent ⌊y⌋₊ (Nat.le_floor hge) ((Nat.floor_lt hy).mpr ?_) ?_
  · rw [Nat.cast_add]
    exact h.2
  exact abs_lt.mpr ⟨by linarith only [Nat.lt_floor_add_one y,h1],
    by linarith only [Nat.floor_le hy,h1]⟩

/-- On the first jump beyond the hole, the muted slots and additional
skips together pay at least its width. No minimum step is imposed on
a restart. The alternative keeps the last play on the near side. -/
private theorem jump_or_behind {f : ℕ → Option ℝ} {i k edge width la : ℕ} {x : ℝ}
    (hl : 0 < la) (hx : f i = some x) (hi : i ≤ k)
    (start : x + la ≤ edge)
    (side : ∀ j, i < j → j ≤ k → ∀ y, f j = some y →
      y + la ≤ edge ∨ (edge : ℝ) + width ≤ y) :
    missedBefore f (i+1) + width ≤ missedBefore f (k+1) ∨
      ∃ y, lastPlayed f (k+1) = some y ∧ y + la ≤ edge ∧
        missedBefore f (i+1) + trailing f (k+1) ≤ missedBefore f (k+1) := by
  induction k, hi using Nat.le_induction with
  | base =>
    exact .inr ⟨x,lastPlayed_succ_some hx,start,by rw [trailing_succ_some hx,add_zero]⟩
  | succ j hij ih =>
    rcases ih (fun l h₁ h₂ => side l h₁ (Nat.le_succ_of_le h₂)) with hp | ⟨z,hz,hb,hpaid⟩
    · exact .inl (hp.trans (missedBefore_mono f (Nat.le_succ _)))
    rw [missedBefore_succ f (j+1)]
    cases hy : f (j+1) with
    | none =>
      rw [lastPlayed_succ_none hy,trailing_succ_none hy,Unisono.Spec.missedAt_of_none hy]
      exact .inr ⟨z,hz,hb,by omega⟩
    | some y =>
      rcases side _ (Nat.lt_succ_of_le hij) le_rfl y hy with h | h
      · rw [lastPlayed_succ_some hy,trailing_succ_some hy]
        exact .inr ⟨y,rfl,h,by omega⟩
      have h1 : (1 : ℝ) ≤ la := by exact_mod_cast hl
      have hjump : (width : ℤ) ≤ ⌊y - z - 1⌋ :=
        Int.le_floor.mpr (by push_cast; linarith only [h,hb,h1])
      rw [missedAt_of_lastPlayed hy hz]
      exact .inl (by omega)

/-- Sum the minimum-step inequality over a window with a known
incoming play. An isolated mute can also remove a restart step. -/
private theorem progress {f : ℕ → Option ℝ} {s x : ℝ} {i k : ℕ}
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hx : f i = some x) (hi : i ≤ k)
    (hpos : ∀ j y, f j = some y → 0 ≤ y)
    (step : ∀ j y z, f j = some y → f (j+1) = some z → y < z → z < y+2 → y+s ≤ z) :
    x + (k : ℝ)*s + (1+s) * missedBefore f (i+1) ≤
      Arrival.cursor f s k + (i : ℝ)*s + (1+s) * missedBefore f (k+1) := by
  induction k, hi using Nat.le_induction with
  | base => simp only [Arrival.cursor,lastPlayed_succ_some hx,hx,Option.isSome_some,
      ↓reduceIte, Option.getD_some, sub_zero, le_refl]
  | succ j _ ih =>
    rw [Nat.cast_succ,missedBefore_succ f (j+1),Nat.cast_add]
    linarith only [ih, Arrival.cursor_step f hs hpos step hs1 j]

/-- A necessary buffer size for zero further misses from an actual play.
The boundary applies to every earlier play. A change to the previous
position can change the required buffer. -/
theorem preload_lt {f : ℕ → Option ℝ} {s x : ℝ} {i k n : ℕ}
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hx : f i = some x) (hi : i ≤ k)
    (hpos : ∀ j y, f j = some y → 0 ≤ y)
    (step : ∀ j y z, f j = some y → f (j+1) = some z → y < z → z < y+2 → y+s ≤ z)
    (hn : maxPlayed f (k+1) < n) (clean : missedBefore f (k+1) = missedBefore f (i+1)) :
    x + s * ((k : ℝ) - i) < n := by
  have h := progress hs hs1 hx hi hpos step
  rw [clean] at h
  linarith only [h, (Arrival.cursor_le f hs k).trans_lt hn]

private theorem demandCount_le {s a : ℝ} {edge : Option ℕ} {m : ℕ} (hs : 0 < s)
    (h : ∀ n, edge = some n → a < (n : ℝ) + s * m) : demandCount s a edge ≤ m := by
  cases edge with
  | none => exact Nat.zero_le _
  | some n =>
    change (if decide (a - n < (0 : ℝ)) then 0 else ⌊(a - n) / s⌋₊ + 1) ≤ m
    simp only [decide_eq_true_eq]
    split
    · exact Nat.zero_le _
    next hn =>
      have hd : (a - n) / s < (m : ℝ) :=
        (div_lt_iff₀ (by positivity)).mpr (by linarith only [h n rfl])
      exact Nat.cast_lt.mp ((Nat.floor_le (div_nonneg (not_lt.mp hn) (by positivity))).trans_lt hd)

private theorem paceCount_le {s a : ℝ} {edge : Option ℕ} {m : ℕ} (hs : 0 ≤ s)
    (h : ∀ n, edge = some n → a < (n : ℝ) + (1+s) * m) : paceCount s a edge ≤ m :=
  demandCount_le (s := 1+s) (by positivity) h

/-- Charge only positions already reached by this policy. Every charge
is made before the corresponding position becomes a new anchor. -/
def paceScan (f : ℕ → Option ℝ) (s : ℝ) (gate : ℕ → Bool) (edge : ℕ → Option ℕ) :
    ℕ → PaceScan ℝ
  | 0 => ⟨0,0⟩
  | k+1 => (paceScan f s gate edge k).step s k (gate k) (edge k) (f k)

private theorem mark_after {f : ℕ → Option ℝ} {s : ℝ} {k : ℕ} {p : PaceScan ℝ}
    {gate : Bool} {edge : Option ℕ} (hs : 0 ≤ s)
    (hm : p.mark + s*k ≤ Arrival.cursor f s k + (1+s) * missedBefore f (k+1))
    (hp : (p.step s k gate edge (f k)).paid ≤ missedBefore f (k+1)) :
    (p.step s k gate edge (f k)).mark + s*k ≤
      Arrival.cursor f s k + (1+s) * missedBefore f (k+1) := by
  cases h : f k with
  | none => exact hm
  | some x =>
    rw [h] at hp
    change max p.mark (x + (1+s) * (p.step s k gate edge (some x)).paid - s*k) + s*k ≤ _
    rw [← max_add_add_right, sub_add_cancel]
    refine max_le hm ?_
    simp only [Arrival.cursor, lastPlayed_succ_some h, Option.getD_some, h, Option.isSome_some,
      ↓reduceIte, sub_zero]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hp) (by positivity)) _

/-- A mark a is prepaid up to a + s k by the current position and
the prefix's actual miss count. This invariant lets a single maximum
cover all previous rendered anchors without adding overlapping bills. -/
theorem paceScan_le (f : ℕ → Option ℝ) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hpos : ∀ j y, f j = some y → 0 ≤ y)
    (step : ∀ j y z, f j = some y → f (j+1) = some z → y < z → z < y+2 → y+s ≤ z)
    (gate : ℕ → Bool) (hg : ∀ k, gate k → f k = none) (edge : ℕ → Option ℕ)
    (he : ∀ k n, edge k = some n → maxPlayed f (k+1) < n) (K : ℕ) :
    (paceScan f s gate edge K).paid ≤ missedBefore f K := by
  suffices ∀ k, (paceScan f s gate edge k).paid ≤ missedBefore f k ∧
      (paceScan f s gate edge k).mark + s*k ≤
        Arrival.cursor f s k + (1+s) * missedBefore f (k+1) from (this K).1
  intro k
  induction k with
  | zero =>
    refine ⟨Nat.zero_le _, ?_⟩
    rw [paceScan, Nat.cast_zero, mul_zero, zero_add, missedBefore_succ,
      show missedBefore f 0 = 0 from Finset.sum_range_zero _, zero_add]
    cases h : f 0 with
    | none =>
      rw [Unisono.Spec.missedAt_of_none h]
      simp [Arrival.cursor, h, lastPlayed]
    | some x =>
      simp only [Arrival.cursor, lastPlayed_succ_some h, Option.getD_some, h,
        Option.isSome_some, ↓reduceIte, sub_zero]
      exact add_nonneg (hpos _ _ h) (by positivity)
  | succ k ih =>
    obtain ⟨hc,hm⟩ := ih
    rw [paceScan]
    have hp : ((paceScan f s gate edge k).step s k (gate k) (edge k) (f k)).paid ≤
        missedBefore f (k+1) := by
      refine max_le ?_ (paceCount_le (a := (paceScan f s gate edge k).mark + s*k) hs ?_)
      · rw [missedBefore_succ]
        refine Nat.add_le_add hc ?_
        cases h : gate k with
        | false => exact Nat.zero_le _
        | true => rw [Unisono.Spec.missedAt_of_none (hg _ h)]; exact le_rfl
      · intro n hn
        exact hm.trans_lt (add_lt_add_left ((Arrival.cursor_le f hs k).trans_lt (he k n hn)) _)
    refine ⟨hp, ?_⟩
    have ha := mark_after hs hm hp
    rw [Nat.cast_succ, missedBefore_succ f (k+1), Nat.cast_add]
    linarith only [ha, Arrival.cursor_step f hs hpos step hs1 k]

/-- On an advancing stretch, the only lost steps are the silent slots.
On a short or backward step the shared kernel starts another stretch. -/
def forwardScan (f : ℕ → Option ℝ) (s : ℝ) (gate : ℕ → Bool) (edge : ℕ → Option ℕ) :
    ℕ → PaceScan ℝ
  | 0 => ⟨0,0⟩
  | k+1 => (forwardScan f s gate edge k).forward s k (gate k) (edge k) (lastPlayed f k) (f k)

private def silentSlots (f : ℕ → Option ℝ) (k : ℕ) : ℕ :=
  ∑ i ∈ range k, (f i).isNone.toNat

private theorem silentSlots_eq (f : ℕ → Option ℝ) (k : ℕ) :
    (silentSlots f k : ℝ) = Gap.mutes k f := by
  rw [silentSlots, Nat.cast_sum, Gap.mutes]
  refine sum_congr rfl fun i _ => ?_
  cases h : f i <;> simp only [Gap.mute,h,Option.isSome_none,Option.isSome_some,
    Option.isNone_some,Option.isNone_none,Bool.toNat_true,Bool.toNat_false,
    Nat.cast_zero,Nat.cast_one,Bool.false_eq_true,↓reduceIte]

private theorem forward_paid {s : ℝ} {k m : ℕ} {p : PaceScan ℝ} {forced : Bool}
    {edge : Option ℕ} (out : Option ℝ) (hs : 0 < s) (hp : p.paid + forced.toNat ≤ m)
    (h : ∀ n, edge = some n → p.mark + s*k < (n : ℝ) + s*m) :
    (p.charge s s k forced edge out).paid ≤ m :=
  max_le hp (demandCount_le hs h)

private def nextPosition (s : ℝ) (prev : Option ℝ) : ℝ :=
  prev.elim 0 (· + s)

private theorem forward_play {s y : ℝ} {k m : ℕ} {p : PaceScan ℝ} {edge : Option ℕ}
    (hs : 0 < s) (hp : p.paid ≤ m) (ha : p.mark + s*k ≤ y + s*m)
    (he : ∀ n, edge = some n → y < n) :
    let q := p.charge s s k false edge (some y)
    q.paid ≤ m ∧ q.mark + s*(↑(k+1) : ℝ) ≤ y + s + s*m := by
  intro q
  have hq : q.paid ≤ m := forward_paid _ hs hp fun n hn =>
    ha.trans_lt (add_lt_add_left (he n hn) _)
  refine ⟨hq,?_⟩
  change max p.mark (y + s*q.paid - s*k) + _ ≤ _
  rw [Nat.cast_succ, ← max_add_add_right]
  exact max_le (by linarith only [ha])
    (by linarith only [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hq : (q.paid : ℝ) ≤ m) hs.le])

private theorem forward_step {s : ℝ} {k m : ℕ} {p : PaceScan ℝ} {edge : Option ℕ}
    {forced : Bool} {prev out : Option ℝ} (hs : 0 < s)
    (hp : p.paid ≤ m) (ha : p.mark + s*k ≤ nextPosition s prev + s*m)
    (hpos : ∀ y, out = some y → 0 ≤ y) (hg : forced → out = none)
    (he : ∀ n, edge = some n → (out.or prev).getD 0 < n) :
    let q := p.forward s k forced edge prev out
    let b := m + out.isNone.toNat
    q.paid ≤ b ∧ q.mark + s*(↑(k+1) : ℝ) ≤ nextPosition s (out.or prev) + s*b := by
  cases out with
  | none =>
    change (p.forward s k forced edge prev none).paid ≤ m+1 ∧
      (p.forward s k forced edge prev none).mark + _ ≤ nextPosition s prev + s*(↑(m+1) : ℝ)
    have eq : p.forward s k forced edge prev none = p.charge s s k forced edge none := by
      cases prev <;> rfl
    rw [eq]
    refine ⟨forward_paid _ hs (Nat.add_le_add hp (by cases forced <;> decide)) ?_,?_⟩
    · intro n hn
      have h := he n hn
      change prev.getD 0 < n at h
      have hx : nextPosition s prev ≤ prev.getD 0 + s := by
        cases prev with
        | none => exact (zero_add s).symm ▸ hs.le
        | some => exact le_rfl
      rw [Nat.cast_succ]
      linarith only [ha,hx,h]
    · change p.mark + _ ≤ _
      rw [Nat.cast_succ,Nat.cast_succ]
      linarith only [ha]
  | some y =>
    have hf : forced = false := Bool.eq_false_iff.mpr fun h => by cases hg h
    subst forced
    have hy : ∀ n, edge = some n → y < n := he
    change (p.forward s k false edge prev (some y)).paid ≤ m ∧
      (p.forward s k false edge prev (some y)).mark + _ ≤ y + s + s*m
    cases prev with
    | none =>
      change p.mark + s*k ≤ 0 + s*m at ha
      exact forward_play hs hp (ha.trans (add_le_add_left (hpos y rfl) _)) hy
    | some x =>
      change p.mark + s*k ≤ x + s + s*m at ha
      by_cases hd : y < x + s
      · rw [show p.forward s k false edge (some x) (some y) =
            ⟨p.paid,y + s*p.paid - s*k⟩ from ite_eq_left (decide_eq_true hd)]
        refine ⟨hp,?_⟩
        change y + s*p.paid - s*k + _ ≤ _
        rw [Nat.cast_succ]
        linarith only [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hp : (p.paid : ℝ) ≤ m) hs.le]
      rw [show p.forward s k false edge (some x) (some y) =
          p.charge s s k false edge (some y) from ite_eq_right (mt of_decide_eq_true hd)]
      exact forward_play hs hp (ha.trans (add_le_add_left (le_of_not_gt hd) _)) hy

/-- No restriction on how a competitor resumes. Only intervals with
observed progress can extend the demand from an earlier position. -/
theorem forwardScan_le (f : ℕ → Option ℝ) {s : ℝ} (hs : 0 < s)
    (hpos : ∀ j y, f j = some y → 0 ≤ y)
    (gate : ℕ → Bool) (hg : ∀ k, gate k → f k = none) (edge : ℕ → Option ℕ)
    (he : ∀ k n, edge k = some n → maxPlayed f (k+1) < n) (K : ℕ) :
    ((forwardScan f s gate edge K).paid : ℝ) ≤ Gap.mutes K f := by
  rw [← silentSlots_eq, Nat.cast_le]
  suffices ∀ k, (forwardScan f s gate edge k).paid ≤ silentSlots f k ∧
      (forwardScan f s gate edge k).mark + s*k ≤ nextPosition s (lastPlayed f k) +
        s * silentSlots f k from (this K).1
  intro k
  induction k with
  | zero => simp [forwardScan, silentSlots, nextPosition, lastPlayed]
  | succ k ih =>
    have eq : lastPlayed f (k+1) = (f k).or (lastPlayed f k) := by
      rw [lastPlayed]
      cases f k <;> rfl
    have hm : silentSlots f (k+1) = silentSlots f k + (f k).isNone.toNat := sum_range_succ _ _
    rw [forwardScan,hm,eq]
    exact forward_step hs ih.1 ih.2 (hpos k) (hg k) fun n hn => by
      rw [← eq]
      exact (getD_lastPlayed_le_maxPlayed f _).trans_lt (he k n hn)

private theorem demandCount_strict {s a : ℝ} (hs : 0 < s) (n : ℕ) :
    a < n + s * demandCount s a (some n) := by
  change a < n + s * (↑(if decide (a - n < (0 : ℝ)) then 0 else ⌊(a-n)/s⌋₊+1 : ℕ) : ℝ)
  simp only [decide_eq_true_eq]
  split
  next h => simpa only [Nat.cast_zero,mul_zero,add_zero] using (sub_neg.mp h)
  rw [Nat.cast_succ,mul_comm s]
  exact sub_lt_iff_lt_add'.mp ((div_lt_iff₀ hs).mp (Nat.lt_floor_add_one _))

/-- With a minimum advance, the initial projection from zero and
every rendered position survive until the deadline. Earlier shortages
can only add to the credit at a new anchor. -/
theorem forwardScan_preload_lt (f : ℕ → Option ℝ) {s : ℝ} (hs : 0 < s)
    (advance : ∀ ⦃i j : ℕ⦄ ⦃x y : ℝ⦄, i < j → f i = some x → f j = some y → x+s ≤ y)
    (gate : ℕ → Bool) (edge : ℕ → Option ℕ) {k n K : ℕ} (hk : k < K) (he : edge k = some n) :
    let q := forwardScan f s gate edge
    let ceiling := n + s * (q K).paid
    s*k < ceiling ∧ ∀ i < k, ∀ x, f i = some x →
      x + s * ((k : ℝ)-i) + s * (q (i+1)).paid < ceiling := by
  intro q ceiling
  have step (j : ℕ) :
      q (j+1) = (q j).charge s s j (gate j) (edge j) (f j) := by
    dsimp only [q]
    rw [forwardScan]
    cases hl : lastPlayed f j with
    | none => cases f j <;> rfl
    | some y =>
      cases hy : f j with
      | none => rfl
      | some z =>
        obtain ⟨ht,h⟩ := lastPlayed_some hl
        have ha := advance (by omega) h hy
        exact ite_eq_right (mt of_decide_eq_true (not_lt.mpr ha))
  have paid : Monotone (fun j => (q j).paid) := by
    refine monotone_nat_of_le_succ fun j => ?_
    rw [step]
    exact le_max_of_le_left (Nat.le_add_right ..)
  have mark : Monotone (fun j => (q j).mark) := by
    refine monotone_nat_of_le_succ fun j => ?_
    rw [step]
    cases f j with
    | none => exact le_rfl
    | some => exact le_max_left ..
  have hd : demandCount s ((q k).mark + s*k) (some n) ≤ (q K).paid := by
    refine le_trans ?_ (paid (show k+1 ≤ K from hk))
    dsimp only
    rw [step k,he]
    exact le_max_right ..
  have h := (demandCount_strict (a := (q k).mark + s*k) hs n).trans_le
    (add_le_add_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) hs.le) _)
  constructor
  · have h0 : 0 ≤ (q k).mark := mark (Nat.zero_le k)
    exact (le_add_of_nonneg_left h0).trans_lt h
  intro i hi x hx
  have ha : x + s * (q (i+1)).paid - s*i ≤ (q k).mark := by
    refine le_trans ?_ (mark (show i+1 ≤ k from hi))
    dsimp only
    rw [step i,hx]
    exact le_max_right ..
  change x + s * ((k : ℝ)-i) + s * (q (i+1)).paid < n + s * (q K).paid
  linarith only [ha,h]

private theorem held_back {f : ℕ → Option ℝ} {s x : ℝ} {i k la edge width : ℕ}
    (hl : 0 < la) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hx : f i = some x) (hi : i ≤ k)
    (hpos : ∀ j y, f j = some y → 0 ≤ y)
    (step : ∀ j y z, f j = some y → f (j+1) = some z → y < z → z < y+2 → y+s ≤ z)
    (start : x + la ≤ edge)
    (hw : width ≤ ⌈(x + la + ((k-i : ℕ) : ℝ)*s - edge) / (1+s)⌉₊)
    (outside : ∀ j, i < j → j ≤ k → ∀ y, f j = some y →
      ∀ m : ℕ, edge ≤ m → m < edge+width → ¬ |(m : ℝ) - y| < la) :
    missedBefore f (i+1) + width ≤ missedBefore f (k+1) := by
  have hm := missedBefore_mono f (Nat.succ_le_succ hi)
  by_cases h : width = 0
  · rwa [h, add_zero]
  rcases jump_or_behind hl hx hi start (fun j ha hb y hy =>
    side_of_hole hl (Nat.pos_of_ne_zero h) (outside j ha hb y hy)) with paid | ⟨z,hz,hb,_⟩
  · exact paid
  have he : Arrival.cursor f s k + la ≤ edge := by
    rw [Arrival.cursor,hz,Option.getD_some]
    split <;> linarith only [hb,hs]
  suffices width ≤ missedBefore f (k+1) - missedBefore f (i+1) by omega
  refine hw.trans (Nat.ceil_le.mpr ((div_le_iff₀ (by positivity)).mpr ?_))
  rw [Nat.cast_sub hi,Nat.cast_sub hm]
  linarith only [he, progress hs hs1 hx hi hpos step]

/-- From one rendered position, any future sequence using the frames
available at the last request pays at least this much, including
sequences which replay audio or jump beyond the unavailable frames. -/
theorem shortage_le {f : ℕ → Option ℝ} {x u : ℝ} {i k la bs : ℕ} {held : ℕ → Bool}
    (hl : 0 < la) (hx : f i = some x) (hi : i ≤ k)
    (hpos : ∀ j y, f j = some y → 0 ≤ y)
    (step : ∀ j y z, f j = some y → f (j+1) = some z → y < z → z < y+2 → |z-y-1| ≤ u)
    (available : ∀ j, i < j → j ≤ k → ∀ y, f j = some y →
      ∀ m : ℕ, |(m : ℝ) - y| < la → held m) :
    missedBefore f (i+1) + bufferShortage u x la (k-i) bs held ≤ missedBefore f (k+1) := by
  have hm := missedBefore_mono f (Nat.succ_le_succ hi)
  unfold bufferShortage
  split
  case isFalse => exact hm
  next hu =>
    obtain ⟨hu₀,hu₁⟩ := Bool.and_eq_true_iff.mp hu
    have hs0 : 0 ≤ 1-u := sub_nonneg.mpr (of_decide_eq_true hu₁)
    have hs1 : 1-u ≤ 1 := sub_le_self _ (of_decide_eq_true hu₀)
    cases hb : firstBarrier u x la (k-i) bs held with
    | none => exact hm
    | some b =>
      unfold firstBarrier at hb
      have htest := List.find?_some hb
      have hstart : x + la ≤ (↑(b*bs) : ℝ) := of_decide_eq_true
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp htest).1).1
      let limit := ⌈(x + la + ((k-i : ℕ) : ℝ)*(1-u) - ↑(b*bs)) / (1+(1-u))⌉₊
      obtain ⟨hw,ha⟩ := missing_run held (b*bs) limit
      simp only [ceilSlots_eq]
      refine held_back hl hs0 hs1 hx hi hpos ?_ hstart hw ?_
      · intro j y z hy hz hyz hzy
        linarith only [(abs_le.mp (step j y z hy hz hyz hzy)).1]
      · intro j h₁ h₂ y hy m hm₁ hm₂ hm
        exact ha m hm₁ hm₂ (available j h₁ h₂ y hy m hm)

variable {H : Type} {R : ℕ} {M : Type} [DecidableEq H] (σ : CodedSolution H R M)
  (w : World H R) (la : ℕ+) (r : Fin R) (u : ℝ) (bs K : ℕ)

local notation "d" => w.speaker r
local notation "play" => σ.plays w la r

/-- Output i immediately precedes a fully accrued, timely callback.
Use the transport's held frames at that request, including any decoded
FEC. The receiver's smaller cache could be missing further frames. -/
def blocked (i : ℕ) : Prop :=
  ∃ b q x, (d).first b = i+1 ∧ (d).first (b+1) ≤ K ∧ (d).asked b < (d).out (i+1) ∧
    (play) i = some x ∧
    (σ.states w la q).askedNext r = b ∧
    earliest ((σ.states w la q).toState.key w) (σ.states w la q).toState.due = some (.asked r b) ∧
    bufferBarrier u x la.val ((d).first (b+1) - (i+1)) bs
      (fun edge => decide (edge ∈ (σ.states w la q).held (w.host r)))

def blocks : Finset ℕ := (range K).filter (blocked σ w la r u bs K)

private theorem witness (hs : σ.WithinStep w la u) {i : ℕ}
    (h : blocked σ w la r u bs K i) :
    ∃ k, k+1 < K ∧ 1 ≤ missedAt (play) (k+1) ∧
      ∃ b, (d).first b = i+1 ∧ k+1 ∈ (d).block b ∧ ¬callbackClosed (d) (k+1) := by
  obtain ⟨b,q,x,hb,hK,ht,hx,hq,he,hw⟩ := h
  let n := (d).first (b+1) - (i+1)
  have mem (j) (hj : j < n) : i+j+1 ∈ (d).block b := by
    rw [mem_block_iff,hb]
    unfold n at hj
    omega
  have ha (j) (hj : j < n) (z : ℝ) (hz : (play) (i+j+1) = some z)
      (edge : ℕ) (hedge : |(edge : ℝ) - z| < (la : ℕ)) :
      decide (edge ∈ (σ.states w la q).held (w.host r)) = true := by
    obtain ⟨b',q',hm,hq',he',_,hg⟩ := asked_and_held_of_plays σ w la hz
    have eq : b' = b := le_antisymm (block_le hm (mem j hj) le_rfl) (block_le (mem j hj) hm le_rfl)
    rw [eq] at hq' he'
    have eq' := asked_step_eq σ w la hq' he' hq he
    subst q'
    exact decide_eq_true (hg edge hedge)
  obtain ⟨j,hj,hm⟩ := forced la.pos hw hx (fun j _ => hs r (i+j)) ha
  have hmj := mem j hj
  refine ⟨i+j, ((mem_block_iff ..).mp hmj).2.trans_le hK,hm,b,hb,hmj,?_⟩
  have hk := (d).mem_blockOf (i+j+1)
  have eq : (d).blockOf (i+j+1) = b :=
    le_antisymm (block_le hk hmj le_rfl) (block_le hmj hk le_rfl)
  unfold callbackClosed
  rw [eq]
  have ho : i+1 ≤ i+j+1 := by omega
  exact fun hl => (ht.trans_le ((d).out_strictMono.monotone ho)).not_ge (of_decide_eq_true hl)

/-- Missed deadlines are disjoint from the charged slots of timely callbacks. -/
def late (dev : PlaybackDevice) (K : ℕ) : ℕ :=
  ∑ k ∈ range K, if callbackClosed dev k then 1 else 0

/-- All frames held by the transport when the device requests b.
If the request is never processed, this test claims no shortage. -/
def inventory (b edge : ℕ) : Bool :=
  decide (∀ q, (σ.states w la q).askedNext r = b →
    earliest ((σ.states w la q).toState.key w) (σ.states w la q).toState.due = some (.asked r b) →
    edge ∈ (σ.states w la q).held (w.host r))

/-- Advance at completed callbacks only. The anchor is the last
rendered position at a callback boundary, never an issued command. -/
def scan : ℕ → BufferScan ℝ
  | 0 => {}
  | b+1 =>
    let endSlot := (d).first (b+1) - 1
    (scan b).step u la.val bs endSlot (late (d) ((d).first (b+1)))
      (inventory σ w la r b) ((play) endSlot)

/-- Take the stronger count beyond late slots. A shortage and a
one-callback barrier can refer to the very same missed output. -/
def extra : ℕ :=
  max (blocks σ w la r u bs K).card (scan σ w la r u bs ((d).blockOf K)).extra

/-- An earlier output cannot use a frame still absent at this
request. Requests of the same device are ordered even at tied times. -/
private theorem played_inventory {b j : ℕ} {y : ℝ} (hj : j < (d).first (b+1))
    (hy : (play) j = some y) (m : ℕ) (hm : |(m : ℝ) - y| < (la : ℕ)) :
    inventory σ w la r b m := by
  obtain ⟨b',q',hblock,hq',_,_,hh⟩ := asked_and_held_of_plays σ w la hy
  have hbb : b' ≤ b := by
    by_contra! h
    exact hj.not_ge (((d).first_strictMono.monotone h).trans ((mem_block_iff ..).mp hblock).1)
  apply decide_eq_true
  intro q _ hq
  have hqq : q' ≤ q := by
    by_contra! h
    have ht := askedNext_monotone σ w la r (show q+1 ≤ q' from h)
    dsimp only at ht
    rw [askedNext_succ_of_asked σ w la hq,hq'] at ht
    omega
  exact codedSolution_held_mono σ w la (w.host r) hqq (hh m hm)

/-- Additional late slots do not spend the credit for earlier shortages. -/
private theorem carry {i k v : ℕ} (hi : i ≤ k)
    (hv : late (d) i + v ≤ missedBefore (play) i) :
    late (d) k + v ≤ missedBefore (play) k := by
  induction k, hi using Nat.le_induction with
  | base => exact hv
  | succ j _ ih =>
    rw [missedBefore_succ]
    unfold late at ih ⊢
    rw [sum_range_succ]
    split
    next h =>
      rw [Unisono.Spec.missedAt_of_none (callbackClosed_none la σ w r j h)]
      omega
    omega

/-- At every completed callback the paid count is justified. The
snapshot only carries a price through the slot that actually played. -/
private def valid (p : BufferScan ℝ) (N : ℕ) : Prop :=
  late (d) N + p.extra ≤ missedBefore (play) N ∧
    ∀ i x paid, p.anchor = some (i,x,paid) →
      i < N ∧ (play) i = some x ∧ paid ≤ missedBefore (play) (i+1)

private theorem scan_valid (hs : σ.WithinStep w la u) (b : ℕ) :
    valid σ w la r (scan σ w la r u bs b) ((d).first b) := by
  induction b with
  | zero =>
    rw [(d).first_zero]
    simp [valid,scan,late,missedBefore]
  | succ b ih =>
    let p := scan σ w la r u bs b
    let k := (d).first (b+1) - 1
    have hlt : (d).first b < (d).first (b+1) := (d).first_strictMono (Nat.lt_succ_self b)
    have hk : k+1 = (d).first (b+1) := by unfold k; omega
    have hkeep := carry σ w la r hlt.le ih.1
    have enough : late (d) ((d).first (b+1)) + (scan σ w la r u bs (b+1)).extra ≤
        missedBefore (play) ((d).first (b+1)) := by
      rw [scan]
      simp only [BufferScan.step]
      cases hp : (scan σ w la r u bs b).anchor with
      | none => exact hkeep
      | some v =>
        obtain ⟨i,x,paid⟩ := v
        obtain ⟨hi,hx,hpaid⟩ := ih.2 i x paid hp
        have hs' := shortage_le (k := k) (bs := bs) (held := inventory σ w la r b)
          la.pos hx (by omega) (fun _ _ hy => σ.nonneg_of_plays w la hy) (hs r)
          (fun j _ hj _ hy => played_inventory σ w la r (by omega : j < (d).first (b+1)) hy)
        rw [hk] at hs'
        change late (d) _ + max p.extra (paid + bufferShortage u x la.val (k-i) bs
          (inventory σ w la r b) - late (d) ((d).first (b+1))) ≤ _
        change late (d) _ + p.extra ≤ _ at hkeep
        omega
    refine ⟨enough,?_⟩
    intro i x paid ha
    rw [scan] at ha
    simp only [BufferScan.step] at ha
    split at ha
    next y hy =>
      simp only [Option.some.injEq, Prod.mk.injEq] at ha
      obtain ⟨rfl,rfl,rfl⟩ := ha
      refine ⟨by omega,hy,?_⟩
      rw [show (d).first (b+1) - 1 + 1 = (d).first (b+1) from hk]
      exact enough
    obtain ⟨hi,hx,hpaid⟩ := ih.2 i x paid ha
    exact ⟨hi.trans hlt,hx,hpaid⟩

/-- The scan can finish in a partial callback. Count its late slots
but use no new shortage until the full callback is in the prefix. -/
theorem scan_le (hs : σ.WithinStep w la u) :
    late (d) K + (scan σ w la r u bs ((d).blockOf K)).extra ≤ missedBefore (play) K :=
  carry σ w la r ((mem_block_iff ..).mp ((d).mem_blockOf K)).1
    (scan_valid σ w la r u bs hs _).1

/-- Distinct timely callbacks witness distinct misses. -/
theorem counts (hs : σ.WithinStep w la u) :
    late (d) K + (blocks σ w la r u bs K).card ≤ ∑ k ∈ range K, missedAt (play) k := by
  let I := blocks σ w la r u bs K
  have hex (i) (h : i ∈ I) := witness σ w la r u bs K hs (mem_filter.mp h).2
  choose! j hj using hex
  have inj : Set.InjOn j I := by
    intro i hi i' hi' heq
    obtain ⟨b,hb,h,_⟩ := (hj i hi).2.2
    obtain ⟨b',hb',h',_⟩ := (hj i' hi').2.2
    rw [heq] at h
    have eq : b = b' := le_antisymm (block_le h h' le_rfl) (block_le h' h le_rfl)
    subst b'
    omega
  have h1 : I.card = ∑ _ ∈ I, (1 : ℕ) := by simp
  rw [show blocks σ w la r u bs K = I from rfl, h1]
  let openMiss (k : ℕ) := if callbackClosed (d) k then 0 else missedAt (play) k
  have splitBill : late (d) K + ∑ k ∈ range K, openMiss k = ∑ k ∈ range K, missedAt (play) k := by
    rw [late, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    unfold openMiss
    split
    · rename_i h
      rw [Unisono.Spec.missedAt_of_none (callbackClosed_none la σ w r k h),add_zero]
    exact zero_add _
  refine (Nat.add_le_add_left ?_ _).trans_eq splitBill
  refine sum_le_sum_of_injOn (fun i => j i + 1)
    (fun _ hi _ hi' he => inj hi hi' (Nat.succ.inj he)) ?_ ?_ (fun _ _ _ => Nat.zero_le _)
  · intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (hj i hi).1
  intro i hi
  obtain ⟨_,_,_,ho⟩ := (hj i hi).2.2
  rw [show openMiss (j i + 1) = missedAt (play) (j i + 1) from ite_eq_right ho]
  exact (hj i hi).2.1

theorem extra_le (hs : σ.WithinStep w la u) :
    late (d) K + extra σ w la r u bs K ≤ missedBefore (play) K := by
  rw [extra, add_max]
  exact max_le (counts σ w la r u bs K hs) (scan_le σ w la r u bs K hs)

theorem bill_le (c : Weights) (hs : σ.WithinStep w la u) :
    bufferBill (c.missed : ℝ) (late (d) K) (extra σ w la r u bs K) ≤
      Gap.bill K c.missed (play) := by
  have hm := extra_le σ w la r u bs K hs
  change (c.missed : ℝ) * late (d) K +
    (c.missed : ℝ) * extra σ w la r u bs K ≤ _
  unfold Gap.bill
  rw [← mul_add, ← Nat.cast_add, ← Nat.cast_sum]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) c.missed.coe_nonneg

end Path

set_option linter.concreteInstances false
variable [pop : WorldPrior ℝ] [TimingSupport pop] {H : Type} {R : ℕ} [DecidableEq H]
  (dep : Deployment H R) (la : ℕ+) (c : Weights) (u : ℝ)
  {M : Type} (σ : CodedSolution H R M)
local notation "W" => unifiedWorld dep

open Unisono.Solutions.Adaptive.UnifiedBoundKernel (lookaheadStart)

/-- Choose the first lookahead boundary whose source block could
not be used in any of the first k+1 output slots. The times need
not be monotone across regime changes. -/
def boundary (T : Time) (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) : Option ℕ :=
  let n := lookaheadStart (dep.devBlockSize none) la.val
  let closed := fun b =>
    let t := Arrival.usableAt dep p r (Arrival.handover dep p la (n b)) T
    n b ≠ 0 ∧ n b < (Arrival.captured dep p T).card ∧
      k < min (speakerSampleCount dep p r T) (speakerSampleCount dep p r t)
  if h : ∃ b, closed b then some (n (Nat.find h)) else none

private theorem boundary_lt (T : Time) (p : UnifiedSpace H R) (r : Fin R)
    (hstar : σ.CarriesFramesOn fun i j => i = dep.sender ∨ j = dep.sender)
    (k n : ℕ) (h : boundary dep la T p r k = some n) :
    maxPlayed (σ.plays ((W) p) la r) (k+1) < n := by
  unfold boundary at h
  dsimp only at h
  split at h
  next hex =>
    cases Option.some.inj h
    obtain ⟨hn,_,hk⟩ := Nat.find_spec hex
    exact (maxPlayed_mono _ (Nat.succ_le_of_lt hk)).trans_lt
      (Arrival.before_usable dep p la r σ hstar T hn)
  contradiction

/-- Physical deadlines constrain all alternative transmission schedules.
Each continuation still enters the scan with its own playback positions. -/
def paceMisses (T : Time) (p : UnifiedSpace H R) (r : Fin R) : ℕ :=
  if 0 ≤ u ∧ u ≤ 1 then
    (paceScan (σ.plays ((W) p) la r) (1-u) (Arrival.forcedAt dep p la r T)
      (boundary dep la T p r) (speakerSampleCount dep p r T)).paid
  else 0

theorem paceMisses_le (T : Time) (p : UnifiedSpace H R) (r : Fin R)
    (hstar : σ.CarriesFramesOn fun i j => i = dep.sender ∨ j = dep.sender)
    (hs : σ.WithinStep ((W) p) la u) :
    paceMisses dep la u σ T p r ≤
      missedBefore (σ.plays ((W) p) la r) (speakerSampleCount dep p r T) := by
  unfold paceMisses
  split
  next hu =>
    refine paceScan_le _ (sub_nonneg.mpr hu.2) (sub_le_self _ hu.1)
      (fun _ _ hy => σ.nonneg_of_plays _ _ hy) ?_ _
      (Arrival.forced_none dep p la r σ hstar T) _ (boundary_lt dep la σ T p r hstar) _
    intro j x y hx hy hxy hyx
    linarith only [(abs_le.mp (hs r j x y hx hy hxy hyx)).1]
  exact Nat.zero_le _

/-- Silent slots certified by the physical deadlines, using each
continuation's rendered positions and restarting after a short step. -/
def forwardMutes (T : Time) (p : UnifiedSpace H R) (r : Fin R) : ℕ :=
  if 0 ≤ u ∧ u < 1 then
    (forwardScan (σ.plays ((W) p) la r) (1-u) (Arrival.forcedAt dep p la r T)
      (boundary dep la T p r) (speakerSampleCount dep p r T)).paid
  else 0

theorem forwardMutes_le (T : Time) (p : UnifiedSpace H R) (r : Fin R)
    (hstar : σ.CarriesFramesOn fun i j => i = dep.sender ∨ j = dep.sender) :
    (forwardMutes dep la u σ T p r : ℝ) ≤
      Gap.mutes (speakerSampleCount dep p r T) (σ.plays ((W) p) la r) := by
  unfold forwardMutes
  split
  next hu =>
    exact forwardScan_le _ (sub_pos.mpr hu.2) (fun _ _ hy => σ.nonneg_of_plays _ _ hy) _
      (Arrival.forced_none dep p la r σ hstar T) _ (boundary_lt dep la σ T p r hstar) _
  rw [Nat.cast_zero]
  exact Finset.sum_nonneg fun _ _ => ite_nonneg le_rfl zero_le_one

open Unisono.Solutions.Adaptive.UnifiedAlgKernel in
/-- The implemented receiver retains every anchor, including across
resumptions and late callbacks. The boundary and both prefix counts
use the same physical horizon. -/
theorem receiver_preload_lt (kn : TightKnobs ℝ) (hk : TightKnobsValid kn)
    (T : Time) (p : UnifiedSpace H R) (r : Fin R) {k n : ℕ}
    (ht : k < speakerSampleCount dep p r T)
    (he : boundary dep la T p r k = some n) :
    let σ := unifiedTightSolution dep la c kn
    let s := 1-kn.speedBound
    let f := σ.plays ((W) p) la r
    let credit := forwardScan f s (Arrival.forcedAt dep p la r T) (boundary dep la T p r)
    let ceiling := n + s * forwardMutes dep la kn.speedBound σ T p r
    s*k < ceiling ∧ ∀ i < k, ∀ x, f i = some x →
      x + s * ((k : ℝ)-i) + s * (credit (i+1)).paid < ceiling := by
  dsimp only [forwardMutes]
  rw [ite_eq_left ⟨hk.speedBound_nonneg,hk.speedBound_lt_one⟩]
  exact forwardScan_preload_lt _ (sub_pos.mpr hk.speedBound_lt_one)
    (fun {_ _ _ _} => unifiedTightSolution_plays_advance dep la c kn
      hk.speedBound_nonneg hk.speedBound_lt_one ((W) p) la r) _ _ ht he

private theorem forward_bill (T : Time) (p : UnifiedSpace H R) (r : Fin R)
    (hstar : σ.CarriesFramesOn fun i j => i = dep.sender ∨ j = dep.sender) :
    (c.missed : ℝ) * forwardMutes dep la u σ T p r ≤
      Gap.bill (speakerSampleCount dep p r T) c.missed (σ.plays ((W) p) la r) := by
  rw [Gap.bill,Gap.missed_eq]
  refine mul_le_mul_of_nonneg_left ((forwardMutes_le dep la u σ T p r hstar).trans
    (le_add_of_nonneg_right ?_)) c.missed.coe_nonneg
  exact Finset.sum_nonneg fun _ _ => ite_nonneg (Nat.cast_nonneg _) le_rfl

/-- The inventory and both deadline scans can charge the same miss.
Take the strongest bill separately for each speaker, before averaging. -/
def reserve (T : Time) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  (R : ℝ≥0∞)⁻¹ * ∑ r, ENNReal.ofReal
    (let K := speakerSampleCount dep p r T
     max (bufferBill (c.missed : ℝ) (late (((W) p).speaker r) K)
       (extra σ ((W) p) la r u (dep.devBlockSize none) K))
       (max ((c.missed : ℝ) * paceMisses dep la u σ T p r)
         ((c.missed : ℝ) * forwardMutes dep la u σ T p r)))

theorem callback_le (T : Time) (p : UnifiedSpace H R) :
    callbackValue dep c T p ≤ reserve dep la c u σ T p := by
  refine mul_le_mul_right (sum_le_sum fun i _ => ENNReal.ofReal_le_ofReal ?_) _
  refine le_max_of_le_left (le_add_of_le_of_nonneg ?_ (mul_nonneg c.missed.coe_nonneg (Nat.cast_nonneg _)))
  change _ ≤ (c.missed : ℝ) * (late (((W) p).speaker i) (speakerSampleCount dep p i T) : ℝ)
  unfold Gap.optimum Gap.occurrences late
  simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,le_refl]

theorem reserve_le (T : Time) (p : UnifiedSpace H R)
    (hstar : σ.CarriesFramesOn fun i j => i = dep.sender ∨ j = dep.sender)
    (hs : σ.WithinStep ((W) p) la u) :
    reserve dep la c u σ T p ≤ serviceCost c ((W) p) (σ.plays ((W) p) la) T := by
  rw [serviceCost_eq]
  refine mul_le_mul_right (sum_le_sum fun r _ => ENNReal.ofReal_le_ofReal
    (max_le (bill_le σ ((W) p) la r u _ _ c hs)
      (max_le ?_ (forward_bill dep la c u σ T p r hstar)))) _
  unfold Gap.bill
  rw [← Nat.cast_sum]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (paceMisses_le dep la u σ T p r hstar hs)) c.missed.coe_nonneg

variable (L : ℝ≥0) (n : ℕ)

/-- Retain the very same clipping rule and prior as the Bellman
comparison. Only the complete cost must be measurable for arbitrary
competitors. The lower integral suffices for the reserve. -/
def floorPrice : ℝ≥0∞ :=
  ∫⁻ p, min (cap dep c L) (reserve dep la c u σ n p / ENNReal.ofReal (n : ℝ)) ∂unifiedMeasure

theorem floorPrice_le (hσ : UnifiedCompared dep la c u M σ) :
    floorPrice dep la c u σ L n ≤ price dep la c L n σ := by
  refine lintegral_mono_ae ?_
  filter_upwards [hσ.withinStep] with p hs
  refine min_le_min le_rfl (ENNReal.div_le_div_right ((reserve_le dep la c u σ n p hσ.carriesFrames hs).trans ?_) _)
  unfold World.accruedCost
  exact le_add_left le_rfl

end Unisono.Solutions.Tight.Bellman.Buffer
