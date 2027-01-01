-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Availability
public import Unisono.Solutions.Adaptive.CodedActions
public import Unisono.Solutions.Adaptive.CodedEvents
public import Unisono.Solutions.Adaptive.CodedRecovery
public import Unisono.Solutions.Adaptive.UnifiedCrossingLoss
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

/-- The larger of the two shortage counts after deducting late slots. -/
def reserve (T : Time) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  (R : ℝ≥0∞)⁻¹ * ∑ r, ENNReal.ofReal
    (let K := speakerSampleCount dep p r T
     bufferBill (c.missed : ℝ) (late (((W) p).speaker r) K)
       (extra σ ((W) p) la r u (dep.devBlockSize none) K))

theorem callback_le (T : Time) (p : UnifiedSpace H R) :
    callbackValue dep c T p ≤ reserve dep la c u σ T p := by
  refine mul_le_mul_right (sum_le_sum fun i _ => ENNReal.ofReal_le_ofReal ?_) _
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg c.missed.coe_nonneg (Nat.cast_nonneg _))
  change _ ≤ (c.missed : ℝ) * (late (((W) p).speaker i) (speakerSampleCount dep p i T) : ℝ)
  unfold Gap.optimum Gap.occurrences late
  simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,le_refl]

theorem reserve_le (T : Time) (p : UnifiedSpace H R)
    (hs : σ.WithinStep ((W) p) la u) :
    reserve dep la c u σ T p ≤ serviceCost c ((W) p) (σ.plays ((W) p) la) T := by
  rw [serviceCost_eq]
  exact mul_le_mul_right (sum_le_sum fun r _ =>
    ENNReal.ofReal_le_ofReal (bill_le σ ((W) p) la r u _ _ c hs)) _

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
  refine min_le_min le_rfl (ENNReal.div_le_div_right ((reserve_le dep la c u σ n p hs).trans ?_) _)
  unfold World.accruedCost
  exact le_add_left le_rfl

end Unisono.Solutions.Tight.Bellman.Buffer
