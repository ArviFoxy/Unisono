-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Availability
public import Unisono.Solutions.Adaptive.CodedActions
public import Unisono.Solutions.Adaptive.CodedEvents
import Unisono.Spec.Skips

/-!
# Interruptions forced by the frames available at a request

Hold the incoming position and received frames fixed. Some callbacks
cannot run continuously even with perfect timing information and the
slowest permitted pace. Each such callback costs at least one break
and one missed sample. Different policies can reach different buffers.
-/
@[expose] public noncomputable section

namespace Unisono.Solutions.Tight.Bellman.Buffer
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive (asked_and_held_of_plays asked_step_eq block_le mem_block_iff)

section Path

/-- The first noncontinuous step starting in play always pays the
sample charge on the *next* output, even for a jump without a mute. -/
private theorem break_bill {f : ℕ → Option ℝ} {k : ℕ} {x : ℝ} (hx : f k = some x)
    (h : ¬ PlaysContinuously f k) :
    1 ≤ discontinuityAt f k ∧ 1 ≤ missedAt f (k+1) := by
  constructor
  · unfold discontinuityAt
    rw [ite_eq_left ⟨by rw [hx]; rfl, h⟩]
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
  obtain ⟨b,_,hb⟩ := List.any_eq_true.mp h
  obtain ⟨hc,hf⟩ := Bool.and_eq_true_iff.mp hb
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
    ∃ j < n, 1 ≤ discontinuityAt f (i+j) ∧ 1 ≤ missedAt f (i+j+1) := by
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
        Classical.byContradiction fun he => h ⟨j,hj,break_bill hy he⟩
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
    ∃ k, k+1 < K ∧ 1 ≤ discontinuityAt (play) k ∧ 1 ≤ missedAt (play) (k+1) ∧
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
  obtain ⟨j,hj,hd,hm⟩ := forced la.pos hw hx (fun j _ => hs r (i+j)) ha
  have hmj := mem j hj
  refine ⟨i+j, ((mem_block_iff ..).mp hmj).2.trans_le hK,hd,hm,b,hb,hmj,?_⟩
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

/-- Distinct callbacks charge distinct transitions, even when a break
in the first slot is booked at the preceding callback's last sample. -/
theorem counts (hs : σ.WithinStep w la u) :
    late (d) K + (blocks σ w la r u bs K).card ≤ ∑ k ∈ range K, missedAt (play) k ∧
    (blocks σ w la r u bs K).card ≤ ∑ k ∈ range K, discontinuityAt (play) k := by
  let I := blocks σ w la r u bs K
  have hex (i) (h : i ∈ I) := witness σ w la r u bs K hs (mem_filter.mp h).2
  choose! j hj using hex
  have inj : Set.InjOn j I := by
    intro i hi i' hi' heq
    obtain ⟨b,hb,h,_⟩ := (hj i hi).2.2.2
    obtain ⟨b',hb',h',_⟩ := (hj i' hi').2.2.2
    rw [heq] at h
    have eq : b = b' := le_antisymm (block_le h h' le_rfl) (block_le h' h le_rfl)
    subst b'
    omega
  have h1 : I.card = ∑ _ ∈ I, (1 : ℕ) := by simp
  rw [show blocks σ w la r u bs K = I from rfl, h1]
  constructor
  · let openMiss (k : ℕ) := if callbackClosed (d) k then 0 else missedAt (play) k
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
    obtain ⟨_,_,_,ho⟩ := (hj i hi).2.2.2
    rw [show openMiss (j i + 1) = missedAt (play) (j i + 1) from ite_eq_right ho]
    exact (hj i hi).2.2.1
  refine sum_le_sum_of_injOn j inj ?_ (fun i hi => (hj i hi).2.1)
    (fun _ _ _ => Nat.zero_le _)
  intro k hk
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
  exact mem_range.mpr (Nat.lt_of_succ_lt (hj i hi).1)

theorem bill_le (c : Weights) (hs : σ.WithinStep w la u) :
    bufferBill (c.missed : ℝ) c.discontinuities (late (d) K) (blocks σ w la r u bs K).card ≤
      Gap.bill K c.missed c.discontinuities (play) := by
  obtain ⟨hm,hd⟩ := counts σ w la r u bs K hs
  change (c.missed : ℝ) * late (d) K +
    ((c.missed : ℝ) + c.discontinuities) * (blocks σ w la r u bs K).card ≤ _
  unfold Gap.bill
  rw [add_mul, ← add_assoc, ← mul_add, ← Nat.cast_add, ← Nat.cast_sum, ← Nat.cast_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) c.missed.coe_nonneg)
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) c.discontinuities.coe_nonneg)

end Path

set_option linter.concreteInstances false
variable [pop : WorldPrior ℝ] [TimingSupport pop] {H : Type} {R : ℕ} [DecidableEq H]
  (dep : Deployment H R) (la : ℕ+) (c : Weights) (u : ℝ)
  {M : Type} (σ : CodedSolution H R M)
local notation "W" => unifiedWorld dep

/-- Combine overlapping lower bounds separately for each speaker.
Late slots add to the misses, but the optimal callback bill can
already charge for a break. Never add the two full bills. -/
def reserve (T : Time) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  (R : ℝ≥0∞)⁻¹ * ∑ r, ENNReal.ofReal
    (let K := speakerSampleCount dep p r T
     max (Gap.optimum c.missed c.discontinuities (callbackClosed (((W) p).speaker r)) K)
       (bufferBill (c.missed : ℝ) c.discontinuities (late (((W) p).speaker r) K)
         (blocks σ ((W) p) la r u (dep.devBlockSize none) K).card))

theorem callback_le (T : Time) (p : UnifiedSpace H R) :
    callbackValue dep c T p ≤ reserve dep la c u σ T p :=
  mul_le_mul_right (sum_le_sum fun _ _ => ENNReal.ofReal_le_ofReal (le_max_left ..)) _

theorem reserve_le (T : Time) (p : UnifiedSpace H R)
    (hs : σ.WithinStep ((W) p) la u) :
    reserve dep la c u σ T p ≤ serviceCost c ((W) p) (σ.plays ((W) p) la) T := by
  rw [serviceCost_eq]
  refine mul_le_mul_right (sum_le_sum fun r _ => ENNReal.ofReal_le_ofReal (max_le ?_ ?_)) _
  · exact Gap.optimum_le_bill _ _ c.missed.coe_nonneg c.discontinuities.coe_nonneg
      (callbackClosed_none la σ ((W) p) r)
  exact bill_le σ ((W) p) la r u _ _ c hs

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
  rw [add_assoc (_ + _ + _ + _)]
  exact le_add_left le_rfl

end Unisono.Solutions.Tight.Bellman.Buffer
