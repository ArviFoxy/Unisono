-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.PlaybackKernel
public import Unisono.Bellman.Availability
public import Unisono.Bellman.Timer
import Unisono.Solutions.Adaptive.UnifiedTightMeasurable
import Unisono.Solutions.Adaptive.UnifiedTightWindowRun

/-!
# Holding or revising a schedule from receiver feedback

A hold leaves the switch frame unchanged. Locate the review by completion
of the report round so that either error enters the same Bellman term.
The delivery interval is a forecast. Charge any excess posterior saving
from a different action to the paired continuation, under the full prior.
-/

@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.Timer.Revision

open MeasureTheory Filter Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel Unisono.Spec.Streaming.RunMeasurable
open Unisono.Solutions.Adaptive.Unified (unifiedWorld_measurableWorld measurable_codedStates_of_world)
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel

set_option linter.concreteInstances false

/-- If switching saves d, the two possible regrets are (-d)₊
and d₊. Each worst case is attained at a forecast endpoint. -/
def regret (take : Bool) (d : ℝ) : ℝ := if take then max 0 (-d) else max 0 d

def worst (take : Bool) (g : ℝ × ℝ) : ℝ :=
  regret take (if take then g.1 else g.2)

theorem endpoint (take : Bool) (g : ℝ × ℝ) (h : g.1 ≤ g.2) :
    IsGreatest (regret take '' Set.Icc g.1 g.2) (worst take g) := by
  refine ⟨⟨_, ?_, rfl⟩, ?_⟩
  · cases take <;> simp [h]
  · rintro _ ⟨x,hx,rfl⟩
    cases take
    · exact max_le_max le_rfl hx.2
    · exact max_le_max le_rfl (neg_le_neg hx.1)

/-- This is the Boolean used by updateSenderLevels. Only the part
of the interval straddling zero can cost anything under this rule. -/
theorem minimax (g : ℝ × ℝ) :
    worst (preferRevision g) g = min (max 0 (-g.1)) (max 0 g.2) := by
  change worst (decide (max 0 (-g.1) < max 0 g.2)) g = _
  by_cases h : max 0 (-g.1) < max 0 g.2
  · rw [decide_eq_true h, min_eq_left h.le]; rfl
  · rw [decide_eq_false h, min_eq_right (not_lt.mp h)]; rfl

def midpointGain (g : ℝ × ℝ) : ℝ := (g.1 + g.2) / 2

private theorem prefer_sign (g : ℝ × ℝ) (h : g.1 ≤ g.2) :
    preferRevision g = decide (0 < midpointGain g) := by
  change decide (max 0 (-g.1) < max 0 g.2) = _
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,midpointGain]
  constructor
  · intro he
    have ht := (lt_max_iff.mp he).resolve_left (not_lt.mpr (le_max_left ..))
    have hm := (le_max_right ..).trans_lt ht
    exact decide_eq_true (by linarith only [hm])
  · intro he
    have he := of_decide_eq_true he
    exact lt_of_lt_of_le (max_lt (by linarith only [h,he]) (by linarith only [he]))
      (le_max_right 0 g.2)

/-- The excess over the delivery half-width is exactly the sign error
at the midpoint. No fee error is charged here for a stable choice. -/
theorem crossing_eq (g : ℝ × ℝ) (h : g.1 ≤ g.2) (x : ℝ) :
    max 0 (worst (preferRevision g) (g.1+x,g.2+x) - (g.2-g.1)/2) =
      deliveryRegret (midpointGain g) x := by
  rw [prefer_sign g h]
  have hw : 0 ≤ (g.2-g.1)/2 := div_nonneg (sub_nonneg.mpr h) (by norm_num)
  have he (y : ℝ) : max 0 (max 0 y - (g.2-g.1)/2) = max 0 (y - (g.2-g.1)/2) := by
    rw [← max_sub_sub_right,← max_assoc,max_eq_left (sub_nonpos.mpr hw)]
  simp only [deliveryRegret,AlgScalar.lt,decide_eq_true_eq]
  change _ = max 0 ((if 0 < midpointGain g then -x else x) - |midpointGain g|)
  split
  · rename_i hm
    rw [decide_eq_true hm,abs_of_pos hm]
    change max 0 (max 0 (-(g.1+x)) - _) = _
    rw [he,midpointGain]
    congr 1
    ring
  · rename_i hm
    rw [decide_eq_false hm,abs_of_nonpos (not_lt.mp hm)]
    change max 0 (max 0 (g.2+x) - _) = _
    rw [he,midpointGain]
    congr 1
    ring

open Unisono.Solutions.Adaptive.UnifiedTightWindowKernel in
/-- Measure a reversal by the corrected margin. An adverse error must
first exhaust the original margin, even when its sign is unknown. -/
theorem crossing_bounds (g : ℝ × ℝ) (h : g.1 ≤ g.2) {x ε : ℝ} (hx : |x| ≤ ε) :
    deliveryRegret (midpointGain g) x =
        (if preferRevision g = preferRevision (g.1+x,g.2+x) then 0 else |midpointGain g + x|) ∧
    deliveryRegret (midpointGain g) x ≤ timerDecisionRounding (midpointGain g) ε := by
  have hm : midpointGain (g.1+x,g.2+x) = midpointGain g + x := by
    unfold midpointGain
    dsimp only
    ring
  rw [prefer_sign g h,prefer_sign _ (add_le_add h (le_refl x)),hm]
  generalize midpointGain g = m
  simp only [deliveryRegret,AlgScalar.lt,decide_eq_true_eq]
  change max 0 ((if 0 < m then -x else x) - |m|) = _ ∧
    max 0 ((if 0 < m then -x else x) - |m|) ≤ max 0 (ε - |m|)
  refine ⟨?_,max_le_max le_rfl (sub_le_sub ?_ le_rfl)⟩
  · by_cases hi : 0 < m
    · rw [ite_eq_left hi,decide_eq_true hi,abs_of_pos hi,show -x-m = -(m+x) by ring]
      by_cases hj : 0 < m+x
      · rw [decide_eq_true hj,ite_eq_left rfl,max_eq_left (neg_nonpos.mpr hj.le)]
      · rw [decide_eq_false hj,ite_eq_right (Ne.symm Bool.false_ne_true),abs_of_nonpos (not_lt.mp hj),
          max_eq_right (neg_nonneg.mpr (not_lt.mp hj))]
    · rw [ite_eq_right hi,decide_eq_false hi,abs_of_nonpos (not_lt.mp hi),sub_neg_eq_add,add_comm x m]
      by_cases hj : 0 < m+x
      · rw [decide_eq_true hj,ite_eq_right Bool.false_ne_true,abs_of_pos hj,max_eq_right hj.le]
      · rw [decide_eq_false hj,ite_eq_left rfl,max_eq_left (not_lt.mp hj)]
  · split
    · exact (neg_le_abs x).trans hx
    · exact (le_abs_self x).trans hx

theorem regret_le (g : ℝ × ℝ) (d : ℝ) :
    regret (preferRevision g) d ≤ min (max 0 (-g.1)) (max 0 g.2) +
      max 0 (max (g.1 - d) (d - g.2)) := by
  rw [← minimax]
  generalize preferRevision g = a
  have h := le_max_left (0:ℝ) (max (g.1 - d) (d - g.2))
  have l := (le_max_left (g.1 - d) (d - g.2)).trans (le_max_right 0 _)
  have u := (le_max_right (g.1 - d) (d - g.2)).trans (le_max_right 0 _)
  cases a
  · change max 0 d ≤ max 0 g.2 + _
    exact max_le (add_nonneg (le_max_left ..) h) (by linarith only [u, le_max_right 0 g.2])
  · change max 0 (-d) ≤ max 0 (-g.1) + _
    exact max_le (add_nonneg (le_max_left ..) h) (by linarith only [l, le_max_right 0 (-g.1)])

/-! ## Overlapping rejections on the issued trajectory -/

/-- Midpoint of the possible counts for the union of two events with
predicted counts b and K f. No independence assumption is used. -/
def jointEstimate (K b f : ℝ) : ℝ := (max b (K*f) + min K (b+K*f))/2

/-- Two errors in predicted counts and the ambiguity of the overlap.
This last term never exceeds half the predicted number of fill slots. -/
def jointError (K b f B D : ℝ) : ℝ :=
  |B-b| + |D-K*f| + min (min b (K-b)) (min (K*f) (K-K*f))/2

theorem jointError_le (K b f B D : ℝ) :
    jointError K b f B D ≤ |B-b| + |D-K*f| + K/4 := by
  refine add_le_add le_rfl ?_
  have h := min_le_left (min b (K-b)) (min (K*f) (K-K*f))
  linarith only [h.trans (min_le_left ..), h.trans (min_le_right ..)]

private theorem joint_slots (K : ℕ) (x y : ℕ → Bool) :
    let B := Gap.occurrences K x
    let D := Gap.occurrences K y
    Gap.occurrences K (fun i => x i || y i) ∈ Set.Icc (max B D) (min (K : ℝ) (B+D)) := by
  simp only [Gap.occurrences,← sum_add_distrib]
  refine ⟨max_le (sum_le_sum fun i _ => ?_) (sum_le_sum fun i _ => ?_), le_min ?_
    (sum_le_sum fun i _ => ?_)⟩
  · by_cases hx : x i <;> by_cases hy : y i <;> norm_num [hx,hy]
  · by_cases hx : x i <;> by_cases hy : y i <;> norm_num [hx,hy]
  · refine le_trans (b := ∑ _ ∈ range K, (1 : ℝ)) (sum_le_sum fun i _ => ?_) (by simp)
    split <;> norm_num
  · by_cases hx : x i <;> by_cases hy : y i <;> norm_num [hx,hy]

/-- The ambiguity of the union shrinks to zero when either event
is certain or impossible. -/
theorem joint_width (K b d : ℝ) :
    min K (b+d) - max b d = min (min b (K-b)) (min d (K-d)) := by
  have hx := min_le_left K (b+d)
  have hy := min_le_right K (b+d)
  have hl := le_max_left b (d)
  have hr := le_max_right b (d)
  refine le_antisymm (le_min (le_min ?_ ?_) (le_min ?_ ?_)) ?_
  · linarith only [hy,hr]
  · linarith only [hx,hl]
  · linarith only [hy,hl]
  · linarith only [hx,hr]
  · rw [le_sub_iff_add_le,← max_add_add_left]
    have h₁ := min_le_left (min b (K-b)) (min (d) (K-d))
    have h₂ := min_le_right (min b (K-b)) (min (d) (K-d))
    refine max_le (le_min ?_ ?_) (le_min ?_ ?_)
    · exact le_sub_iff_add_le.mp (h₁.trans (min_le_right ..))
    · linarith only [h₂.trans (min_le_left ..)]
    · exact le_sub_iff_add_le.mp (h₂.trans (min_le_right ..))
    · exact add_le_add (h₁.trans (min_le_left ..)) le_rfl

/-- Any errors in the two predicted counts add to the ambiguity
of the overlap. The inequality also holds for an empty prefix. -/
theorem joint_error {K U B D : ℝ} (b f : ℝ)
    (hu : U ∈ Set.Icc (max B D) (min K (B+D))) :
    |U - jointEstimate K b f| ≤ jointError K b f B D := by
  rw [jointEstimate,jointError,← joint_width]
  have hl : max b (K*f) ≤ U + (|B-b| + |D-K*f|) := by
    refine max_le ?_ ?_
    · linarith only [(le_max_left ..).trans hu.1,neg_le_abs (B-b),abs_nonneg (D-K*f)]
    · linarith only [(le_max_right ..).trans hu.1,neg_le_abs (D-K*f),abs_nonneg (B-b)]
  have hr : U ≤ min K (b+K*f) + (|B-b| + |D-K*f|) := by
    rw [← min_add_add_right]
    refine le_min ((hu.2.trans (min_le_left ..)).trans
      (le_add_of_nonneg_right (add_nonneg (abs_nonneg _) (abs_nonneg _)))) ?_
    linarith only [hu.2.trans (min_le_right ..),le_abs_self (B-b),le_abs_self (D-K*f)]
  exact abs_le.mpr ⟨by linarith only [hl],by linarith only [hr]⟩

/-! ## Pricing the motion from one playhead state -/

section Acquisition

private theorem frac (n : ℤ) : (sQ n 1 : ℝ) = (n : ℝ) := by
  change (n : ℝ) / ((1 : ℕ) : ℝ) = _
  rw [Nat.cast_one,div_one]

/-- A supporting slope for the absolute value after the two projections.
At a speed limit only the feasible direction matters. -/
private theorem slope {A B c d r s u x y : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hr : 0 < B → A = 2*B*r)
    (hs : s = if 0 < B then max (c-r) (min (c+r) d) else d)
    (hx : x = max (-u) (min u s)) (hy : y ∈ Set.Icc (-u) u) :
    0 ≤ A*(|y-d| - |x-d|) + 2*B*(x-c)*(y-x) := by
  rcases lt_trichotomy x y with h|h|h
  · have hl : s ≤ x := by
      have hn : min u s ≤ x := hx ▸ le_max_right ..
      exact (min_le_iff.mp hn).resolve_left (not_le.mpr (h.trans_le hy.2))
    have ht : 0 ≤ y-x := sub_nonneg.mpr h.le
    by_cases hd : d ≤ x
    · have he : -A ≤ 2*B*(x-c) := by
        rcases hb.eq_or_lt with hz|hp
        · rw [← hz]; simpa using ha
        rw [hs,ite_eq_left hp] at hl
        rw [hr hp]
        linarith only [mul_le_mul_of_nonneg_left ((le_max_left ..).trans hl) hb]
      rw [abs_of_nonneg (sub_nonneg.mpr hd),abs_of_nonneg (sub_nonneg.mpr (hd.trans h.le))]
      linarith only [mul_le_mul_of_nonneg_right he ht]
    · have hp : 0 < B := by
        by_contra hn
        rw [hs,ite_eq_right hn] at hl
        exact hd hl
      rw [hs,ite_eq_left hp] at hl
      have he := (min_le_iff.mp ((le_max_right ..).trans hl)).resolve_right hd
      have hq : A ≤ 2*B*(x-c) := by
        rw [hr hp]
        linarith only [mul_le_mul_of_nonneg_left he hb]
      have ht' := abs_sub_abs_le_abs_sub (x-d) (y-d)
      rw [sub_sub_sub_cancel_right,abs_of_nonpos (sub_nonpos.mpr h.le)] at ht'
      linarith only [mul_le_mul_of_nonneg_right hq ht,mul_le_mul_of_nonneg_left ht' ha]
  · rw [h,sub_self,sub_self,mul_zero,mul_zero,add_zero]
  · have hl : x ≤ s := by
      have hn : x ≤ max (-u) (min u s) := hx.le
      exact ((le_max_iff.mp hn).resolve_left (not_le.mpr (hy.1.trans_lt h))).trans (min_le_right ..)
    have ht : y-x ≤ 0 := sub_nonpos.mpr h.le
    by_cases hd : x ≤ d
    · have he : 2*B*(x-c) ≤ A := by
        rcases hb.eq_or_lt with hz|hp
        · rw [← hz]; simpa using ha
        rw [hs,ite_eq_left hp] at hl
        have hc : x ≤ c+r := hl.trans (max_le (by
          have : 0 ≤ r := nonneg_of_mul_nonneg_right ((hr hp) ▸ ha) (by positivity)
          linarith only [this]) (min_le_left ..))
        rw [hr hp]
        linarith only [mul_le_mul_of_nonneg_left hc hb]
      rw [abs_of_nonpos (sub_nonpos.mpr hd),abs_of_nonpos (sub_nonpos.mpr (h.le.trans hd))]
      linarith only [mul_le_mul_of_nonpos_right he ht]
    · have hp : 0 < B := by
        by_contra hn
        rw [hs,ite_eq_right hn] at hl
        exact hd hl
      rw [hs,ite_eq_left hp] at hl
      have he := (le_max_iff.mp hl).resolve_right (fun hh => hd (hh.trans (min_le_right ..)))
      have hq : 2*B*(x-c) ≤ -A := by
        rw [hr hp]
        linarith only [mul_le_mul_of_nonneg_left he hb]
      have ht' := abs_sub_abs_le_abs_sub (x-d) (y-d)
      rw [sub_sub_sub_cancel_right,abs_of_nonneg (sub_nonneg.mpr h.le)] at ht'
      linarith only [mul_le_mul_of_nonpos_right hq ht,mul_le_mul_of_nonneg_left ht' ha]

private theorem shape (T M ρ v z a : ℝ) (ht : 0 < T) :
    stockCost T M ρ v z a = (M/2) * |a - (-(v/2+(z+z)/T))| +
      (4*ρ/(T*T)) * (a-v/2)^2 + ρ*v^2/(T*T) := by
  have he : z - pacedStock T v a = T/2 * (a - (-(v/2+(z+z)/T))) := by
    unfold pacedStock
    rw [frac]
    change z - -(T * ((v+(a+a))/((4 : ℤ) : ℝ))) = _
    push_cast
    field_simp
    ring
  change M * |z - pacedStock T v a| / T + (ρ+ρ)*((a-v)*(a-v)+a*a)/(T*T) = _
  rw [he,abs_mul,abs_of_pos (show 0 < T/2 by positivity)]
  field_simp
  ring

private theorem projected (T u M ρ v z : ℝ) (ht : 0 < T) :
    stockPace T u M ρ v z =
      max (-u) (min u (if 0 < 4*ρ/(T*T) then
        max (v/2-M*(T*T)/(16*ρ)) (min (v/2+M*(T*T)/(16*ρ)) (-(v/2+(z+z)/T)))
        else -(v/2+(z+z)/T))) := by
  unfold stockPace
  simp only [frac]
  change max (-u) (min u (if decide (0 < ρ) then
    max (v/((2:ℤ):ℝ)-M*(T*T)/(((16:ℤ):ℝ)*ρ))
      (min (v/((2:ℤ):ℝ)+M*(T*T)/(((16:ℤ):ℝ)*ρ)) (-(v/((2:ℤ):ℝ)+(z+z)/T)))
      else -(v/((2:ℤ):ℝ)+(z+z)/T))) = _
  have he : 0 < 4*ρ/(T*T) ↔ 0 < ρ := by rw [div_pos_iff_of_pos_right (by positivity)]; constructor <;> intro h <;> linarith
  push_cast
  simp only [decide_eq_true_eq,he]

theorem stock_feasible {T u M ρ v z : ℝ} (hu : 0 ≤ u) :
    stockPace T u M ρ v z ∈ Set.Icc (-u) u :=
  ⟨le_max_left ..,max_le (neg_le_self hu) (min_le_left ..)⟩

/-- Exact minimizer of the two-segment motion surrogate, with a price
for deviating from it. This is not a claim about the realized trajectory. -/
theorem stock_min {T u M ρ : ℝ} (v z : ℝ) (ht : 0 < T) (hm : 0 ≤ M) (hr : 0 ≤ ρ)
    {a : ℝ} (ha : a ∈ Set.Icc (-u) u) :
    let q := stockPace T u M ρ v z
    stockCost T M ρ v z q + 4*ρ/(T*T) * (a-q)^2 ≤ stockCost T M ρ v z a := by
  intro q
  have he : 0 < 4*ρ/(T*T) → M/2 = 2*(4*ρ/(T*T))*(M*(T*T)/(16*ρ)) := by
    intro hp
    have hn : ρ ≠ 0 := by rintro rfl; simp at hp
    field_simp
    ring
  have hx := slope (show 0 ≤ M/2 by positivity) (by positivity) he rfl
    (projected T u M ρ v z ht) ha
  rw [shape _ _ _ _ _ _ ht,shape _ _ _ _ _ _ ht]
  dsimp only [q]
  linarith only [hx]

private def discrepancy (T u M ρ z z' v v' : ℝ) : ℝ :=
  M/T * (|z-z'| + T/4 * |v-v'|) +
    ((ρ+ρ)/(T*T)) * ((u+u+(|v|+|v'|))*|v-v'|)

private theorem fixed_change {T u M ρ a : ℝ} (z z' v v' : ℝ)
    (ht : 0 < T) (hm : 0 ≤ M) (hr : 0 ≤ ρ) (ha : a ∈ Set.Icc (-u) u) :
    stockCost T M ρ v z a - stockCost T M ρ v' z' a ≤ discrepancy T u M ρ z z' v v' := by
  have hf := abs_sub_abs_le_abs_sub (z - pacedStock T v a) (z' - pacedStock T v' a)
  have he : (z - pacedStock T v a) - (z' - pacedStock T v' a) = z-z'+T/4*(v-v') := by
    unfold pacedStock
    rw [frac]
    change z - -(T*((v+(a+a))/((4:ℤ):ℝ))) - (z' - -(T*((v'+(a+a))/((4:ℤ):ℝ)))) = _
    push_cast
    ring
  rw [he] at hf
  have hj := hf.trans (abs_add_le ..)
  rw [abs_mul,abs_of_pos (show 0 < T/4 by positivity)] at hj
  have hb := abs_le.mpr ha
  have hs : |v+v'-(a+a)| ≤ u+u+(|v|+|v'|) :=
    (abs_sub _ _).trans ((add_le_add (abs_add_le ..)
      ((abs_add_le ..).trans (add_le_add hb hb))).trans_eq (add_comm ..))
  have hq : (a-v)*(a-v) - (a-v')*(a-v') ≤ (u+u+(|v|+|v'|))*|v-v'| := by
    rw [show (a-v)*(a-v) - (a-v')*(a-v') = (v+v'-(a+a))*(v-v') by ring]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)
  have h1 := mul_le_mul_of_nonneg_left hj (div_nonneg hm ht.le)
  have h2 := mul_le_mul_of_nonneg_left hq (show 0 ≤ (ρ+ρ)/(T*T) by positivity)
  change M*|z - pacedStock T v a|/T + (ρ+ρ)*((a-v)*(a-v)+a*a)/(T*T) -
    (M*|z' - pacedStock T v' a|/T + (ρ+ρ)*((a-v')*(a-v')+a*a)/(T*T)) ≤ _
  unfold discrepancy
  simp only [div_eq_mul_inv] at h1 h2 ⊢
  linarith only [h1,h2]

variable {H : Type} {R : ℕ} (g : AlgConfig H R ℝ) (p : DerivedParams ℝ)
local notation "T₀" => p.knobs.ermRoundDur
local notation "U₀" => p.knobs.speedBound
local notation "M₀" => forecastMissPrice g p
local notation "C₀" => p.weights.roughness

private theorem optimized_change (x y l k v w : ℝ)
    (ht : 0 < T₀) (hu : 0 ≤ U₀) (hm : 0 ≤ M₀) (hr : 0 ≤ C₀) :
    stockValue g p l v x - stockValue g p k w y ≤
      discrepancy T₀ U₀ M₀ C₀ (x-l) (y-k) v w := by
  let a := stockPace T₀ U₀ M₀ C₀ w (y-k)
  have ha : a ∈ Set.Icc (-U₀) U₀ := stock_feasible hu
  have he := stock_min v (x-l) ht hm hr ha
  refine (sub_le_sub_right ((le_add_of_nonneg_right ?_).trans he)
    (stockCost T₀ M₀ C₀ w (y-k) a)).trans (fixed_change _ _ _ _ ht hm hr ha)
  positivity

/-- Compare two marginal prices. The bound vanishes for unchanged
commands even when state estimates have arbitrarily large errors. -/
theorem marginal_bounds (x y : ℝ) (a b : ℝ × ℝ)
    (ht : 0 < T₀) (hu : 0 ≤ U₀) (hm : 0 ≤ M₀) (hr : 0 ≤ C₀) :
    |marginal g p x y a - marginal g p x y b| ≤ marginalError g p x y a b ∧
      marginalError g p x y a b ≤ (M₀/T₀ * |y-x|) + (M₀/T₀ * |y-x|) := by
  let B := M₀/T₀ * |y-x|
  let D := discrepancy T₀ U₀ M₀ C₀ a.1 b.1 a.2 b.2
  have bound (z w : ℝ) (c : ℝ × ℝ) :
      stockValue g p c.1 c.2 z - stockValue g p c.1 c.2 w ≤ M₀/T₀ * |z-w| := by
    apply (optimized_change g p z w c.1 c.1 c.2 c.2 ht hu hm hr).trans
    simp only [discrepancy,sub_sub_sub_cancel_right,sub_self,abs_zero,mul_zero,add_zero,le_refl]
  have hmarg (c : ℝ × ℝ) : |marginal g p x y c| ≤ B := by
    apply abs_le.mpr
    have h := bound x y c
    rw [abs_sub_comm x y] at h
    exact ⟨neg_le.mpr (neg_sub _ _ |>.le.trans h), bound y x c⟩
  have hmove := (abs_sub _ _).trans (add_le_add (hmarg a) (hmarg b))
  have hdiff (z : ℝ) :
      |stockValue g p a.1 a.2 z - stockValue g p b.1 b.2 z| ≤ D := by
    have h := optimized_change g p z z a.1 b.1 a.2 b.2 ht hu hm hr
    have k := optimized_change g p z z b.1 a.1 b.2 a.2 ht hu hm hr
    simp only [discrepancy,sub_sub_sub_cancel_left] at h k
    rw [abs_sub_comm b.1 a.1] at h
    rw [abs_sub_comm b.2 a.2,add_comm |b.2| |a.2|] at k
    exact abs_sub_le_iff.mpr ⟨h,k⟩
  have hstate : |marginal g p x y a - marginal g p x y b| ≤ D+D := by
    change |(stockValue g p a.1 a.2 y - stockValue g p a.1 a.2 x) -
      (stockValue g p b.1 b.2 y - stockValue g p b.1 b.2 x)| ≤ _
    rw [sub_sub_sub_comm]
    exact (abs_sub ..).trans (add_le_add (hdiff y) (hdiff x))
  have he : marginalError g p x y a b = min B D + min B D := by
    unfold marginalError
    simp only [frac]
    norm_num
    rfl
  rw [he]
  exact ⟨by rcases le_total B D with h|h
            · rwa [min_eq_left h]
            · rwa [min_eq_right h], add_le_add (min_le_left ..) (min_le_left ..)⟩

private theorem extract {f : Fin R → ℝ} (step : Option ℝ → Fin R → Option ℝ)
    {l : List (Fin R)} {init : Option ℝ} {z b : ℝ}
    (h : l.foldl step init = some z) (hb : init = some b)
    (he : ∀ a i, step a i = none ∨ step a i = a.map (fun w => w + f i)) :
    z = l.foldl (fun w i => w + f i) b := by
  have hn (s : List (Fin R)) (v : Option ℝ) (hv : v = none) :
      s.foldl step v = none := by
    induction s generalizing v with
    | nil => exact hv
    | cons i s ih =>
      apply ih
      rcases he v i with h' | h'
      · exact h'
      rw [h',hv]; rfl
  induction l generalizing init b with
  | nil => exact Option.some.inj (h.symm.trans hb)
  | cons i s ih =>
    rw [List.foldl_cons] at h ⊢
    rcases he init i with h' | h'
    · rw [hn s _ h'] at h; contradiction
    apply ih h
    rw [h',hb]; rfl

/-- When the real sender uses feedback, its scalar comparison is the
sum of optimal price differences. Unchanged speakers need no report. -/
theorem stock_sum (recent : List (Fin R × AlgSpeakerStats ℝ))
    (prev next : List (Fin R × ℝ)) {z : ℝ} (hz : stockChange g p recent prev next = some z) :
    z = ∑ r, marginal g p (assocGet prev r 0) (assocGet next r 0) (reportedStock p recent r) := by
  unfold stockChange at hz
  dsimp only at hz
  rw [← foldl_sum_finRange]
  refine extract _ hz rfl ?_
  intro a i
  let x := assocGet prev i (0:ℝ)
  let y := assocGet next i (0:ℝ)
  split
  · cases a with
    | none => exact Or.inl rfl
    | some b =>
      unfold reportedStock
      cases (assocGet recent i (AlgSpeakerStats.empty p.knobs.latGrid)).stock with
      | none => exact Or.inl rfl
      | some data =>
        obtain ⟨level,lag,v⟩ := data
        by_cases he : (AlgScalar.lt level x || AlgScalar.lt x level) = true
        · exact Or.inl (ite_eq_left he)
        · exact Or.inr (ite_eq_right he)
  · rename_i hn
    have he : x = y := by
      change ¬ (decide (x < y) || decide (y < x)) = true at hn
      simp only [Bool.or_eq_true,decide_eq_true_eq,not_or,not_lt] at hn
      exact le_antisymm hn.2 hn.1
    right
    change a = a.map (fun w => w + marginal g p x y (reportedStock p recent i))
    rw [he]
    cases a with
    | none => rfl
    | some b =>
      let s := reportedStock p recent i
      let v := stockValue g p s.1 s.2 y
      change some b = some (b + (v-v))
      rw [sub_self,add_zero]

/-- The reference motion uses exactly the same two targets from steady
playback at the old command. -/
theorem reference_sum (prev next : List (Fin R × ℝ)) :
    stockReference g p prev next =
      ∑ r, marginal g p (assocGet prev r 0) (assocGet next r 0) (assocGet prev r 0,0) := by
  rw [← foldl_sum_finRange]
  rfl

end Acquisition

variable {H : Type} {R : ℕ}
local notation "St" => AlgState H R ℝ

section Local

variable [WorldPrior ℝ] [DecidableEq H] (g : AlgConfig H R ℝ) (p : DerivedParams ℝ)

def offer (u : St × St) :=
  computeLevelList g p u.1.edges u.1.lastTarget u.2.roundHist u.1.levels

def eligible (u : St × St) : Prop :=
  0 < u.1.levels.length ∧
    u.1.switchFrame + levelSwitchCooldown g p.knobs ≤ u.2.epochCap * g.capBlock ∧
    reviewNeeded p u.1.levels (offer g p u)

def band (u : St × St) :=
  reviewBand g p u.1.edges u.1.lastTarget u.2.roundHist u.1.curRoundStats u.1.levels (offer g p u)

omit [DecidableEq H] in
/-- Only the departure from the old steady playhead changes the price.
If every moving speaker is already there, the two plans cancel. -/
theorem motion_eq (recent : List (Fin R × AlgSpeakerStats ℝ))
    (prev next : List (Fin R × ℝ)) {fee : ℝ} (h : stockChange g p recent prev next = some fee) :
    let x := fun r => assocGet prev r (0:ℝ)
    let y := fun r => assocGet next r (0:ℝ)
    reviewMotion g p recent prev next = motionPrice g p prev y +
      ∑ r, (marginal g p (x r) (y r) (reportedStock p recent r) -
        marginal g p (x r) (y r) (x r,0)) := by
  intro x y
  unfold reviewMotion
  rw [h,Option.elim_some,sum_sub_distrib,← stock_sum g p recent prev next h,
    ← reference_sum g p prev next]
  rfl

omit [DecidableEq H] [WorldPrior ℝ] in
/-- Only the unresolved probability mass in this one cell widens
its price interval. Exactly sampled deadlines contribute zero. -/
theorem cell_width (row : List ℝ) (target x : ℝ) :
    let n := max 1 p.knobs.latGrid
    let j := gridFloorIdx n p.knobs.maxLat x
    let b := deadlineBand g p row target x
    b.2 - b.1 = if gridPoint n p.knobs.maxLat j < x then
      |forecastMissPrice g p * missPriceShare g p target x| *
        |row.getD j 1 - row.getD (min n (j+1)) 1| else 0 := by
  let n := max 1 p.knobs.latGrid
  let j := gridFloorIdx n p.knobs.maxLat x
  let a := row.getD j 1
  let d := row.getD (min n (j+1)) 1
  let c := forecastMissPrice g p * missPriceShare g p target x
  let i := gridPoint n p.knobs.maxLat j
  let y := if AlgScalar.lt i x then d else a
  change max (c*a) (c*y) - min (c*a) (c*y) = if i < x then |c| * |a-d| else 0
  rw [max_sub_min_eq_abs, ← mul_sub, abs_mul]
  have h : AlgScalar.lt i x = decide (i < x) := rfl
  simp only [y,h,decide_eq_true_eq]
  split <;> simp
  exact .inl (abs_sub_comm d a)

/-- A shared forecast cancels when the two commands agree. -/
def uncertainty (u : St × St) (r : Fin R) : ℝ :=
  let x := assocGet u.1.levels r s0
  let y := assocGet (offer g p u) r s0
  let stats := sumWindowStats p.knobs.latGrid
    (u.2.roundHist.map fun rnd => assocGet rnd r (AlgSpeakerStats.empty p.knobs.latGrid))
  let row := speakerMissRisk g p u.1.edges r stats
  let width (t : ℝ) :=
    let b := deadlineBand g p row u.1.lastTarget t
    b.2 - b.1
  if AlgScalar.lt x y || AlgScalar.lt y x then width x + width y else 0

omit [WorldPrior ℝ] in
private theorem accumulate (f : ℝ × ℝ → Fin R → ℝ × ℝ) (w : Fin R → ℝ)
    (hf : ∀ z r, (f z r).2 - (f z r).1 = (z.2 - z.1) + w r) (x : ℝ) :
    let q := (List.finRange R).foldl f (x,x)
    q.2 - q.1 = ∑ r, w r := by
  have h (l : List (Fin R)) (z : ℝ × ℝ) :
      (l.foldl f z).2 - (l.foldl f z).1 =
      l.foldl (fun a r => sAdd a (w r)) (z.2-z.1) := by
    induction l generalizing z with
    | nil => rfl
    | cons r l ih => simp only [List.foldl_cons,ih,hf]; rfl
  dsimp only
  rw [h,sub_self]
  exact foldl_sum_finRange

omit [WorldPrior ℝ] in
private theorem two_cells (z a b : ℝ × ℝ) (d : ℝ) :
    (z.2 + (a.2 - b.1 - d)) - (z.1 + (a.1 - b.2 - d)) =
      z.2 - z.1 + ((a.2 - a.1) + (b.2 - b.1)) := by ring

theorem width (u : St × St) :
    (band g p u).2 - (band g p u).1 = ∑ r, uncertainty g p u r := by
  unfold band reviewBand
  dsimp only
  apply accumulate
  intro z r
  unfold uncertainty
  dsimp only
  split
  · apply two_cells
  · exact (add_zero _).symm

omit [DecidableEq H] [WorldPrior ℝ] in
private theorem cell_nonneg (row : List ℝ) (t x : ℝ) :
    0 ≤ (deadlineBand g p row t x).2 - (deadlineBand g p row t x).1 := by
  rw [cell_width]
  split
  · exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
  exact le_rfl

theorem ordered (u : St × St) : (band g p u).1 ≤ (band g p u).2 := by
  rw [← sub_nonneg, width]
  refine sum_nonneg fun r _ => ?_
  unfold uncertainty
  dsimp only
  split
  · exact add_nonneg (cell_nonneg ..) (cell_nonneg ..)
  · exact le_rfl

theorem worst_le_half (u : St × St) :
    let a := band g p u
    worst (preferRevision a) a ≤ (∑ r, uncertainty g p u r) / 2 := by
  intro a
  rw [minimax,← width]
  have h := ordered g p u
  change a.1 ≤ a.2 at h
  change min (max 0 (-a.1)) (max 0 a.2) ≤ (a.2-a.1)/2
  rcases le_total (-a.1) a.2 with hl | hr
  · exact (min_le_left ..).trans (max_le (by linarith) (by linarith))
  · exact (min_le_right ..).trans (max_le (by linarith) (by linarith))

def schedule (u : St × St) (take : Bool) :=
  if take then (u.1.levels, offer g p u, u.2.epochCap * g.capBlock)
  else (u.1.prevLevels, u.1.levels, u.1.switchFrame)

/-- The complete transmitted schedule, including the boundary and
previous levels. Holding still rolls the evidence window forward. -/
theorem issued (s : St) (now : ℝ) :
    let t := (stepHost g p g.sender s ⟨now,.timer⟩).1
    s.epochCap < t.epochCap → eligible g p (s,t) →
      (t.prevLevels,t.levels,t.switchFrame) = schedule g p (s,t) (preferRevision (band g p (s,t))) ∧
      t.roundHist = pushBounded (max 1 p.knobs.ermWindow) s.curRoundStats s.roundHist := by
  dsimp only [stepHost,stepTimer]
  simp only [↓reduceIte]
  split
  · exact fun _ h => by
      obtain ⟨hn,hc,hr⟩ := h
      dsimp only [offer] at hn hc hr
      have he : s.levels.isEmpty = false := by
        cases hl : s.levels <;> simp [hl] at hn ⊢
      refine ⟨?_,rfl⟩
      simp only [schedule,band,offer,updateSenderLevels,he,Bool.false_eq_true,↓reduceIte,
        hc,acceptRevision,hr,Bool.not_true,Bool.false_or]
      rfl
  · exact fun h => (lt_irrefl _ h).elim

theorem signals [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H] :
    MeasurableSet {u | eligible g p u} ∧ Measurable (band g p) := by
  have hi := measurable_reviewInputs g p
  have h : Measurable fun u : St × St => (u.1.epochCap,u.1.levels.length,u.1.switchFrame) :=
    measurable_roundFields.comp measurable_fst
  have ht : Measurable fun u : St × St => u.2.epochCap :=
    measurable_roundFields.fst.comp measurable_snd
  exact ⟨(measurableSet_lt measurable_const h.snd.fst).inter
    ((measurableSet_le (h.snd.snd.add_const (levelSwitchCooldown g p.knobs))
      (ht.mul_const g.capBlock)).inter (measurableSet_eq_fun hi.fst measurable_const)),hi.snd⟩

end Local

/-! ## Which reports can affect the choice? -/

/-- The empirical mass between the two deadlines plus the entire
effective model share. Late blocks on both sides cancel exactly. -/
def unresolved (prior : ℕ) (st : AlgSpeakerStats ℝ) (i j : ℕ) : ℝ :=
  speakerEmpProbAt prior st i - speakerEmpProbAt prior st j +
    ((max 1 prior : ℕ) : ℝ) / ((st.total + max 1 prior : ℕ) : ℝ)

theorem unresolved_le (prior : ℕ) (st : AlgSpeakerStats ℝ) (i j : ℕ) :
    unresolved prior st i j ≤ 1 := by
  let k := max 1 prior
  have hp : 0 < ((st.total + k : ℕ) : ℝ) := by unfold k; positivity
  have h : speakerEmpProbAt prior st i ≤ (st.total : ℝ) / ((st.total + k : ℕ) : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) hp.le
  have hn : 0 ≤ speakerEmpProbAt prior st j := div_nonneg (Nat.cast_nonneg _) hp.le
  refine (add_le_add ((sub_le_self _ hn).trans h) le_rfl).trans ?_
  change (st.total : ℝ) / ((st.total + k : ℕ) : ℝ) + k / ((st.total + k : ℕ) : ℝ) ≤ 1
  rw [← add_div, ← Nat.cast_add, div_self hp.ne']

section Reports

variable [pop : WorldPrior ℝ] [TimingSupport pop] [DecidableEq H]
  (g : AlgConfig H R ℝ) (p : DerivedParams ℝ)

/-- Each model contribution lies in the same interval, so take the
model share once for a difference, even with no feedback. -/
theorem report_change (edges : List (H × AlgEdgeEst ℝ)) (r : Fin R) (st : AlgSpeakerStats ℝ)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ max 1 p.knobs.latGrid) :
    let row := speakerMissRisk g p edges r st
    |row.getD i 1 - row.getD j 1| ≤ unresolved (forecastBlocks g p r st.total) st i j := by
  dsimp only
  rw [speakerMissRisk_getD_eq g p edges r st (hij.trans hj),
    speakerMissRisk_getD_eq g p edges r st hj, unresolved]
  have h := speakerEmpProbAt_antitone (forecastBlocks g p r st.total) st hij
  rw [abs_le]
  constructor
  · linarith only [h, modelMissRisk_nonneg g p edges r st i, modelMissRisk_le g p edges r st j]
  · linarith only [modelMissRisk_le g p edges r st i, modelMissRisk_nonneg g p edges r st j]

/-- The part of a full miss price attributable to uncertainty inside
the bin. Exact deadlines have no such uncertainty. -/
def cellShare (st : AlgSpeakerStats ℝ) (r : Fin R) (t x : ℝ) : ℝ :=
  let n := max 1 p.knobs.latGrid
  let i := gridFloorIdx n p.knobs.maxLat x
  if gridPoint n p.knobs.maxLat i < x then
    missPriceShare g p t x * unresolved (forecastBlocks g p r st.total) st i (min n (i+1))
  else 0

theorem report_width (edges : List (H × AlgEdgeEst ℝ)) (r : Fin R) (st : AlgSpeakerStats ℝ)
    (t x : ℝ) (hm : 0 ≤ forecastMissPrice g p) :
    let b := deadlineBand g p (speakerMissRisk g p edges r st) t x
    b.2 - b.1 ≤ forecastMissPrice g p * cellShare g p st r t x ∧ cellShare g p st r t x ≤ 1 := by
  have hs := missPriceShare_bounds g p t x
  dsimp only
  rw [cell_width,cellShare,abs_of_nonneg (mul_nonneg hm hs.1)]
  dsimp only
  split
  · have h := report_change g p edges r st
      (le_min (gridFloorIdx_bound p x) (Nat.le_succ _)) (min_le_left ..)
    rw [← mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_left h (mul_nonneg hm hs.1),
      (mul_le_of_le_one_right hs.1 (unresolved_le ..)).trans hs.2⟩
  exact ⟨(mul_zero _).symm.le,zero_le_one⟩

def reviewShare (u : St × St) (r : Fin R) : ℝ :=
  let x := assocGet u.1.levels r s0
  let y := assocGet (offer g p u) r s0
  let stats := sumWindowStats p.knobs.latGrid
    (u.2.roundHist.map fun rnd => assocGet rnd r (AlgSpeakerStats.empty p.knobs.latGrid))
  if AlgScalar.lt x y || AlgScalar.lt y x then
    (cellShare g p stats r u.1.lastTarget x + cellShare g p stats r u.1.lastTarget y) / 2
  else 0

theorem review_width (u : St × St) (r : Fin R) (hm : 0 ≤ forecastMissPrice g p) :
    uncertainty g p u r / 2 ≤ forecastMissPrice g p * reviewShare g p u r ∧
      reviewShare g p u r ≤ 1 := by
  let st := sumWindowStats p.knobs.latGrid
    (u.2.roundHist.map fun rnd => assocGet rnd r (AlgSpeakerStats.empty p.knobs.latGrid))
  have h := report_width g p u.1.edges r st u.1.lastTarget
  have hx := h (assocGet u.1.levels r 0) hm
  have hy := h (assocGet (offer g p u) r 0) hm
  unfold uncertainty reviewShare
  dsimp only
  split
  · rw [← mul_div_assoc, mul_add]
    exact ⟨div_le_div_of_nonneg_right (add_le_add hx.1 hy.1) (by norm_num),
      (div_le_div_of_nonneg_right (add_le_add hx.2 hy.2) (by norm_num : (0 : ℝ) ≤ 2)).trans
        (by norm_num)⟩
  norm_num

omit [TimingSupport pop] [DecidableEq H] pop in
private theorem rise_exists (prev next : List (Fin R × ℝ)) (h : reviewNeeded p prev next) :
    ∃ r, gridSnap p (assocGet prev r 0) < assocGet prev r 0 ∧
      assocGet prev r 0 < assocGet next r 0 := by
  by_contra hnone
  let f (found : Bool) (r : Fin R) :=
    let x := assocGet prev r (0 : ℝ)
    found || (AlgScalar.lt (gridSnap p x) x && AlgScalar.lt x (assocGet next r 0))
  have he (r : Fin R) : f false r = false := by
    refine Bool.eq_false_iff.mpr ?_
    simp only [f,Bool.false_or]
    intro ht
    obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp ht
    exact hnone ⟨r,of_decide_eq_true hx,of_decide_eq_true hy⟩
  have hl (l : List (Fin R)) : l.foldl f false = false := by
    induction l with
    | nil => rfl
    | cons r l ih => rw [List.foldl_cons,he,ih]
  exact Bool.false_ne_true ((hl (List.finRange R)).symm.trans h)

omit [TimingSupport pop] in
private theorem offer_cases (u : St × St) (r : Fin R) (hl : 0 < p.knobs.maxLat)
    (hs : 0 ≤ p.weights.sync) :
    let y := assocGet (offer g p u) r 0
    gridSnap p y = y ∨ y = drainFloor p u.1.levels r := by
  intro target
  let win := fun i => sumWindowStats p.knobs.latGrid
    (u.2.roundHist.map fun rnd => assocGet rnd i (AlgSpeakerStats.empty p.knobs.latGrid))
  let y := chooseLevelsHystRaw g p u.1.edges u.1.lastTarget win u.1.levels r
  have raw : gridSnap p y = y := by
    obtain ⟨j,hj⟩ := chooseLevelsHystRaw_grid_mem g p u.1.edges u.1.lastTarget win u.1.levels hs
    rw [show y = _ from (hj r).1]
    unfold gridSnap
    dsimp only
    rw [gridFloorIdx_gridPoint hl (hj r).2]
  unfold target
  rw [offer,assocGet_computeLevelList,chooseLevelsHyst]
  split
  · exact Or.inl raw
  change gridSnap p (max y _) = max y _ ∨ max y _ = _
  rcases max_choice y (drainFloor p u.1.levels r) with h|h
  · exact Or.inl (by rw [h, raw])
  · exact Or.inr h

omit [TimingSupport pop] in
/-- A rise cannot come from the continuous descent limit. The proposal
therefore lands on the grid for at least one speaker on a fractional rise. -/
theorem rise_on_grid (u : St × St) (he : reviewNeeded p u.1.levels (offer g p u))
    (hl : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync) (hd : 0 ≤ drainStep p) :
    ∃ r, gridSnap p (assocGet (offer g p u) r 0) = assocGet (offer g p u) r 0 := by
  obtain ⟨r,hx,hy⟩ := rise_exists p _ _ he
  have hn : 0 ≤ assocGet u.1.levels r 0 :=
    (drain_grid_bounds p hl.le (gridFloorIdx_bound p (assocGet u.1.levels r 0))).1.trans hx.le
  have hf : drainFloor p u.1.levels r ≤ assocGet u.1.levels r 0 :=
    max_le hn ((min_le_right ..).trans ((sub_le_self _ hd).trans (min_le_left ..)))
  exact ⟨r,(offer_cases g p u r hl hs).resolve_right
    (fun h => not_lt_of_ge hf (hy.trans_eq h))⟩

private theorem grid_share (u : St × St) (r : Fin R) (hm : 0 ≤ forecastMissPrice g p)
    (hr : gridSnap p (assocGet (offer g p u) r 0) = assocGet (offer g p u) r 0) :
    reviewShare g p u r ≤ 1/2 := by
  have hz (st : AlgSpeakerStats ℝ) :
      cellShare g p st r u.1.lastTarget (assocGet (offer g p u) r 0) = 0 := by
    unfold cellShare
    exact ite_eq_right (not_lt_of_ge hr.ge)
  let st := sumWindowStats p.knobs.latGrid
    (u.2.roundHist.map fun rnd => assocGet rnd r (AlgSpeakerStats.empty p.knobs.latGrid))
  unfold reviewShare
  dsimp only
  split
  · have hw := (report_width g p u.1.edges r st u.1.lastTarget (assocGet u.1.levels r 0) hm).2
    exact div_le_div_of_nonneg_right ((add_le_add hw (hz st).le).trans_eq (add_zero _)) (by norm_num)
  norm_num

/-- Every review has at most 2R − 1 uncertain endpoints among R speakers.
A fractional rise goes to a grid target. -/
theorem review_sum (u : St × St) (he : eligible g p u) (hm : 0 ≤ forecastMissPrice g p)
    (hl : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync) (hd : 0 ≤ drainStep p) :
    ∑ r, reviewShare g p u r ≤ ((max 1 R : ℕ) : ℝ) - 1/2 := by
  obtain ⟨r,hr⟩ := rise_on_grid g p u he.2.2 hl hs hd
  have ha := grid_share g p u r hm hr
  have hw := single_le_sum (s := univ) (f := fun i => 1 - reviewShare g p u i)
    (fun i _ => sub_nonneg.mpr (review_width g p u i hm).2) (mem_univ r)
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hw
  have hR : (R : ℝ) ≤ ((max 1 R : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_right ..)
  linarith only [hw,ha,hR]

/-- Fraction of the full miss price that can be charged for ambiguity. -/
def reviewFactor (R : ℕ) : ℝ := 1 - 1 / (2 * ((max 1 R : ℕ) : ℝ))

omit [TimingSupport pop] [DecidableEq H] pop in
theorem reviewFactor_nonneg : 0 ≤ reviewFactor R := by
  have h : (1 : ℝ) ≤ ((max 1 R : ℕ) : ℝ) := by exact_mod_cast le_max_left 1 R
  exact sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith only [h]))

theorem width_per_speaker (u : St × St) (he : eligible g p u) (hm : 0 ≤ forecastMissPrice g p)
    (hl : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync) (hd : 0 ≤ drainStep p) :
    let a := band g p u
    (a.2-a.1)/2 / (max 1 R : ℕ) ≤ forecastMissPrice g p * reviewFactor R := by
  intro a
  have ht := sum_le_sum (s := univ) (fun r _ => (review_width g p u r hm).1)
  rw [← sum_div, ← mul_sum] at ht
  have hn : (0 : ℝ) < ((max 1 R : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ hn, mul_assoc]
  rw [width]
  refine ht.trans (mul_le_mul_of_nonneg_left
    ((review_sum g p u he hm hl hs hd).trans_eq ?_) hm)
  unfold reviewFactor
  field_simp

theorem worst_per_speaker (u : St × St) (he : eligible g p u) (hm : 0 ≤ forecastMissPrice g p)
    (hl : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync) (hd : 0 ≤ drainStep p) :
    let a := band g p u
    worst (preferRevision a) a / (max 1 R : ℕ) ≤ forecastMissPrice g p * reviewFactor R := by
  intro a
  have hw := width_per_speaker g p u he hm hl hs hd
  dsimp only at hw
  rw [width] at hw
  exact (div_le_div_of_nonneg_right (worst_le_half ..) (Nat.cast_nonneg _)).trans hw

omit [TimingSupport pop] [DecidableEq H] pop in
private theorem combined_eq (R : ℕ) (T X d : ℝ) :
    let n := ((max 1 R : ℕ) : ℝ)
    let a := 1/2 + (X+X)/T
    let b := 1 + (min X d + min X d)/T
    combinedFactor R T X d = (a + (n-1)*max a b)/n := by
  have h : (sQ 1 2 : ℝ) = 1/2 := by
    change ((1 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) = _
    norm_num
  simp only [combinedFactor,h]
  rfl

omit [TimingSupport pop] [DecidableEq H] pop in
/-- Combining the two prices cannot exceed their separate limits. -/
theorem combinedFactor_bounds {T X d : ℝ} (ht : 0 < T) (hx : 0 ≤ X) :
    combinedFactor R T X d ∈ Set.Icc 0 (reviewFactor R + 2*X/T) := by
  let n := ((max 1 R : ℕ) : ℝ)
  have hn : 1 ≤ n := by unfold n; exact_mod_cast le_max_left 1 R
  have hn' : 0 < n := zero_lt_one.trans_le hn
  have hd : (min X d + min X d)/T ≤ (X+X)/T :=
    div_le_div_of_nonneg_right (add_le_add (min_le_left ..) (min_le_left ..)) ht.le
  have he : max (1/2 + (X+X)/T) (1 + (min X d + min X d)/T) ≤ 1 + (X+X)/T :=
    max_le (add_le_add_left (by norm_num) _) (add_le_add_right hd _)
  rw [combined_eq]
  have hu := sub_nonneg.mpr hn
  refine ⟨div_nonneg (add_nonneg (by positivity)
    (mul_nonneg hu (le_max_of_le_left (by positivity)))) hn'.le,?_⟩
  refine (div_le_div_of_nonneg_right (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left he hu)) hn'.le).trans_eq ?_
  change (1/2 + (X+X)/T + (n-1)*(1 + (X+X)/T))/n = 1 - 1/(2*n) + 2*X/T
  field_simp
  ring

omit [TimingSupport pop] in
private theorem offer_travel (u : St × St) (r : Fin R) (hl : 0 < p.knobs.maxLat)
    (hs : 0 ≤ p.weights.sync)
    (hx : 0 ≤ assocGet u.1.levels r 0 ∧ assocGet u.1.levels r 0 ≤ p.knobs.maxLat) :
    |assocGet (offer g p u) r 0 - assocGet u.1.levels r 0| ≤ p.knobs.maxLat := by
  rw [offer,assocGet_computeLevelList]
  have hy := chooseLevelsHyst_bounds g p u.1.edges u.1.lastTarget
    (fun i => sumWindowStats p.knobs.latGrid
      (u.2.roundHist.map fun rnd => assocGet rnd i (AlgSpeakerStats.empty p.knobs.latGrid)))
    u.1.levels hl.le hs r
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ hx.1).trans hy.2,(sub_le_self _ hy.1).trans hx.2⟩

/-- A fractional destination comes only from the descent limit. Its
small motion compensates for the second uncertain endpoint. -/
theorem combined_width (u : St × St) (he : eligible g p u)
    (hm : 0 ≤ forecastMissPrice g p) (ht : 0 < p.knobs.ermRoundDur)
    (hl : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync) (hd : 0 ≤ drainStep p)
    (hold : ∀ r, 0 ≤ assocGet u.1.levels r 0 ∧ assocGet u.1.levels r 0 ≤ p.knobs.maxLat) :
    let T := p.knobs.ermRoundDur
    let X := p.knobs.maxLat
    let M := forecastMissPrice g p
    let x := fun r => assocGet u.1.levels r (0:ℝ)
    let y := fun r => assocGet (offer g p u) r (0:ℝ)
    ((∑ r, uncertainty g p u r)/2 + ∑ r, 2 * (M/T * |y r - x r|)) / (max 1 R : ℕ) ≤
      M * combinedFactor R T X (drainStep p) := by
  intro T X M x y
  let d := min X (drainStep p)
  let a := 1/2 + (X+X)/T
  let b := max a (1 + (d+d)/T)
  let price := fun r => uncertainty g p u r / 2 + 2 * (M/T * |y r - x r|)
  have bound (r) (w z : ℝ) (hw : reviewShare g p u r ≤ w) (hz : |y r - x r| ≤ z) :
      price r ≤ M * (w + (z+z)/T) := by
    have hc := (review_width g p u r hm).1.trans (mul_le_mul_of_nonneg_left hw hm)
    have hj := mul_le_mul_of_nonneg_left hz (div_nonneg hm ht.le)
    refine (add_le_add hc (mul_le_mul_of_nonneg_left hj (by norm_num : (0:ℝ) ≤ 2))).trans_eq ?_
    dsimp only [M,T]
    ring
  have travel (r) : |y r - x r| ≤ X := offer_travel g p u r hl hs (hold r)
  have grid (r) (h : gridSnap p (y r) = y r) : price r ≤ M*a :=
    bound r _ _ (grid_share g p u r hm h) (travel r)
  have all (r) : price r ≤ M*b := by
    rcases offer_cases g p u r hl hs with h|h
    · exact (grid r h).trans (mul_le_mul_of_nonneg_left (le_max_left ..) hm)
    have step : |y r - x r| ≤ drainStep p := by
      have hx := hold r
      change y r = max 0 (min X (min (x r) X - drainStep p)) at h
      rw [h,min_eq_left hx.2,min_eq_right ((sub_le_self _ hd).trans hx.2),
        abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (max_le hx.1 (sub_le_self _ hd)))]
      exact sub_le_comm.mp (le_max_right ..)
    exact (bound r _ d (review_width g p u r hm).2 (le_min (travel r) step)).trans
      (mul_le_mul_of_nonneg_left (le_max_right ..) hm)
  obtain ⟨r,hr⟩ := rise_on_grid g p u he.2.2 hl hs hd
  have h := single_le_sum (s := univ) (f := fun i => M*b - price i)
    (fun i _ => sub_nonneg.mpr (all i)) (mem_univ r)
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  rw [sum_div,← sum_add_distrib,combined_eq, max_eq_right (Fin.pos r),← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  change (∑ i, price i) ≤ M * (a + ((R:ℝ)-1)*b)
  linarith only [h,grid r hr]

end Reports

variable [pop : WorldPrior ℝ] [TimingSupport pop] [DecidableEq H] [Fintype H]
  (dep : Deployment H R) (la : ℕ+) (c : Weights)
  {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)
local notation "U" => UnifiedSpace H R
local notation "cfg" => AlgConfig.ofDeployment dep
local notation "tp" => tightParamsOfDeployment dep la c kn
local notation "S" => unifiedTightSolution dep la c kn
local notation "W" => unifiedWorld dep
local notation "ho" => handoverStep dep la c hk
local notation "sender" => fun p => senderAt dep la c kn ((W) p)

/-! ## Receiver service on the issued trajectory -/

/-- Price on the issued trajectory including the unmodelled rejections
and restart skips. Only the union of the two windows is replaced. -/
def withJoint (p : U) (r : Fin R) (K : ℕ) (slots : ℝ) : ℝ :=
  otherOpportunity dep la c hk true p r K + c.missed * slots +
    c.missed * Gap.skips K ((S).plays ((W) p) la r)

/-- Any prediction of the delivery count and the guard fraction may be
used. These are the implemented receiver tests, with no assumptions on
their accuracy or dependence, on every prefix and every world. -/
theorem receiver_refill (p : U) (r : Fin R) (K : ℕ) (b f : ℝ) :
    let B := Gap.occurrences K (missingWindow dep la c hk p r)
    let D := Gap.occurrences K (switchWindow dep la c hk p r)
    |receiverLossAt dep la c hk p r K - withJoint dep la c hk p r K (jointEstimate K b f)| ≤
      c.missed * jointError K b f B D := by
  intro B D
  have hu : Gap.occurrences K (serviceWindow dep la c hk true p r) ∈
      Set.Icc (max B D) (min (K : ℝ) (B+D)) := by
    exact joint_slots K (missingWindow dep la c hk p r) (switchWindow dep la c hk p r)
  have he := joint_error b f hu
  rw [deliveryService_eq dep la c hk true,deliveryService,withJoint,add_sub_add_right_eq_sub,
    add_sub_add_left_eq_sub,← mul_sub, abs_mul, abs_of_nonneg c.missed.coe_nonneg]
  exact mul_le_mul_of_nonneg_left he c.missed.coe_nonneg

/-- Evaluate a delivery count and a guard fraction for each prefix.
The two observed counts enter only the assessment, never the
sender's decision. -/
def jointPrice (predict : U → Fin R → ℕ → ℝ × ℝ) (p : U) (r : Fin R) (K : ℕ) : ℝ × ℝ :=
  let b := (predict p r K).1
  let f := (predict p r K).2
  let B := Gap.occurrences K (missingWindow dep la c hk p r)
  let D := Gap.occurrences K (switchWindow dep la c hk p r)
  let mid := withJoint dep la c hk p r K (jointEstimate K b f)
  let err := (c.missed : ℝ) * jointError K b f B D
  (mid - err, mid + err)

/-- Bracket the full-prior service term of the receiver comparison
with the same prefix assessment at every horizon. -/
theorem serviceExcessRate_refill (predict : U → Fin R → ℕ → ℝ × ℝ) :
    let q := jointPrice dep la c hk predict
    serviceExcessRate dep la c (kn := kn) ∈ Set.Icc
      (servicePriceRate dep (fun p r K => (q p r K).1))
      (servicePriceRate dep (fun p r K => (q p r K).2)) := by
  intro q
  have hw (p : U) (r : Fin R) (K : ℕ) :
      receiverLossAt dep la c hk p r K ∈ Set.Icc (q p r K).1 (q p r K).2 := by
    let b := (predict p r K).1
    let f := (predict p r K).2
    have h := abs_sub_le_iff.mp (receiver_refill dep la c hk p r K b f)
    exact ⟨sub_le_comm.mp h.2,sub_le_iff_le_add'.mp h.1⟩
  rw [serviceExcessRate_eq dep la c hk]
  exact ⟨servicePriceRate_mono dep (g := receiverLossAt dep la c hk) (fun p r K => (hw p r K).1),
    servicePriceRate_mono dep (f := receiverLossAt dep la c hk) (fun p r K => (hw p r K).2)⟩

variable (b : ℕ)

def reached (p : U) (i : ℕ) : Prop :=
  i = (ho) p (b+1) ∨ ((ho) p b < i ∧ i < (ho) p (b+1) ∧
    ((sender) p i).epochCap < ((sender) p (i+1)).epochCap)

theorem exists_step (p : U) : ∃ i, reached dep la c hk b p i := ⟨_,Or.inl rfl⟩

def step (p : U) := Nat.find (exists_step dep la c hk b p)
local notation "J" => step dep la c hk b

def here (p : U) : Prop := (J) p < (ho) p (b+1)

def states (p : U) : St × St := ((sender) p ((J) p), (sender) p ((J) p+1))

local notation "A" => states dep la c hk b

theorem selected {p : U} (h : here dep la c hk b p) :
    rolled dep la c hk b p ∧ ((A) p).1.epochCap < ((A) p).2.epochCap := by
  rcases Nat.find_spec (exists_step dep la c hk b p) with he | ⟨hl,hu,hc⟩
  · exact (ne_of_lt h he).elim
  exact ⟨⟨_,hl,hu,hc⟩,hc⟩

theorem unique {i : ℕ} {p : U} (hl : (ho) p b < i) (hu : i < (ho) p (b+1))
    (hc : ((sender) p i).epochCap < ((sender) p (i+1)).epochCap) : (J) p = i := by
  have hm : (J) p ≤ i := Nat.find_min' (exists_step dep la c hk b p) (.inr ⟨hl,hu,hc⟩)
  by_contra hn
  rcases Nat.find_spec (exists_step dep la c hk b p) with he | ⟨hj,_,hr⟩
  · exact hu.not_ge (he.ge.trans hm)
  exact round_separation dep la c hk hj hu hr hc (lt_of_le_of_ne hm hn)

def reviewed (p : U) : Prop := here dep la c hk b p ∧ eligible (cfg) (tp) ((A) p)

/-- Live sender state, before any new packet is observed. -/
theorem implemented {p : U} (h : reviewed dep la c hk b p) :
    let u := (A) p
    (u.2.prevLevels,u.2.levels,u.2.switchFrame) =
      schedule (cfg) (tp) u (preferRevision (band (cfg) (tp) u)) ∧
    u.2.roundHist = pushBounded (max 1 kn.ermWindow) u.1.curRoundStats u.1.roundHist := by
  have hc := (selected dep la c hk b h.1).2
  rcases epoch dep la c (kn := kn) p ((J) p) with ⟨he,_⟩ | ⟨⟨x,hx⟩,_⟩
  · exact (hc.ne he.symm).elim
  have hs : ((A) p).2 = (stepHost (cfg) (tp) dep.sender ((A) p).1 ⟨x,.timer⟩).1 := by
    unfold states senderAt tightHostStateAt
    simp only [hx,List.map_append,List.map_singleton,runTightHost_concat]
    rfl
  have hh := h.2
  generalize (A) p = u at hs hc hh ⊢
  rcases u with ⟨s,t⟩
  dsimp only at hs
  subst t
  exact issued (cfg) (tp) s x hc hh

/-- Compare the actual schedule with either decision on the same
sender information. The nominal interval and any error outside it
are priced separately. -/
theorem live_regret {p : U} (h : reviewed dep la c hk b p) :
    let u := (A) p
    let g := band (cfg) (tp) u
    ∃ take, (u.2.prevLevels,u.2.levels,u.2.switchFrame) = schedule (cfg) (tp) u take ∧
      (∀ alt, worst take g ≤ worst alt g) ∧
      ∀ d, regret take d ≤ (∑ r, uncertainty (cfg) (tp) u r) / 2 +
        max 0 (max (g.1 - d) (d - g.2)) := by
  intro u g
  refine ⟨preferRevision g,(implemented dep la c hk b h).1,?_,fun d => ?_⟩
  · intro alt
    rw [minimax]
    cases alt
    · exact min_le_right ..
    · exact min_le_left ..
  · have hm := regret_le g d
    rw [← minimax] at hm
    exact hm.trans (add_le_add (worst_le_half (cfg) (tp) u) le_rfl)

/-! ## Information and the price of bin uncertainty -/

def snapshot (p : U) : St × St :=
  if here dep la c hk b p then (A) p
  else (AlgState.init kn.latGrid, AlgState.init kn.latGrid)

private theorem measurable_step [MeasurableSpace H] [DiscreteMeasurableSpace H] :
    Measurable (J) := by
  have hm (i : ℕ) : Measurable fun p => (sender) p i :=
    (measurable_tightState (cfg) (tp) dep.sender).comp (measurable_views dep la c (kn := kn) i)
  have he (i : ℕ) : Measurable fun p => ((sender) p i).epochCap :=
    measurable_roundFields.fst.comp (hm i)
  have hh := measurable_handoverStep dep la c hk
  refine measurable_find (p := fun p i => reached dep la c hk b p i) (exists_step dep la c hk b) ?_
  intro i
  exact (measurableSet_eq_fun measurable_const (hh (b+1))).union
      ((measurableSet_lt (hh b) measurable_const).inter
        ((measurableSet_lt measurable_const (hh (b+1))).inter (measurableSet_lt (he i) (he (i+1)))))

theorem measurable_snapshot [MeasurableSpace H] [DiscreteMeasurableSpace H] :
    Measurable (snapshot dep la c hk b) := by
  have hm (i : ℕ) : Measurable fun p => (sender) p i :=
    (measurable_tightState (cfg) (tp) dep.sender).comp (measurable_views dep la c (kn := kn) i)
  have hh := measurable_handoverStep dep la c hk
  have hj := measurable_step dep la c hk b
  exact Measurable.ite (measurableSet_lt hj (hh (b+1)))
    (measurable_sample (f := sender) hm hj) measurable_const

@[instance_reducible] def information : MeasurableSpace U :=
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  MeasurableSpace.comap (snapshot dep la c hk b) inferInstance

theorem information_le :
    information dep la c hk b ≤ inferInstanceAs (MeasurableSpace U) := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  exact (measurable_snapshot dep la c hk b).comap_le

local notation "M" => (c.missed : ℝ) * dep.rate
local notation "obs" => snapshot dep la c hk b

private theorem eligible_here {p : U} (he : eligible (cfg) (tp) ((obs) p)) :
    here dep la c hk b p := by
  by_contra h
  rw [snapshot,ite_eq_right h] at he
  exact (Nat.lt_irrefl 0) he.1

/-- The selected group regret per speaker, scaled by exposure. -/
def allowance (e : ℝ≥0) (p : U) : ℝ :=
  let u := (obs) p
  let a := band (cfg) (tp) u
  if eligible (cfg) (tp) u then
    e * (worst (preferRevision a) a / (max 1 R : ℕ)) else 0

theorem allowance_observable (e : ℝ≥0) :
    Measurable[information dep la c hk b] (allowance dep la c hk b e) := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  have hm : Measurable[information dep la c hk b] (obs) := comap_measurable _
  have h := signals (cfg) (tp)
  have ha := h.2.comp hm
  unfold allowance
  simp only [minimax]
  exact Measurable.ite (hm h.1) (measurable_const.mul
    (((measurable_const.max ha.fst.neg).min (measurable_const.max ha.snd)).div_const _))
    measurable_const

theorem allowance_bounds (e : ℝ≥0) (p : U) :
    allowance dep la c hk b e p ∈ Set.Icc 0
      (if rolled dep la c hk b p then e * ((M) * reviewFactor R) else 0) := by
  have h := mul_nonneg c.missed.coe_nonneg dep.rate_pos.le
  simp only [allowance,minimax]
  by_cases he : eligible (cfg) (tp) ((obs) p)
  · rw [ite_eq_left he]
    have hh := eligible_here dep la c hk b he
    rw [ite_eq_left (selected dep la c hk b hh).1]
    have hw := worst_per_speaker (cfg) (tp) ((obs) p) he h
      hk.maxLat_pos c.sync.coe_nonneg (drain_nonneg dep la c hk)
    simp only [minimax] at hw
    exact ⟨mul_nonneg e.coe_nonneg (div_nonneg
        (le_min (le_max_left ..) (le_max_left ..)) (Nat.cast_nonneg _)),
      mul_le_mul_of_nonneg_left hw e.coe_nonneg⟩
  rw [ite_eq_right he]
  refine ⟨le_rfl, ?_⟩
  split
  · exact mul_nonneg e.coe_nonneg (mul_nonneg h reviewFactor_nonneg)
  · exact le_rfl

/-- The half-width comparison on the live decision without conditioning
the prior on any review. Off a review the ambiguity charge is zero. -/
theorem allowance_le_width (e : ℝ≥0) (p : U) :
    allowance dep la c hk b e p ≤ if reviewed dep la c hk b p then
      e * (((∑ r, uncertainty (cfg) (tp) ((A) p) r) / 2) / (max 1 R : ℕ)) else 0 := by
  by_cases hh : here dep la c hk b p
  · simp only [allowance,snapshot,hh,↓reduceIte,reviewed,true_and]
    split
    · exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (worst_le_half ..) (Nat.cast_nonneg _)) e.coe_nonneg
    · exact le_rfl
  · have he := mt (eligible_here dep la c hk b (p := p)) hh
    simp only [allowance,he,↓reduceIte,reviewed,hh,false_and,le_refl]

def risk (e : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (allowance dep la c hk b e p) ∂unifiedMeasure

/-- The expected charge for a review is bounded by the unresolved
mass of the reported bins, including the renewal-adjusted model share.
Both commands are evaluated on the same retained reports. -/
theorem risk_le_reports (e : ℝ≥0) :
    risk dep la c hk b e ≤ ∫⁻ p, ENNReal.ofReal (if reviewed dep la c hk b p then
      e * (((M) * ∑ r, reviewShare (cfg) (tp) ((A) p) r) / (max 1 R : ℕ)) else 0) ∂unifiedMeasure := by
  refine lintegral_mono fun p => ENNReal.ofReal_le_ofReal
    ((allowance_le_width dep la c hk b e p).trans ?_)
  split
  · refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
      e.coe_nonneg
    rw [sum_div,mul_sum]
    exact sum_le_sum fun r _ => (review_width (cfg) (tp) ((A) p) r
      (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le)).1
  · exact le_rfl

/-- A price paid only at completed rounds. Their spacing in captured
blocks controls the total at any horizon, including on holds. -/
private theorem round_bound (B : ℕ) (α : ℝ≥0) {q : ℝ} (hq : 0 ≤ q)
    (f : ℕ → U → ℝ) (hf : ∀ j, Measurable (f j))
    (hw : ∀ j p, f j p ∈ Set.Icc 0
      (if rolled dep la c hk j p then exposure dep kn B α * ((M)*q) else 0)) :
    ∑ j ∈ range B, (∫⁻ p, ENNReal.ofReal (f j p) ∂unifiedMeasure) ≤
      α * c.missed * ENNReal.ofReal dep.rate * ENNReal.ofReal q := by
  let e := exposure dep kn B α
  let v := fun j p => ENNReal.ofReal (f j p)
  rw [← lintegral_finsetSum (f := v) _ (fun j _ => ENNReal.measurable_ofReal.comp (hf j))]
  have hx : ENNReal.ofReal (rounds dep kn B * (e * ((M)*q))) ≤
      α * c.missed * ENNReal.ofReal dep.rate * ENNReal.ofReal q := by
    rw [← mul_assoc (e : ℝ),← mul_assoc (rounds dep kn B),ENNReal.ofReal_mul' hq]
    exact mul_le_mul_left (normalizeExposure dep c hk B α) _
  refine le_trans ?_ hx
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal
    (rounds dep kn B * (e * ((M)*q)))) ?_).trans
    (by rw [lintegral_const, measure_univ, mul_one])
  intro p
  dsimp only [v]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => (hw j p).1)]
  exact ENNReal.ofReal_le_ofReal (sum_rolled dep la c hk p B e
    (mul_nonneg (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le) hq) _
    (fun j => (hw j p).2))

/-- The sum of the actual ambiguity charges is bounded independently
of the horizon. The cap is coarse for the full stream. -/
theorem risk_uniform (B : ℕ) (α : ℝ≥0) :
    ∑ j ∈ range B, risk dep la c hk j (exposure dep kn B α) ≤
      α * c.missed * ENNReal.ofReal dep.rate * ENNReal.ofReal (reviewFactor R) :=
  round_bound dep la c hk B α reviewFactor_nonneg
    (fun j => allowance dep la c hk j (exposure dep kn B α))
    (fun j => (allowance_observable dep la c hk j _).mono (information_le dep la c hk j) le_rfl)
    (fun j => allowance_bounds dep la c hk j _)

/-! ## Cost of pricing the motion with a receiver report -/

/-- The actual lag of the next due position and the retained pace at
the review. Only the analysis may read the receiver and true clocks. -/
def atReview (p : U) (r : Fin R) : ℝ × ℝ :=
  let w := (W) p
  currentStock (cfg) (tp) r w.source.capture (w.speaker r).out
    (tightHostStateAt dep la c kn w la (dep.host r) ((J) p))

/-- Reprice both motions, leaving every other prediction unchanged.
Subtracting the new fee shifts both gain endpoints by the same amount.
If the sender had to fall back, leave the entire fallback discrepancy
in the continuation error. -/
def repricing (p : U) : ℝ × ℝ :=
  let u := (obs) p
  let next := offer (cfg) (tp) u
  let x := fun r => assocGet u.1.levels r (0:ℝ)
  let y := fun r => assocGet next r (0:ℝ)
  let reported := reportedStock (tp) u.1.curRoundStats
  let actual := atReview dep la c hk b p
  (stockChange (cfg) (tp) u.1.curRoundStats u.1.levels next).elim (0,0) fun fee =>
    (fee - ∑ r, marginal (cfg) (tp) (x r) (y r) (actual r),
      ∑ r, marginalError (cfg) (tp) (x r) (y r) (reported r) (actual r))

local notation "shift" => repricing dep la c hk b

/-- Compare the price actually used by the sender with the identical
forecast evaluated from the current playhead. The steady reference
and the longer horizon cancel before taking absolute values. -/
theorem repricing_eq (p : U) :
    let u := (obs) p
    let next := offer (cfg) (tp) u
    let x := fun r => assocGet u.1.levels r (0:ℝ)
    let y := fun r => assocGet next r (0:ℝ)
    let base := motionPrice (cfg) (tp) u.1.levels y
    let cost := (stockChange (cfg) (tp) u.1.curRoundStats u.1.levels next).elim base fun _ =>
      base + ∑ r, (marginal (cfg) (tp) (x r) (y r) (atReview dep la c hk b p r) -
        marginal (cfg) (tp) (x r) (y r) (x r,0))
    reviewMotion (cfg) (tp) u.1.curRoundStats u.1.levels next - cost = ((shift) p).1 := by
  intro u next x y base cost
  unfold cost repricing
  dsimp only
  cases h : stockChange (cfg) (tp) u.1.curRoundStats u.1.levels next with
  | none =>
    unfold reviewMotion
    simp only [h,Option.elim_none]
    exact sub_self base
  | some fee =>
    rw [motion_eq _ _ _ _ _ h,sum_sub_distrib,sum_sub_distrib]
    simp only [Option.elim_some,stock_sum _ _ _ _ _ h]
    dsimp only [base,x,y,u,next]
    ring

private theorem current_levels (p : U) (r : Fin R) :
    let x := assocGet ((obs) p).1.levels r (0:ℝ)
    0 ≤ x ∧ x ≤ kn.maxLat := by
  unfold snapshot
  split
  · exact (stored_levels dep la c hk ((W) p) (Fin.pos r) ((J) p)).2 r
  · exact ⟨le_rfl,hk.maxLat_pos.le⟩

/-- Keep each speaker's travel distance until combining the two prices. -/
theorem repricing_travel (p : U) :
    let u := (obs) p
    let x := fun r => assocGet u.1.levels r (0:ℝ)
    let y := fun r => assocGet (offer (cfg) (tp) u) r (0:ℝ)
    |((shift) p).1| ≤ ((shift) p).2 ∧
    ((shift) p).2 ≤ ∑ r, 2 * ((M)/kn.ermRoundDur * |y r-x r|) := by
  intro u x y
  have hm := mul_nonneg c.missed.coe_nonneg dep.rate_pos.le
  have hp := hk.ermRoundDur_pos
  unfold repricing
  dsimp only
  cases h : stockChange (cfg) (tp) ((obs) p).1.curRoundStats ((obs) p).1.levels
      (offer (cfg) (tp) ((obs) p)) with
  | none => exact ⟨(abs_zero).le,sum_nonneg fun _ _ => by positivity⟩
  | some fee =>
    have hh (r) := marginal_bounds (cfg) (tp) (x r) (y r)
      (reportedStock (tp) u.1.curRoundStats r) (atReview dep la c hk b p r)
      hp hk.speedBound_nonneg hm c.roughness.coe_nonneg
    simp only [Option.elim_some]
    constructor
    · rw [stock_sum _ _ _ _ _ h,← sum_sub_distrib]
      exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun r _ => (hh r).1)
    · exact sum_le_sum fun r _ => (hh r).2.trans_eq (two_mul _).symm

/-- The error depends on the same realized decision and report. The
second inequality uses just the maximum possible change of delay. -/
theorem repricing_bounds (p : U) :
    |((shift) p).1| ≤ ((shift) p).2 ∧
    ((shift) p).2 ≤ ((max 1 R : ℕ) : ℝ) * ((M) * (2*kn.maxLat/kn.ermRoundDur)) := by
  have hm := mul_nonneg c.missed.coe_nonneg dep.rate_pos.le
  have hp := hk.ermRoundDur_pos
  have hq := hk.maxLat_pos
  have hn := mul_nonneg hm (show 0 ≤ 2*kn.maxLat/kn.ermRoundDur by positivity)
  have hr := repricing_travel dep la c hk b p
  refine ⟨hr.1,hr.2.trans ?_⟩
  refine (sum_le_sum (g := fun _ => (M)*(2*kn.maxLat/kn.ermRoundDur)) fun r _ => ?_).trans ?_
  · have hl := offer_travel (cfg) (tp) ((obs) p) r hq c.sync.coe_nonneg
      (current_levels dep la c hk b p r)
    change _ ≤ kn.maxLat at hl
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl
      (div_nonneg hm hp.le)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
    ring
  · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_right ..)) hn

private theorem measurable_atReview (r : Fin R) :
    Measurable fun p => atReview dep la c hk b p r := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  let state := fun p i => tightHostStateAt dep la c kn ((W) p) la (dep.host r) i
  have hw := unifiedWorld_measurableWorld dep
  have hst (i : ℕ) : Measurable fun p => state p i :=
    (measurable_tightState (cfg) (tp) (dep.host r)).comp
      ((measurable_pi_apply _).comp ((comap_measurable _).fst.comp
        (measurable_codedState_toState.comp (measurable_codedStates_of_world hw
          (unifiedTightSolution_codedMeasurable dep la c kn) la i))))
  have hs := (measurable_sample (f := state) hst (measurable_step dep la c hk b)).fst
  have hl := measurable_assocGet (measurable_algState_g5.comp hs).snd.snd.snd.fst
    (measurable_const (a := r)) (measurable_const (a := (none : Option (PlayMemory ℝ))))
  have hk' := (measurable_assocGet (measurable_algState_g3.comp hs).snd.fst
    (measurable_const (a := r)) (measurable_const (a := 0))).mul_const ((cfg).outBlock r)
  have ht : Measurable fun z : U × ℕ => (((W) z.1).speaker r).out z.2 :=
    measurable_from_prod_countable_left (hw.out r)
  have hc : Measurable fun z : U × ℕ => ((W) z.1).source.capture z.2 :=
    measurable_from_prod_countable_left hw.capture
  unfold atReview currentStock
  refine measurable_option_elim measurable_const ?_ hl
  have hx : Measurable fun z : U × PlayMemory ℝ => z.2.2.1 + (1-kn.speedBound) :=
    measurable_snd.snd.fst.add_const _
  have hi := Nat.measurable_floor.comp hx
  have hf := hc.comp (measurable_fst.prodMk hi)
  have hcap := hf.add ((hx.sub ((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp hi)).mul
    ((hc.comp (measurable_fst.prodMk (hi.add_const 1))).sub hf))
  exact (((ht.comp (measurable_id.prodMk hk')).comp measurable_fst).sub hcap).prodMk
    measurable_snd.snd.snd.fst

private theorem measurable_reported [MeasurableSpace H] [DiscreteMeasurableSpace H] (r : Fin R) :
    Measurable fun p => reportedStock (tp) ((obs) p).1.curRoundStats r := by
  have hh := (measurable_algState_g5.comp (measurable_snapshot dep la c hk b).fst).fst
  have hd := (comap_measurable algSpeakerStatsEmbed).snd.snd.snd.snd.snd.snd.snd.comp
    (measurable_assocGet hh (measurable_const (a := r))
      (measurable_const (a := AlgSpeakerStats.empty kn.latGrid)))
  exact measurable_option_elim measurable_const measurable_snd.snd hd

theorem measurable_repricing : Measurable (shift) := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  have hs := measurable_snapshot dep la c hk b
  have he := (measurable_algState_g1.comp hs.fst).snd.snd.snd.fst
  have ht := (measurable_algState_g2.comp hs.fst).snd.snd.snd.snd
  have hprev := (measurable_algState_g5.comp hs.fst).snd.snd.fst
  have hh := (measurable_algState_g5.comp hs.snd).snd.fst
  have hn := measurable_computeLevelList (cfg) (tp) he ht hh hprev
  have hx (r : Fin R) := measurable_assocGet hprev (measurable_const (a := r))
    (measurable_const (a := (0:ℝ)))
  have hy (r : Fin R) := measurable_assocGet hn (measurable_const (a := r))
    (measurable_const (a := (0:ℝ)))
  let x := fun p r => assocGet ((obs) p).1.levels r (0:ℝ)
  let y := fun p r => assocGet (offer (cfg) (tp) ((obs) p)) r (0:ℝ)
  have ha := measurable_atReview dep la c hk b
  have hm (r) : Measurable fun p => marginal (cfg) (tp) (x p r) (y p r)
      (atReview dep la c hk b p r) :=
    (measurable_stockValue (cfg) (tp) (ha r).fst (ha r).snd (hy r)).sub
      (measurable_stockValue (cfg) (tp) (ha r).fst (ha r).snd (hx r))
  have hd (r) : Measurable fun p => marginalError (cfg) (tp) (x p r) (y p r)
      (reportedStock (tp) ((obs) p).1.curRoundStats r) (atReview dep la c hk b p r) := by
    have hr := measurable_reported dep la c hk b r
    have dv := (hr.snd.sub (ha r).snd).abs
    have dl := (hr.fst.sub (ha r).fst).abs
    have hz : Measurable fun p => (M) / kn.ermRoundDur * |y p r - x p r| :=
      measurable_const.mul ((hy r).sub (hx r)).abs
    have hj : Measurable fun p => (M) / kn.ermRoundDur *
        (|((reportedStock (tp) ((obs) p).1.curRoundStats r).1 - (atReview dep la c hk b p r).1)| +
          (kn.ermRoundDur / sQ 4 1) *
          |(reportedStock (tp) ((obs) p).1.curRoundStats r).2 - (atReview dep la c hk b p r).2|) :=
      measurable_const.mul (dl.add (measurable_const.mul dv))
    have hs := (hr.snd.abs.add (ha r).snd.abs).const_add (kn.speedBound + kn.speedBound)
    have hw := hz.min (hj.add ((hs.mul dv).const_mul
      (((c.roughness:ℝ) + c.roughness)/(kn.ermRoundDur*kn.ermRoundDur))))
    exact hw.add hw
  unfold repricing
  refine measurable_option_elim measurable_const ?_ (measurable_stockChange (cfg) (tp)
    (measurable_algState_g5.comp hs.fst).fst hprev hn)
  exact (measurable_snd.sub ((Finset.measurable_fun_sum _ fun r _ => hm r).comp measurable_fst)).prodMk
    ((Finset.measurable_fun_sum _ fun r _ => hd r).comp measurable_fst)

omit [TimingSupport pop] pop in
private theorem worst_shift (take : Bool) (g : ℝ × ℝ) (x : ℝ) :
    worst take (g.1+x,g.2+x) - worst take g ≤ |x| := by
  refine (le_abs_self _).trans ?_
  cases take
  · change |max 0 (g.2+x) - max 0 g.2| ≤ |x|
    rw [max_comm,max_comm 0 g.2]
    exact (abs_max_sub_max_le_abs ..).trans_eq (by rw [add_sub_cancel_left])
  · change |max 0 (-(g.1+x)) - max 0 (-g.1)| ≤ |x|
    rw [max_comm,max_comm 0 (-g.1)]
    exact (abs_max_sub_max_le_abs ..).trans_eq (by rw [neg_sub_neg,sub_add_cancel_left,abs_neg])

/-- Evaluate the action already taken at the two repriced endpoints.
Only the acquisition fee changes. No receiver state is revealed to
the sender or to the policy choosing the other action. -/
def reassessed (e : ℝ≥0) (p : U) : ℝ :=
  let u := (obs) p
  let g := band (cfg) (tp) u
  let x := ((shift) p).1
  if eligible (cfg) (tp) u then
    e * (worst (preferRevision g) (g.1+x,g.2+x) / (max 1 R : ℕ)) else 0

theorem measurable_reassessed (e : ℝ≥0) : Measurable (reassessed dep la c hk b e) := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  have hm := measurable_snapshot dep la c hk b
  have hs := signals (cfg) (tp)
  have hg := hs.2.comp hm
  have hx := (measurable_repricing dep la c hk b).fst
  have ht := measurableSet_lt ((measurable_const (a := (0:ℝ))).max hg.fst.neg)
    ((measurable_const (a := (0:ℝ))).max hg.snd)
  have hd : Measurable fun p =>
      let g := band (cfg) (tp) ((obs) p)
      let x := ((shift) p).1
      worst (preferRevision g) (g.1+x,g.2+x) := by
    have he (g : ℝ × ℝ) (x : ℝ) :
        worst (preferRevision g) (g.1+x,g.2+x) =
          if max 0 (-g.1) < max 0 g.2 then max 0 (-(g.1+x)) else max 0 (g.2+x) := by
      change worst (decide (max 0 (-g.1) < max 0 g.2)) _ = _
      split <;> rename_i h
      · rw [decide_eq_true h]; rfl
      · rw [decide_eq_false h]; rfl
    simp only [he]
    exact Measurable.ite ht ((measurable_const (a := (0:ℝ))).max (hg.fst.add hx).neg)
      ((measurable_const (a := (0:ℝ))).max (hg.snd.add hx))
  exact Measurable.ite (hm hs.1) (measurable_const.mul (hd.div_const _)) measurable_const

theorem reassessed_nonneg (e : ℝ≥0) (p : U) : 0 ≤ reassessed dep la c hk b e p := by
  unfold reassessed
  dsimp only
  split
  · refine mul_nonneg e.coe_nonneg (div_nonneg ?_ (Nat.cast_nonneg _))
    unfold worst regret
    split <;> exact le_max_left ..
  exact le_rfl

/-- Only a deterioration of the chosen action's worst regret is charged.
Favorable estimation errors and dominance margins can erase this charge. -/
def deterioration (e : ℝ≥0) (p : U) : ℝ :=
  max 0 (reassessed dep la c hk b e p - allowance dep la c hk b e p)

private theorem measurable_deterioration (e : ℝ≥0) :
    Measurable (deterioration dep la c hk b e) :=
  measurable_const.max ((measurable_reassessed dep la c hk b e).sub
    ((allowance_observable dep la c hk b e).mono (information_le dep la c hk b) le_rfl))

theorem deterioration_bounds (e : ℝ≥0) (p : U) :
    deterioration dep la c hk b e p ≤
        (if reviewed dep la c hk b p then e * (((shift) p).2 / (max 1 R : ℕ)) else 0) ∧
      deterioration dep la c hk b e p ≤
        if rolled dep la c hk b p then e * ((M)*(2*kn.maxLat/kn.ermRoundDur)) else 0 := by
  have hp := hk.ermRoundDur_pos
  have hq := hk.maxLat_pos
  have hm := mul_nonneg c.missed.coe_nonneg dep.rate_pos.le
  have hn := mul_nonneg e.coe_nonneg (mul_nonneg hm
    (show 0 ≤ 2*kn.maxLat/kn.ermRoundDur by positivity))
  have hr := repricing_bounds dep la c hk b p
  have hd : (0:ℝ) < ((max 1 R : ℕ) : ℝ) := by positivity
  by_cases he : eligible (cfg) (tp) ((obs) p)
  · have hh := eligible_here dep la c hk b he
    have ha : reviewed dep la c hk b p := ⟨hh,by rwa [snapshot,ite_eq_left hh] at he⟩
    rw [ite_eq_left ha,ite_eq_left (selected dep la c hk b hh).1]
    suffices ht : deterioration dep la c hk b e p ≤ e * (((shift) p).2 / (max 1 R : ℕ)) by
      exact ⟨ht,ht.trans (mul_le_mul_of_nonneg_left ((div_le_iff₀ hd).mpr
        (hr.2.trans_eq (mul_comm ..))) e.coe_nonneg)⟩
    simp only [deterioration,reassessed,allowance,he,↓reduceIte,← mul_sub,← sub_div]
    exact max_le (mul_nonneg e.coe_nonneg (div_nonneg ((abs_nonneg _).trans hr.1) hd.le))
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        ((worst_shift ..).trans hr.1) hd.le) e.coe_nonneg)
  · simp only [deterioration,reassessed,allowance,he,↓reduceIte,sub_zero,max_self]
    exact ⟨by split
              · exact mul_nonneg e.coe_nonneg (div_nonneg ((abs_nonneg _).trans hr.1) hd.le)
              · exact le_rfl, by split <;> first | exact hn | exact le_rfl⟩

def feedbackRisk (e : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (deterioration dep la c hk b e p) ∂unifiedMeasure

/-- The state-error bound is integrated on the same world as the
event of a review, with no independence or accuracy assumption. -/
theorem feedbackRisk_le (e : ℝ≥0) :
    feedbackRisk dep la c hk b e ≤ ∫⁻ p, ENNReal.ofReal
      (if reviewed dep la c hk b p then e * (((shift) p).2 / (max 1 R : ℕ)) else 0) ∂unifiedMeasure :=
  lintegral_mono fun p => ENNReal.ofReal_le_ofReal (deterioration_bounds dep la c hk b e p).1

/-- Every clock, report and availability process may depend on the
same prior. Total exposure controls the sum even over long horizons. -/
theorem feedback_uniform (B : ℕ) (α : ℝ≥0) :
    ∑ j ∈ range B, feedbackRisk dep la c hk j (exposure dep kn B α) ≤
      α * c.missed * ENNReal.ofReal dep.rate * ENNReal.ofReal (2*kn.maxLat/kn.ermRoundDur) := by
  exact round_bound dep la c hk B α
    (div_nonneg (mul_nonneg (by norm_num) hk.maxLat_pos.le) hk.ermRoundDur_pos.le)
    (fun j => deterioration dep la c hk j (exposure dep kn B α))
    (fun j => measurable_deterioration dep la c hk j _)
    (fun j p => ⟨le_max_left ..,(deterioration_bounds dep la c hk j _ p).2⟩)

/-! ## A choice in the networked Bellman comparison -/

local notation "livePolicy" => live dep la c hk
local notation "HostLog" => List (Event H R (AlgMsg H R ℝ × CodedSend))

/-- The other schedule on exactly the gated sync messages. Preserve
clock fields, feedback, send order, timers and the bandwidth budget.
Membership below also requires a complete admissible continuation. -/
def opposite (u : St × St) (v : HostLog) : CodedAction H (AlgMsg H R ℝ) :=
  let a := (runHostStep (cfg) (tp) dep.sender (v.map toAlgEvent)).2
  let change := schedule (cfg) (tp) u (!preferRevision (band (cfg) (tp) u))
  let sends := a.sends.map fun (dst,msg,sym) =>
    match msg with
    | .sync info =>
      let next := {info with
        prevLevels := change.1, levels := change.2.1, switchFrame := change.2.2}
      (dst, AlgMsg.sync next, sym)
    | _ => (dst,msg,sym)
  AlgAction.toCodedAction (DerivedParams.fecKPos (tp)) (cfg).capBlock {a with sends}

def through (τ : Policy dep la c kn) : Prop :=
  afterAction dep la c hk b (livePolicy) τ ∧
    ∀ p j, j ≤ (J) p → τ.val.states ((W) p) la j = (S).states ((W) p) la j

def unchanged (τ : Policy dep la c kn) (p : U) : Prop :=
  τ.val.states ((W) p) la ((J) p+1) = (S).states ((W) p) la ((J) p+1)

def keep (τ : Policy dep la c kn) : Prop :=
  through dep la c hk b τ ∧ ∀ p, here dep la c hk b p → unchanged dep la c hk b τ p

def menu (τ : Policy dep la c kn) : Prop :=
  through dep la c hk b τ ∧ ∀ p, here dep la c hk b p →
    unchanged dep la c hk b τ p ∨ (reviewed dep la c hk b p ∧
      let v := senderViews dep la c (kn := kn) p ((J) p+1)
      τ.val dep.sender v = opposite dep la c (kn := kn) ((A) p) v)

local notation "F" => keep dep la c hk b
local notation "G" => menu dep la c hk b

theorem before_keep {τ : Policy dep la c kn} (h : before dep la c hk (b+1) τ) : (F) τ := by
  refine ⟨⟨next_after dep la c hk b h,fun p j hj => h.1 p j (hj.trans ?_)⟩,
    fun p hh => h.1 p _ hh⟩
  exact Nat.find_min' (exists_step dep la c hk b p) (.inl rfl)

theorem keep_menu {τ : Policy dep la c kn} (h : (F) τ) : (G) τ :=
  ⟨h.1, fun p hh => .inl (h.2 p hh)⟩

variable (L : ℝ≥0) (n : ℕ)
local notation "V" => fullValue dep la c (kn := kn) L n

def loss := (V) (F) - (V) (G)

/-- Retain the exact prices of all decisions before and after this
choice. The middle term is the only one being estimated. -/
def parts (x : ℝ≥0∞) : ℝ≥0∞ :=
  (value dep la c L n hk (b+1) - (V) (F)) + x + ((V) (G) - chosenValue dep la c L n hk b)

theorem between_eq :
    parts dep la c hk b L n (loss dep la c hk b L n) = betweenLoss dep la c L n hk b := by
  have hf : (V) (F) ≤ value dep la c L n hk (b+1) :=
    le_iInf fun τ => le_iInf fun h => iInf_le_of_le τ
      (iInf_le_of_le (before_keep dep la c hk b h) le_rfl)
  have hg : (V) (G) ≤ (V) (F) :=
    le_iInf fun τ => le_iInf fun h => iInf_le_of_le τ
      (iInf_le_of_le (keep_menu dep la c hk b h) le_rfl)
  have ha : chosenValue dep la c L n hk b ≤ (V) (G) :=
    le_iInf fun τ => le_iInf fun h => iInf_le_of_le τ (iInf_le_of_le h.1.1 le_rfl)
  unfold parts loss
  rw [tsub_add_tsub_cancel hf hg,tsub_add_tsub_cancel (hg.trans hf) ha]
  rfl

/-- Posterior advantage of the competing continuation in actual
clipped cost per second. This includes all five costs, all receivers
and every later action on the same world. -/
def posterior (π τ : Policy dep la c kn) : U → ℝ :=
  unifiedMeasure[difference dep la c L n π τ | information dep la c hk b]

/-- Average the repriced regret with the same information as the cost
difference. The current receiver state is hidden from the sender. -/
def predictedRisk (e : ℝ≥0) : U → ℝ :=
  unifiedMeasure[reassessed dep la c hk b e | information dep la c hk b]

theorem integrable_reassessed (e : ℝ≥0) :
    Integrable (reassessed dep la c hk b e) unifiedMeasure := by
  let q := (e : ℝ) * ((M) * reviewFactor R) +
    (e : ℝ) * ((M) * (2 * kn.maxLat / kn.ermRoundDur))
  refine (integrable_const (max 0 q)).mono'
    (measurable_reassessed dep la c hk b e).aestronglyMeasurable ?_
  refine Eventually.of_forall fun p => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (reassessed_nonneg dep la c hk b e p)]
  have ht : reassessed dep la c hk b e p ≤ allowance dep la c hk b e p +
      deterioration dep la c hk b e p := sub_le_iff_le_add'.mp (le_max_right ..)
  refine ht.trans ((add_le_add (allowance_bounds dep la c hk b e p).2
    (deterioration_bounds dep la c hk b e p).2).trans ?_)
  split
  · exact le_max_right ..
  · rw [add_zero]
    exact le_max_left ..

private theorem predictedRisk_nonneg (e : ℝ≥0) :
    0 ≤ᵐ[unifiedMeasure] predictedRisk dep la c hk b e :=
  condExp_nonneg (Eventually.of_forall (reassessed_nonneg dep la c hk b e))

/-- Posterior advantage beyond the conditional price of this review.
The conditional expectation precedes the positive part. -/
def bill (e : ℝ≥0) (π τ : Policy dep la c kn) : ℝ≥0∞ :=
  let z := posterior dep la c hk b L n π τ
  (∫⁻ p, ENNReal.ofReal (max 0 (z p - predictedRisk dep la c hk b e p)) ∂unifiedMeasure) -
    ∫⁻ p, ENNReal.ofReal (max 0 (-z p)) ∂unifiedMeasure

/-- A conditional mean can only decrease the expected positive shortfall.
Take the difference on one world before projecting both sides. -/
private theorem shortfall_le (e : ℝ≥0) {d : U → ℝ} (hd : Integrable d unifiedMeasure) :
    (∫⁻ p, ENNReal.ofReal (max 0 (unifiedMeasure[d | information dep la c hk b] p -
      predictedRisk dep la c hk b e p)) ∂unifiedMeasure) ≤
    ∫⁻ p, ENNReal.ofReal (max 0 (d p - reassessed dep la c hk b e p)) ∂unifiedMeasure := by
  let a := reassessed dep la c hk b e
  let ι := information dep la c hk b
  have ha := integrable_reassessed dep la c hk b e
  have hi : Integrable (unifiedMeasure[d-a | ι]) unifiedMeasure := integrable_condExp
  have h := ENNReal.ofReal_le_ofReal
    (Selection.opportunity_le (information_le dep la c hk b) (hd.sub ha))
  unfold Selection.opportunity at h
  rw [ofReal_integral_eq_lintegral_ofReal (Selection.opportunity_integrable hi)
        (Eventually.of_forall fun _ => le_max_left ..),
      ofReal_integral_eq_lintegral_ofReal (Selection.opportunity_integrable (hd.sub ha))
        (Eventually.of_forall fun _ => le_max_left ..)] at h
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) h
  filter_upwards [condExp_sub hd ha ι] with p hp
  rw [hp]
  rfl

/-- Relative to charging each hidden state separately, projecting the
regret never increases the bill. The credit for harmful alternatives
is unchanged. -/
theorem bill_le_unprojected (e : ℝ≥0) (π τ : Policy dep la c kn) :
    let z := posterior dep la c hk b L n π τ
    bill dep la c hk b L n e π τ ≤
      (∫⁻ p, ENNReal.ofReal (max 0 (z p - reassessed dep la c hk b e p)) ∂unifiedMeasure) -
        ∫⁻ p, ENNReal.ofReal (max 0 (-z p)) ∂unifiedMeasure := by
  intro z
  have hi : Integrable z unifiedMeasure := integrable_condExp
  have hm : StronglyMeasurable[information dep la c hk b] z := stronglyMeasurable_condExp
  have h := shortfall_le dep la c hk b e hi
  rw [condExp_of_stronglyMeasurable (information_le dep la c hk b) hm hi] at h
  exact tsub_le_tsub h le_rfl

/-- Bound the bill by actual paired continuation costs with no posterior
terms. Keep the review charge and both continuations on the same draw. -/
theorem bill_le_replay (e : ℝ≥0) (π τ : Policy dep la c kn) :
    bill dep la c hk b L n e π τ ≤ ∫⁻ p, ENNReal.ofReal
      (max 0 (difference dep la c L n π τ p - reassessed dep la c hk b e p)) ∂unifiedMeasure :=
  tsub_le_self.trans (shortfall_le dep la c hk b e
    ((difference_memLp dep la c L n π τ).integrable (by norm_num)))

/-- Integrate the repriced regret itself. This credits cases where the
forecast understated the strength of the selected action. -/
def reviewRisk (e : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (reassessed dep la c hk b e p) ∂unifiedMeasure

theorem reviewRisk_eq (e : ℝ≥0) :
    reviewRisk dep la c hk b e =
      ∫⁻ p, ENNReal.ofReal (predictedRisk dep la c hk b e p) ∂unifiedMeasure := by
  have hi : Integrable (predictedRisk dep la c hk b e) unifiedMeasure := integrable_condExp
  unfold reviewRisk
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_reassessed dep la c hk b e)
        (Eventually.of_forall (reassessed_nonneg dep la c hk b e)),
      ← ofReal_integral_eq_lintegral_ofReal hi (predictedRisk_nonneg dep la c hk b e)]
  exact congrArg ENNReal.ofReal (integral_condExp (information_le dep la c hk b)).symm

theorem reviewRisk_le (e : ℝ≥0) :
    reviewRisk dep la c hk b e ≤ risk dep la c hk b e + feedbackRisk dep la c hk b e := by
  unfold reviewRisk risk feedbackRisk
  have hd : Measurable fun p => ENNReal.ofReal (deterioration dep la c hk b e p) :=
    ENNReal.measurable_ofReal.comp (measurable_deterioration dep la c hk b e)
  rw [← lintegral_add_right _ hd]
  refine lintegral_mono fun p => le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
  exact sub_le_iff_le_add'.mp (le_max_right ..)

/-- Half the width for this actual group decision. Repricing preserves it. -/
def ambiguity (e : ℝ≥0) (p : U) : ℝ :=
  let u := (obs) p
  let g := band (cfg) (tp) u
  if eligible (cfg) (tp) u then e * ((g.2-g.1)/2 / (max 1 R : ℕ)) else 0

private theorem measurable_ambiguity (e : ℝ≥0) : Measurable (ambiguity dep la c hk b e) := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  have hm := measurable_snapshot dep la c hk b
  have hs := signals (cfg) (tp)
  have hg := hs.2.comp hm
  exact Measurable.ite (hm hs.1) (measurable_const.mul
    (((hg.snd.sub hg.fst).div_const _).div_const _)) measurable_const

theorem ambiguity_bounds (e : ℝ≥0) (p : U) :
    ambiguity dep la c hk b e p ∈ Set.Icc (allowance dep la c hk b e p)
      (if rolled dep la c hk b p then e * ((M) * reviewFactor R) else 0) := by
  have hm := mul_nonneg c.missed.coe_nonneg dep.rate_pos.le
  by_cases he : eligible (cfg) (tp) ((obs) p)
  · have hh := eligible_here dep la c hk b he
    simp only [ambiguity,allowance,he,↓reduceIte,(selected dep la c hk b hh).1]
    constructor
    · rw [width]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (worst_le_half ..) (Nat.cast_nonneg _)) e.coe_nonneg
    · exact mul_le_mul_of_nonneg_left (width_per_speaker (cfg) (tp) _ he hm
        hk.maxLat_pos c.sync.coe_nonneg (drain_nonneg dep la c hk)) e.coe_nonneg
  · simp only [ambiguity,allowance,he,↓reduceIte]
    refine ⟨le_rfl,?_⟩
    split
    · exact mul_nonneg e.coe_nonneg (mul_nonneg hm reviewFactor_nonneg)
    · exact le_rfl

/-- Cost beyond the unchanged uncertainty in the two deadlines. -/
def reversal (e : ℝ≥0) (p : U) : ℝ :=
  max 0 (reassessed dep la c hk b e p - ambiguity dep la c hk b e p)

theorem reversal_eq (e : ℝ≥0) (p : U) :
    let u := (obs) p
    let g := band (cfg) (tp) u
    reversal dep la c hk b e p = if eligible (cfg) (tp) u then
      e * (deliveryRegret (midpointGain g) ((shift) p).1 / (max 1 R : ℕ)) else 0 := by
  intro u g
  by_cases he : eligible (cfg) (tp) ((obs) p)
  · simp only [reversal,reassessed,ambiguity,u,g,he,↓reduceIte,← mul_sub,← sub_div]
    rw [← crossing_eq _ (ordered ..)]
    generalize worst _ _ - _ = z
    rcases le_total z 0 with hz|hz
    · rw [max_eq_left hz,zero_div,mul_zero,max_eq_left
        (mul_nonpos_of_nonneg_of_nonpos e.coe_nonneg (div_nonpos_of_nonpos_of_nonneg
          hz (Nat.cast_nonneg _)))]
    rw [max_eq_right hz,max_eq_right (mul_nonneg e.coe_nonneg (div_nonneg hz (Nat.cast_nonneg _)))]
  · simp only [reversal,reassessed,ambiguity,u,he,↓reduceIte,sub_zero,max_self]

def reversalRisk (e : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (reversal dep la c hk b e p) ∂unifiedMeasure

theorem reversalRisk_le (e : ℝ≥0) :
    reversalRisk dep la c hk b e ≤ feedbackRisk dep la c hk b e :=
  lintegral_mono fun p => ENNReal.ofReal_le_ofReal
    (max_le_max le_rfl (sub_le_sub le_rfl (ambiguity_bounds dep la c hk b e p).1))

/-- Even over arbitrarily many handovers, keep the report cost only
where repricing crossed the midpoint. All speakers move together. -/
theorem review_reversals (B : ℕ) (α : ℝ≥0) :
    ∑ j ∈ range B, reviewRisk dep la c hk j (exposure dep kn B α) ≤
      α * c.missed * ENNReal.ofReal dep.rate * ENNReal.ofReal (reviewFactor R) +
        ∑ j ∈ range B, reversalRisk dep la c hk j (exposure dep kn B α) := by
  let e := exposure dep kn B α
  have ht := round_bound dep la c hk B α reviewFactor_nonneg
    (fun j => ambiguity dep la c hk j e) (fun j => measurable_ambiguity dep la c hk j e)
    (fun j p => ⟨(allowance_bounds dep la c hk j e p).1.trans
        (ambiguity_bounds dep la c hk j e p).1,(ambiguity_bounds dep la c hk j e p).2⟩)
  refine le_trans ?_ (add_le_add ht le_rfl)
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have hm : Measurable fun p => ENNReal.ofReal (ambiguity dep la c hk j e p) :=
    ENNReal.measurable_ofReal.comp (measurable_ambiguity dep la c hk j e)
  unfold reversalRisk reviewRisk
  rw [← lintegral_add_left hm]
  refine lintegral_mono fun p => le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
  exact sub_le_iff_le_add'.mp (le_max_right ..)

theorem pair_bounds (e : ℝ≥0) (π τ : Policy dep la c kn) :
    price dep la c L n π.val - price dep la c L n τ.val ∈
      Set.Icc (bill dep la c hk b L n e π τ)
        (bill dep la c hk b L n e π τ + reviewRisk dep la c hk b e) := by
  let z := posterior dep la c hk b L n π τ
  let a := predictedRisk dep la c hk b e
  have hi : Integrable z unifiedMeasure := integrable_condExp
  have ha : Measurable a :=
    (stronglyMeasurable_condExp.mono (information_le dep la c hk b)).measurable
  have hn := predictedRisk_nonneg dep la c hk b e
  rw [reviewRisk_eq,price_sub,← integral_condExp (information_le dep la c hk b)]
  change ENNReal.ofReal (∫ p, z p ∂unifiedMeasure) ∈ _
  rw [signed_mean hi]
  unfold bill
  dsimp only
  refine ⟨tsub_le_tsub (lintegral_mono_ae ?_) le_rfl, ?_⟩
  · filter_upwards [hn] with p hp
    exact ENNReal.ofReal_le_ofReal (max_le_max le_rfl (sub_le_self _ hp))
  rw [tsub_le_iff_right,add_right_comm]
  refine le_trans ?_ (add_le_add (tsub_le_iff_right.mp le_rfl) le_rfl)
  have hma : Measurable fun p => ENNReal.ofReal (a p) := ENNReal.measurable_ofReal.comp ha
  rw [← lintegral_add_right _ hma]
  refine lintegral_mono_ae ?_
  filter_upwards [hn] with p hp
  change 0 ≤ a p at hp
  change ENNReal.ofReal (max 0 (z p)) ≤ ENNReal.ofReal (max 0 (z p - a p)) + ENNReal.ofReal (a p)
  rw [← ENNReal.ofReal_add (le_max_left ..) hp]
  exact ENNReal.ofReal_le_ofReal (max_le (add_nonneg (le_max_left ..) hp)
    (sub_le_iff_le_add.mp (le_max_right ..)))

local notation "limit" => combinedFactor R kn.ermRoundDur kn.maxLat (drainStep (tp))

/-- Price ambiguity and movement on the same issued schedule before
averaging over speakers and integrating across the prior. -/
theorem reassessed_limit (e : ℝ≥0) (p : U) :
    reassessed dep la c hk b e p ∈ Set.Icc 0
      (if rolled dep la c hk b p then e * ((M) * limit) else 0) := by
  have hm := mul_nonneg c.missed.coe_nonneg dep.rate_pos.le
  have ht := hk.ermRoundDur_pos
  have hl := hk.maxLat_pos
  refine ⟨reassessed_nonneg dep la c hk b e p,?_⟩
  unfold reassessed
  dsimp only
  split
  · rename_i he
    have hh := eligible_here dep la c hk b he
    rw [ite_eq_left (selected dep la c hk b hh).1]
    have h := repricing_travel dep la c hk b p
    have hw := combined_width (cfg) (tp) ((obs) p) he hm ht hl c.sync.coe_nonneg
      (drain_nonneg dep la c hk) (current_levels dep la c hk b p)
    refine mul_le_mul_of_nonneg_left (le_trans
      (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) hw) e.coe_nonneg
    let g := band (cfg) (tp) ((obs) p)
    have ha := sub_le_iff_le_add'.mp
      ((worst_shift (preferRevision g) g _).trans (h.1.trans h.2))
    exact ha.trans (add_le_add (worst_le_half ..) le_rfl)
  split
  · exact mul_nonneg e.coe_nonneg (mul_nonneg hm (combinedFactor_bounds ht hl.le).1)
  exact le_rfl

theorem review_uniform (B : ℕ) (α : ℝ≥0) :
    ∑ j ∈ range B, reviewRisk dep la c hk j (exposure dep kn B α) ≤
      α * c.missed * ENNReal.ofReal dep.rate * ENNReal.ofReal limit :=
  round_bound dep la c hk B α (combinedFactor_bounds hk.ermRoundDur_pos hk.maxLat_pos.le).1
    (fun j => reassessed dep la c hk j (exposure dep kn B α))
    (fun j => measurable_reassessed dep la c hk j _) (fun j => reassessed_limit dep la c hk j _)

def residual (e : ℝ≥0) : ℝ≥0∞ :=
  ⨆ τ, ⨆ _ : (G) τ, ⨅ π, ⨅ _ : (F) π, bill dep la c hk b L n e π τ

theorem loss_bounds (e : ℝ≥0) :
    loss dep la c hk b L n ∈ Set.Icc (residual dep la c hk b L n e)
      (residual dep la c hk b L n e + reviewRisk dep la c hk b e) :=
  policy_envelope dep la c L n (F) (G) _ _ (pair_bounds dep la c hk b L n e)

theorem between_bounds (e : ℝ≥0) :
    betweenLoss dep la c L n hk b ∈ Set.Icc
      (parts dep la c hk b L n (residual dep la c hk b L n e))
      (parts dep la c hk b L n (residual dep la c hk b L n e) + reviewRisk dep la c hk b e) := by
  rw [← between_eq]
  have h := loss_bounds dep la c hk b L n e
  unfold parts
  refine ⟨add_le_add (add_le_add le_rfl h.1) le_rfl, ?_⟩
  rw [add_right_comm _ _ (reviewRisk dep la c hk b e),add_assoc _ _ (reviewRisk dep la c hk b e)]
  exact add_le_add (add_le_add le_rfl h.2) le_rfl

/-- Every other decision and the positive excess of the posterior
over the forecast remain explicit. No control of that excess is assumed. -/
def remaining (B : ℕ) (α : ℝ≥0) : ℝ≥0∞ :=
  let e := exposure dep kn B α
  initialLoss dep la c L n hk +
    (∑ j ∈ range B, (senderLoss dep la c L n hk j +
      parts dep la c hk j L n (residual dep la c hk j L n e))) +
    remainingLoss dep la c L n hk B + excess dep la c L n (S)

theorem horizon (B : ℕ) (α : ℝ≥0) :
    losses dep la c L n hk B (senderLoss dep la c L n hk) ∈
      Set.Icc (remaining dep la c hk L n B α)
        (remaining dep la c hk L n B α + ∑ j ∈ range B,
          reviewRisk dep la c hk j (exposure dep kn B α)) := by
  let e := exposure dep kn B α
  unfold losses remaining
  dsimp only
  constructor
  · exact add_le_add (add_le_add (add_le_add le_rfl
      (sum_le_sum fun j _ => add_le_add le_rfl (between_bounds dep la c hk j L n e).1))
        le_rfl) le_rfl
  · conv_rhs =>
      rw [add_right_comm _ (excess ..),add_right_comm _ (remainingLoss ..),
        add_assoc (initialLoss ..), ← sum_add_distrib]
    refine add_le_add (add_le_add (add_le_add le_rfl (sum_le_sum fun j _ => ?_)) le_rfl) le_rfl
    rw [add_assoc]
    exact add_le_add le_rfl (between_bounds dep la c hk j L n e).2

/-- Uniform across all horizon cutoffs and all admissible competitors.
The sum of risks can be used directly or bounded by review_uniform.
The remaining term still includes the conditional forecast error. -/
theorem excess_le_revision (B : ℕ → ℕ) (α : ℝ≥0) {Msg : Type} {τ : CodedSolution H R Msg}
    (hτ : UnifiedCompared dep la c kn.speedBound Msg τ) :
    (S).avgExpectedCost unifiedMeasure (W) la c -
      τ.leastExpectedCost unifiedMeasure (W) la c ≤
    limsup (fun k => remaining dep la c hk L k (B k) α +
      ∑ j ∈ range (B k), reviewRisk dep la c hk j (exposure dep kn (B k) α)) atTop :=
  (excess_le_losses dep la c L hk B hτ).trans (limsup_le_limsup
    (Eventually.of_forall fun k => (horizon dep la c hk L k (B k) α).2))

/-- Only actual changes in preference due to receiver staleness can
add to the price beyond the delivery half-width. Keep the reversals
inside the same horizon limit as the conditional shortfall. -/
theorem excess_le_reversals (B : ℕ → ℕ) (α : ℝ≥0) {Msg : Type} {τ : CodedSolution H R Msg}
    (hτ : UnifiedCompared dep la c kn.speedBound Msg τ) :
    (S).avgExpectedCost unifiedMeasure (W) la c -
      τ.leastExpectedCost unifiedMeasure (W) la c ≤
    limsup (fun k => remaining dep la c hk L k (B k) α +
      ∑ j ∈ range (B k), reversalRisk dep la c hk j (exposure dep kn (B k) α)) atTop +
      α * c.missed * ENNReal.ofReal dep.rate * ENNReal.ofReal (reviewFactor R) := by
  refine (excess_le_revision dep la c hk L B α hτ).trans ?_
  let f := fun k => remaining dep la c hk L k (B k) α +
    ∑ j ∈ range (B k), reversalRisk dep la c hk j (exposure dep kn (B k) α)
  let q := α * c.missed * ENNReal.ofReal dep.rate * ENNReal.ofReal (reviewFactor R)
  refine le_trans (b := limsup (fun k => f k + q) atTop) ?_ ?_
  · refine limsup_le_limsup (Eventually.of_forall fun k => ?_)
    dsimp only [f]
    rw [add_assoc,add_comm _ q]
    exact add_le_add le_rfl (review_reversals dep la c hk (B k) α)
  exact (limsup_add_le_of_nat f (fun _ => q)).trans (add_le_add le_rfl
    (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun _ => le_rfl)))

/-- Explicit contribution of bin ambiguity and report staleness to the unconditioned
infinite-horizon comparison. This does not control the posterior
forecast error still present in `remaining`. -/
theorem excess_le_review_limit (B : ℕ → ℕ) (α : ℝ≥0) {Msg : Type} {τ : CodedSolution H R Msg}
    (hτ : UnifiedCompared dep la c kn.speedBound Msg τ) :
    (S).avgExpectedCost unifiedMeasure (W) la c -
      τ.leastExpectedCost unifiedMeasure (W) la c ≤
    limsup (fun k => remaining dep la c hk L k (B k) α) atTop +
      α * c.missed * ENNReal.ofReal dep.rate * ENNReal.ofReal limit := by
  refine (excess_le_revision dep la c hk L B α hτ).trans ?_
  exact (limsup_add_le_of_nat _ _).trans (add_le_add le_rfl
    (limsup_le_of_le (by isBoundedDefault)
      (Eventually.of_forall fun k => review_uniform dep la c hk (B k) α)))

end Unisono.Solutions.Tight.Bellman.Timer.Revision
