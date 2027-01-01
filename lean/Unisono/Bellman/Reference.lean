-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.PlaybackKernel
public import Unisono.Spec.Models.UnifiedWorldKernelBridge

/-!
# Movement needed to stay within the playback references

The guard tests use the proposed outer intervals. For the correction
to missed samples we may move any inner pair that keeps every source
and stays within its outer interval. The two endpoint inequalities
share a payment. Keep both as restrictive as that payment permits.
-/

@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.Service.Cone
open Finset Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel OfferCone

variable (u g : ℝ) (offers : ℕ → ServiceOffer ℝ) (step : ℝ)
  (proposal : ℕ → Option (ℝ × ℝ))
local notation "d" => PaceEnvelope.radius u g

/-- Reference intervals in feedback coordinates. With a proposal at
each slot, only that proposal and the current offer determine the next
interval. Neither the previous commands nor their velocities are inputs. -/
def reference : ℕ → Option (ℝ × ℝ)
  | 0 => none
  | k+1 => guideBand d (offers k) (reference k) (proposal k)

local notation "refAt" => reference u g offers proposal

/-- A supplied interval removes the recursive dependence on earlier
references. Consecutive proposals make both the test and the movement
charge functions of just two offers and the two proposals. -/
theorem reference_of_proposal (k : ℕ) (b : ℝ × ℝ) (h : proposal k = some b) :
    refAt (k+1) = PaceEnvelope.merge (some b) (source d (offers k)) := by
  rw [reference,guideBand,h]
  rfl

def movement (k : ℕ) := motionFee u step (offers k) (refAt k) (refAt (k+1))

/-- The outer pair covers both inner constraints up to `v` frames.
An absent pair imposes no constraints. The endpoints may cross. -/
def Enclosed (v : ℝ) (inner outer : Option (ℝ × ℝ)) : Prop :=
  ∀ x, inner = some x → ∃ y, outer = some y ∧ y.1 ≤ x.1 + v ∧ x.2 ≤ y.2 + v

private theorem same (b : Option (ℝ × ℝ)) : Enclosed 0 b b :=
  fun x hx => ⟨x,hx,(add_zero _).symm.le,(add_zero _).symm.le⟩

private theorem merged {v : ℝ} {x y z : Option (ℝ × ℝ)}
    (hx : Enclosed v x z) (hy : Enclosed v y z) :
    Enclosed v (PaceEnvelope.merge x y) z := by
  rcases x with _ | ⟨l,h⟩
  · exact hy
  rcases y with _ | ⟨a,b⟩
  · exact hx
  obtain ⟨w,hw,hl,hh⟩ := hx _ rfl
  obtain ⟨t,ht,ha,hb⟩ := hy _ rfl
  have eq := Option.some.inj (ht.symm.trans hw)
  subst t
  rintro p ep
  change some (min l a,max h b) = some p at ep
  cases ep
  refine ⟨w,hw,?_,?_⟩
  · change w.1 ≤ min l a + v
    rw [← sub_le_iff_le_add]
    exact le_min (sub_le_iff_le_add.mpr hl) (sub_le_iff_le_add.mpr ha)
  exact max_le hh hb

private theorem source_inside (k : ℕ) :
    Enclosed 0 (source d (offers k)) (refAt (k+1)) := by
  rintro ⟨a,b⟩ he
  rw [reference,guideBand,he]
  rcases (proposal k).or (refAt k) with _ | ⟨l,h⟩
  · exact same (some (a,b)) _ rfl
  exact ⟨(min l a,max h b),rfl,by simp,by simp⟩

/-- A payment must carry both old constraints forward, even on a
request for which no source is available. -/
private def Carries (o : ServiceOffer ℝ) (x y : Option (ℝ × ℝ)) (p : ℝ) : Prop :=
  ∀ a, x = some a → ∃ b, y = some b ∧ b.1 ≤ a.1 + (1+u-step) + p ∧
    a.2 + (rise u o + step) ≤ b.2 + p

private theorem fee_carries {o : ServiceOffer ℝ} {x y : Option (ℝ × ℝ)}
    (hn : ∀ a, x = some a → y ≠ none) :
    Carries u step o x y (motionFee u step o x y) := by
  intro a he
  obtain ⟨b,ht⟩ := Option.ne_none_iff_exists'.mp (hn a he)
  refine ⟨b,ht,?_⟩
  rw [he,ht]
  exact ⟨sub_le_iff_le_add'.mp (le_max_of_le_right (le_max_left ..)),
    sub_le_iff_le_add'.mp (le_max_of_le_right (le_max_right ..))⟩

private theorem paid (k : ℕ) :
    Carries u step (offers k) (refAt k) (refAt (k+1))
      (movement u g offers step proposal k) := by
  apply fee_carries
  intro a he
  rw [reference,guideBand,he]
  cases proposal k <;> cases source d (offers k) <;> simp [Option.or,PaceEnvelope.merge]

private theorem fee_nonneg (o : ServiceOffer ℝ) (x y : Option (ℝ × ℝ)) :
    0 ≤ motionFee u step o x y := by
  unfold motionFee
  split
  · exact le_max_left ..
  exact le_rfl

private theorem least_fee {o : ServiceOffer ℝ} {x y : Option (ℝ × ℝ)} {p : ℝ}
    (hp : 0 ≤ p) (h : Carries u step o x y p) : motionFee u step o x y ≤ p := by
  rcases x with _ | ⟨l,r⟩
  · exact hp
  obtain ⟨⟨a,b⟩,he,hl,hr⟩ := h _ rfl
  rw [he]
  exact max_le hp (max_le (sub_le_iff_le_add'.mpr hl) (sub_le_iff_le_add'.mpr hr))

/-- A competitor's accumulated extra payment covers any difference
between the two pairs. It can therefore pay the next displacement. -/
private theorem transfer {o : ServiceOffer ℝ} {x y z t : Option (ℝ × ℝ)} {v p : ℝ}
    (hx : Enclosed v x y) (hy : Carries u step o y z p) (hz : Enclosed 0 z t) :
    Carries u step o x t (v+p) := by
  intro a ha
  obtain ⟨b,hb,hl,hh⟩ := hx a ha
  obtain ⟨c,hc,h₁,h₂⟩ := hy b hb
  obtain ⟨e,he,h₃,h₄⟩ := hz c hc
  exact ⟨e,he,by linarith only [hl,h₁,h₃],by linarith only [hh,h₂,h₄]⟩

/-- What remains after spending the actual charge on both endpoints
still suffices for the next comparison. -/
private theorem after_fit {o : ServiceOffer ℝ} {x y t : Option (ℝ × ℝ)} {p : ℝ}
    (hp : motionFee u step o x t ≤ p) (hc : Carries u step o x y p)
    (hs : Enclosed 0 (source d o) y) :
    Enclosed (p - motionFee u step o x t) (fit u step d o x t).1 y := by
  apply merged
  · intro a ha
    obtain ⟨⟨l,h⟩,hx,eq⟩ := Option.map_eq_some_iff.mp ha
    subst a
    obtain ⟨b,hb,hl,hh⟩ := hc _ hx
    refine ⟨b,hb,?_,?_⟩
    · change b.1 ≤ l + (1+u-step) + motionFee u step o x t + (p - motionFee u step o x t)
      simpa only [add_assoc,add_sub_cancel] using hl
    change h + (rise u o + step) - motionFee u step o x t ≤ b.2 + (p - motionFee u step o x t)
    rw [← add_sub_assoc]
    exact sub_le_sub_right hh _
  intro a ha
  obtain ⟨b,hb,hl,hh⟩ := hs a ha
  exact ⟨b,hb,hl.trans (add_le_add_right (sub_nonneg.mpr hp) _),
    hh.trans (add_le_add_right (sub_nonneg.mpr hp) _)⟩

/-- Copy the old reference through the start of the scoring interval.
Then retain only what the transported constraints and new source require. -/
def fitted (start : ℕ) : ℕ → Option (ℝ × ℝ)
  | 0 => none
  | k+1 => if k < start then refAt (k+1)
      else (fit u step d (offers k) (fitted start k) (refAt (k+1))).1

variable (start : ℕ)
local notation "innerAt" => fitted u g offers step proposal start

def fitFee (k : ℕ) : ℝ := motionFee u step (offers k) (innerAt k) (refAt (k+1))

local notation "costAt" => fitFee u g offers step proposal start

theorem fitted_start : innerAt start = refAt start := by
  cases start with
  | zero => rfl
  | succ k => rw [fitted,ite_eq_left (Nat.lt_succ_self _)]

theorem fitted_inside (k : ℕ) : Enclosed 0 (innerAt k) (refAt k) := by
  induction k with
  | zero => exact same none
  | succ k ih =>
    rw [fitted]
    split
    · exact same _
    have h := transfer u step ih (paid u g offers step proposal k) (same _)
    have hc : Carries u step (offers k) (innerAt k) (refAt (k+1)) (costAt k) := by
      apply fee_carries
      intro a ha
      obtain ⟨b,hb,_⟩ := h a ha
      rw [hb]
      exact Option.some_ne_none _
    simpa only [fitFee,sub_self] using after_fit u g step (le_refl _) hc
      (source_inside u g offers proposal k)

/-- On every slot, even after an arbitrary scoring boundary, the fitted
payment is no greater than moving the outer reference directly. -/
theorem fitFee_le (k : ℕ) : costAt k ≤ movement u g offers step proposal k := by
  have h := transfer u step (fitted_inside u g offers step proposal start k)
    (paid u g offers step proposal k) (same _)
  rw [zero_add] at h
  exact least_fee u step (fee_nonneg u step ..) h

/-- A schedule with tighter references could spend extra early to
save later. For every finite interval, the cumulative payment still
cannot improve if the initial pair and outer constraints are fixed. -/
theorem fitFee_sum_le (other : ℕ → Option (ℝ × ℝ)) (n : ℕ)
    (initial : reference u g offers other start = refAt start)
    (inner : ∀ k ∈ Ico start (start+n),
      Enclosed 0 (reference u g offers other (k+1)) (refAt (k+1))) :
    ∑ i ∈ range n, costAt (start+i) ≤
      ∑ i ∈ range n, movement u g offers step other (start+i) := by
  let alt := reference u g offers other
  let diff (j : ℕ) := (∑ i ∈ range j, movement u g offers step other (start+i)) -
    ∑ i ∈ range j, costAt (start+i)
  suffices h : ∀ j ≤ n, 0 ≤ diff j ∧ Enclosed (diff j) (innerAt (start+j)) (alt (start+j)) from
    sub_nonneg.mp (h n le_rfl).1
  intro j
  induction j with
  | zero =>
    intro _
    simp only [diff,range_zero,sum_empty,sub_zero,add_zero,alt,initial,fitted_start]
    exact ⟨le_rfl,same _⟩
  | succ j ih =>
    intro hj
    obtain ⟨hv,he⟩ := ih (by omega)
    have paidNow := paid u g offers step other (start+j)
    have inside := inner (start+j) (mem_Ico.mpr ⟨by omega,by omega⟩)
    have ha : costAt (start+j) ≤ diff j + movement u g offers step other (start+j) :=
      least_fee u step (add_nonneg hv (fee_nonneg u step ..)) (transfer u step he paidNow inside)
    have eq : diff (j+1) = diff j + movement u g offers step other (start+j) - costAt (start+j) := by
      simp only [diff,sum_range_succ]
      ring
    rw [eq,← add_assoc,fitted,ite_eq_right (by omega)]
    exact ⟨sub_nonneg.mpr ha,after_fit u g step ha (transfer u step he paidNow (same _))
      (source_inside u g offers other (start+j))⟩

/-- The minimizing path can itself be used as a reference schedule.
The old proposals before the scoring boundary are unchanged. -/
def fitProposal (k : ℕ) : Option (ℝ × ℝ) :=
  if k < start then proposal k else innerAt (k+1)

private theorem reapply (o : ServiceOffer ℝ) (x y : Option (ℝ × ℝ)) :
    guideBand d o x (fit u step d o x y).1 = (fit u step d o x y).1 := by
  unfold guideBand fit
  cases x <;> cases source d o <;> simp [PaceEnvelope.merge,Option.or]
  · exact Prod.ext (min_self _) (max_self _)
  exact ⟨min_eq_left (min_le_right ..),max_eq_left (le_max_right ..)⟩

theorem reference_fitProposal (k : ℕ) :
    reference u g offers (fitProposal u g offers step proposal start) k = innerAt k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [reference,ih,fitProposal]
    by_cases h : k < start
    · have he : innerAt k = refAt k := by
        cases k with
        | zero => rfl
        | succ k => rw [fitted,ite_eq_left (by omega)]
      rw [ite_eq_left h,he,fitted,ite_eq_left h,reference]
    rw [ite_eq_right h,fitted,ite_eq_right h]
    exact reapply u g step ..

private theorem carries_fit (o : ServiceOffer ℝ) (x y : Option (ℝ × ℝ)) :
    Carries u step o x (fit u step d o x y).1 (motionFee u step o x y) := by
  rintro ⟨l,h⟩ he
  subst x
  let p := motionFee u step o (some (l,h)) y
  let a := l + (1+u-step) + p
  let b := h + (rise u o + step) - p
  change ∃ w, PaceEnvelope.merge (some (a,b)) (source d o) = some w ∧
    w.1 ≤ a ∧ h + (rise u o + step) ≤ w.2 + p
  rcases source d o with _ | ⟨i,j⟩
  · exact ⟨(a,b),rfl,le_rfl,sub_le_iff_le_add.mp (le_refl b)⟩
  exact ⟨(min a i,max b j),rfl,min_le_left ..,sub_le_iff_le_add.mp (le_max_left b j)⟩

/-- The charge is attained by the fitted schedule, so the cumulative
comparison is a minimum over the allowed schedules. -/
theorem fitFee_eq (k : ℕ) (hk : start ≤ k) :
    costAt k = movement u g offers step (fitProposal u g offers step proposal start) k := by
  apply le_antisymm
  · have hp := paid u g offers step (fitProposal u g offers step proposal start) k
    rw [reference_fitProposal,reference_fitProposal] at hp
    have h := transfer u step (same _) hp (fitted_inside u g offers step proposal start (k+1))
    rw [zero_add] at h
    exact least_fee u step (fee_nonneg u step ..) h
  rw [movement,reference_fitProposal,reference_fitProposal,fitted,
    ite_eq_right (not_lt.mpr hk)]
  exact least_fee u step (fee_nonneg u step ..) (carries_fit u g step _ _ _)

end Unisono.Solutions.Tight.Bellman.Service.Cone
