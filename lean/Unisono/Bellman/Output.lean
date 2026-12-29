-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Kernel
public import Unisono.Bellman.Refresh
public import Unisono.Bellman.Settlement
public import Unisono.Spec.ShiftedPlayback
import Unisono.Solutions.Adaptive.UnifiedTightCausal
public import Unisono.Solutions.Adaptive.UnifiedRoughnessBound
import Unisono.Solutions.Adaptive.UnifiedPlayoutBound

@[expose] public noncomputable section

namespace Unisono.Solutions.Tight.Bellman
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Classical Topology
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.Unified

/-!
The current controller never jumps between adjacent played samples. Thus
a continuous step, a stop and a mute are mutually exclusive. Find the
least uniform per-slot price for these three charges with a two-state
potential. The other two comparisons price interrupted runs, either by
counting two crossings per pair or by using the speed bound over each
run. All three pay separately for source frames skipped on resumption.
-/

/-- Reward in the upper envelope. A muted slot is charged whether the
following slot plays or stays muted. -/
def slotCost (m d j : ℝ) (x y : Bool) : ℝ :=
  if x then (if y then j else d) else m

def potential (m d j : ℝ) (x : Bool) : ℝ :=
  if x then playBias m d j else 0

theorem slotPrice_bounds (m d j : ℝ) :
    m ≤ slotPrice m d j ∧ j ≤ slotPrice m d j ∧
    d ≤ slotPrice m d j + playBias m d j ∧ m + playBias m d j ≤ slotPrice m d j := by
  let a := slotPrice m d j
  have hm : m ≤ a := (le_max_left m j).trans (le_max_left _ _)
  have hj : j ≤ a := (le_max_right m j).trans (le_max_left _ _)
  have hp : (m+d) / (1+1) ≤ a := le_max_right _ _
  refine ⟨hm,hj,?_,?_⟩
  · change d ≤ a + max 0 (d-a)
    linarith only [le_max_right (0 : ℝ) (d-a)]
  · change m + max 0 (d-a) ≤ a
    rw [← le_sub_iff_add_le',max_le_iff]
    constructor <;> linarith only [hm,hp]

theorem slotPrice_feasible (m d j : ℝ) (x y : Bool) :
    slotCost m d j x y + potential m d j y ≤ slotPrice m d j + potential m d j x := by
  obtain ⟨hm,hj,hd,hr⟩ := slotPrice_bounds m d j
  cases x <;> cases y <;> simp only [slotCost,potential,Bool.false_eq_true,ite_false,
    ite_true,add_zero] <;> first | assumption | exact add_le_add hj le_rfl

/-- The two loops force prices at least m and j. Summing the two
transitions between states removes the potential and forces (m+d)/2.
This minimality concerns the envelope, without any reachability claim. -/
theorem slotPrice_le_of_feasible (m d j a : ℝ) (h : Bool → ℝ)
    (feasible : ∀ x y, slotCost m d j x y + h y ≤ a + h x) :
    slotPrice m d j ≤ a := by
  have hm := feasible false false
  have hj := feasible true true
  have hd := feasible true false
  have hr := feasible false true
  simp only [slotCost,Bool.false_eq_true,ite_false,ite_true] at hm hj hd hr
  change max (max m j) ((m+d)/(1+1)) ≤ a
  rw [max_le_iff,max_le_iff]
  exact ⟨⟨by linarith only [hm], by linarith only [hj]⟩,by linarith only [hd,hr]⟩

/-- The two accounting choices apply to the very same sequence of
plays. In the second, the complete continuous triples are deferred to
the regulator and wander estimate. -/
def billedStep (byRuns : Bool) (j : ℝ) (z : Bool) : ℝ :=
  if byRuns then (if z then 0 else j / 3) else j

def billedPrice (byRuns : Bool) (m d j : ℝ) : ℝ :=
  if byRuns then runPrice m d j else slotPrice m d j

def billedBias (byRuns : Bool) (m d j : ℝ) : ℝ :=
  if byRuns then 3 * runPrice m d j else playBias m d j

def creditPotential (byRuns : Bool) (m d j q : ℝ) (x y : Bool) : ℝ :=
  if byRuns then
    let a := runPrice m d j
    if x then (if y then j/3 + d + 2*q else d + a) else 2*a
  else potential m d j x

private theorem runPrice_bounds (m d j : ℝ) :
    m ≤ runPrice m d j ∧ m+d ≤ 2 * runPrice m d j ∧ m+d+j/3 ≤ 3 * runPrice m d j := by
  let a := runPrice m d j
  have hm : m ≤ a := (le_max_left m ((m+d)/(1+1))).trans (le_max_left _ _)
  have hd : (m+d)/(1+1) ≤ a := (le_max_right _ _).trans (le_max_left _ _)
  have hj : (m+d+j/(1+1+1))/(1+1+1) ≤ a := le_max_right _ _
  exact ⟨hm, by linarith only [hd], by linarith only [hj]⟩

theorem missed_le_billedPrice (byRuns : Bool) (m d j : ℝ) :
    m ≤ billedPrice byRuns m d j := by
  cases byRuns
  · exact (slotPrice_bounds _ _ _).1
  · exact (runPrice_bounds _ _ _).1

private theorem billedPrice_le (byRuns : Bool) (m d j : ℝ) (hm : 0 ≤ m) :
    billedPrice byRuns m d j ≤ slotPrice m d j := by
  cases byRuns
  · exact le_rfl
  have h := slotPrice_bounds m d j
  have hd : (m+d)/(1+1) ≤ slotPrice m d j := le_max_right _ _
  change max (max m ((m+d)/(1+1))) ((m+d+j/(1+1+1))/(1+1+1)) ≤ _
  exact max_le (max_le h.1 hd) (by linarith only [hm,h.1,h.2.1,hd])

/-- Both repeatable cycles constrain how much of the output charge
can be transferred to a pair of crossings. -/
theorem le_crossingCredit_iff (byRuns : Bool) {m d j q : ℝ} (hm : 0 ≤ m) :
    q ≤ crossingCredit byRuns m d j ↔
      if byRuns then 2*q ≤ runPrice m d j ∧ m+d+j/3+2*q ≤ 3*runPrice m d j
      else j+2*q ≤ slotPrice m d j := by
  cases byRuns
  · change q ≤ max 0 (slotPrice m d j - j) / (1+1) ↔ j+2*q ≤ slotPrice m d j
    rw [max_eq_right (sub_nonneg.mpr (slotPrice_bounds m d j).2.1)]
    constructor <;> intro h <;> linarith only [h]
  obtain ⟨ha,_,hc⟩ := runPrice_bounds m d j
  let a := runPrice m d j
  change q ≤ max 0 (min a ((1+1+1)*a - (m+d+j/(1+1+1)))) / (1+1) ↔
    2*q ≤ a ∧ m+d+j/3+2*q ≤ 3*a
  norm_num
  rw [max_eq_right (le_min (hm.trans ha) (sub_nonneg.mpr hc)),
    le_div_iff₀ (by norm_num : (0 : ℝ) < 2), le_min_iff]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith only [h₁,h₂]

theorem crossingCredit_nonneg (byRuns : Bool) (m d j : ℝ) :
    0 ≤ crossingCredit byRuns m d j :=
  div_nonneg (le_max_left ..) (add_nonneg zero_le_one zero_le_one)

private theorem creditPotential_bounds (byRuns : Bool) (m d j q : ℝ)
    (hm : 0 ≤ m) (hd : 0 ≤ d) (hj : 0 ≤ j)
    (hq : q ∈ Set.Icc 0 (crossingCredit byRuns m d j)) (x y : Bool) :
    0 ≤ creditPotential byRuns m d j q x y ∧
      creditPotential byRuns m d j q x y ≤ billedBias byRuns m d j := by
  cases byRuns
  · have hb : 0 ≤ playBias m d j := le_max_left _ _
    cases x <;> simp [creditPotential,billedBias,potential,hb]
  · obtain ⟨ha,hb,_⟩ := runPrice_bounds m d j
    have hc := ((le_crossingCredit_iff true hm).mp hq.2).2
    cases x <;> cases y <;> simp only [creditPotential,billedBias,Bool.false_eq_true,
      ite_false,ite_true] <;> constructor <;> linarith only [hm,hd,hj,ha,hb,hc,hq.1]

theorem creditPotential_feasible (byRuns : Bool) {m d j q : ℝ} (hm : 0 ≤ m)
    (hq : q ≤ crossingCredit byRuns m d j) (x y z : Bool) :
    slotCost m d (billedStep byRuns j z + 2*q) x y + creditPotential byRuns m d j q y z ≤
      billedPrice byRuns m d j + creditPotential byRuns m d j q x y := by
  cases byRuns
  · have h : j+2*q ≤ slotPrice m d j := (le_crossingCredit_iff false hm).mp hq
    cases x <;> cases y
    · exact slotPrice_feasible m d j false false
    · exact slotPrice_feasible m d j false true
    · exact slotPrice_feasible m d j true false
    exact add_le_add h le_rfl
  obtain ⟨ha,hb,_⟩ := runPrice_bounds m d j
  have h : 2*q ≤ runPrice m d j ∧ m+d+j/3+2*q ≤ 3*runPrice m d j :=
    (le_crossingCredit_iff true hm).mp hq
  cases x <;> cases y <;> cases z <;>
    simp only [slotCost, billedStep, creditPotential, billedPrice, Bool.false_eq_true,
      ite_false, ite_true] <;> linarith only [hm,ha,hb,h.1,h.2]

/-- No potential on adjacent output states can pay a larger credit
at this slot price when each continuous pair must cover two frames. -/
theorem le_crossingCredit_of_feasible (byRuns : Bool) {m d j q : ℝ} (hm : 0 ≤ m)
    (h : Bool → Bool → ℝ) (hf : ∀ x y z,
      slotCost m d (billedStep byRuns j z + 2*q) x y + h y z ≤
        billedPrice byRuns m d j + h x y) :
    q ≤ crossingCredit byRuns m d j := by
  rw [le_crossingCredit_iff byRuns hm]
  have h₀ := hf true true true
  cases byRuns
  · exact le_of_add_le_add_right h₀
  have h₁ := hf false true true
  have h₂ := hf true true false
  have h₃ := hf true false true
  simp only [slotCost, billedStep, billedPrice, Bool.false_eq_true, ite_false, ite_true] at *
  exact ⟨by linarith only [h₀], by linarith only [h₁,h₂,h₃]⟩

/-- The mute loop, play/mute and play/play/mute cycles force this
price for every feasible potential on adjacent pairs. This is a
statement about the slot envelope, with no reachability assumption. -/
theorem runPrice_le_of_feasible (m d j a : ℝ) (h : Bool → Bool → ℝ)
    (feasible : ∀ x y z, slotCost m d (billedStep true j z) x y + h y z ≤ a + h x y) :
    runPrice m d j ≤ a := by
  have h₀ := feasible false false false
  have h₁ := feasible false true false
  have h₂ := feasible true false true
  have h₃ := feasible false true true
  have h₄ := feasible true true false
  simp only [slotCost,billedStep,Bool.false_eq_true,ite_false,ite_true] at h₀ h₁ h₂ h₃ h₄
  change max (max m ((m+d)/(1+1))) ((m+d+j/(1+1+1))/(1+1+1)) ≤ a
  exact max_le (max_le (by linarith only [h₀]) (by linarith only [h₁,h₂]))
    (by linarith only [h₂,h₃,h₄])

private theorem runAdvancePrice_real (m d j u q : ℝ) :
    runAdvancePrice m d j u q =
      max (max m ((m+d)/2)) (max ((m+d+j/3+(2+u)*q)/3) ((1+u)*q)) := by
  change max (max m ((m+d)/(1+1))) (max
    ((m+d+j/(1+1+1)+(1+1+u)*q)/(1+1+1)) ((1+u)*q)) = _
  norm_num

/-- The largest of the four repeatable cycle means bounds, respectively,
a mute loop, isolated play, an interrupted pair, and continuous play. -/
theorem runAdvancePrice_bounds (m d j u q : ℝ) :
    let a := runAdvancePrice m d j u q
    m ≤ a ∧ m+d ≤ 2*a ∧ m+d+j/3+(2+u)*q ≤ 3*a ∧ (1+u)*q ≤ a := by
  rw [runAdvancePrice_real]
  intro a
  have h₁ : max m ((m+d)/2) ≤ a := le_max_left ..
  have h₂ : max ((m+d+j/3+(2+u)*q)/3) ((1+u)*q) ≤ a := le_max_right ..
  obtain ⟨hm,hp⟩ := max_le_iff.mp h₁
  obtain ⟨hr,hc⟩ := max_le_iff.mp h₂
  exact ⟨hm,by linarith only [hp],by linarith only [hr],hc⟩

private def extraStep (mode : OutputCharge) (u q : ℝ) (z : Bool) : ℝ :=
  match mode with
  | .advance => (1+u)*q + if z then 0 else q
  | _ => 2*q

private def cycleValue (mode : OutputCharge) (m d j u q : ℝ) (x y : Bool) : ℝ :=
  match mode with
  | .advance =>
    let a := runAdvancePrice m d j u q
    if x then (if y then d+j/3+(2+u)*q else d+a) else 2*a
  | _ => creditPotential mode.separatesSmooth m d j q x y

def chargeBias (mode : OutputCharge) (m d j u q : ℝ) : ℝ :=
  match mode with
  | .advance => 3 * runAdvancePrice m d j u q
  | _ => billedBias mode.separatesSmooth m d j

theorem missed_le_chargePrice (mode : OutputCharge) (m d j u q : ℝ) :
    m ≤ mode.price m d j u q := by
  cases mode
  · exact missed_le_billedPrice false m d j
  · exact missed_le_billedPrice true m d j
  · exact (runAdvancePrice_bounds m d j u q).1

theorem OutputCharge.limit_nonneg (mode : OutputCharge) {m d j u : ℝ}
    (hm : 0 ≤ m) (hd : 0 ≤ d) (hj : 0 ≤ j) (hu : 0 ≤ u) :
    0 ≤ mode.limit m d j u := by
  cases mode
  · exact crossingCredit_nonneg false m d j
  · exact crossingCredit_nonneg true m d j
  · let b := max m ((m+d)/(1+1))
    let e := m+d+j/(1+1+1)
    have hb : 0 ≤ b := hm.trans (le_max_left ..)
    have he : 0 ≤ e := by unfold e; positivity
    change 0 ≤ if _ then min (b/(1+u)) (max 0 ((1+1+1)*b-e)/(1+1+u))
      else max (b/(1+u)) (e/(1+(1+1)*u))
    split
    · exact le_min (by positivity) (div_nonneg (le_max_left ..) (by positivity))
    · exact le_max_of_le_left (by positivity)

private theorem cycle_feasible (mode : OutputCharge) {m d j u q : ℝ} (hm : 0 ≤ m)
    (hq : q ≤ mode.limit m d j u) (x y z : Bool) :
    slotCost m d (billedStep mode.separatesSmooth j z + extraStep mode u q z) x y +
      cycleValue mode m d j u q y z ≤ mode.price m d j u q + cycleValue mode m d j u q x y := by
  cases mode
  · exact creditPotential_feasible false hm hq x y z
  · exact creditPotential_feasible true hm hq x y z
  obtain ⟨h₀,h₁,h₂,h₃⟩ := runAdvancePrice_bounds m d j u q
  cases x <;> cases y <;> cases z <;>
    simp only [slotCost,billedStep,extraStep,cycleValue,OutputCharge.price,
      OutputCharge.separatesSmooth,Bool.false_eq_true,ite_false,ite_true] <;>
    linarith only [hm,h₀,h₁,h₂,h₃]

/-- The rounded-up position of an interior sample is the same at
both ends of consecutive steps. Carry its rounding error to the next
step. Only a terminal step pays the full extra frame. -/
private def rounding (mode : OutputCharge) (q : ℝ) (x y : Option ℝ) : ℝ :=
  match mode, x, y with
  | .advance, some t, some _ => q * ((⌈t⌉₊ : ℝ) - t)
  | _, _, _ => 0

private def stepValue (mode : OutputCharge) (m d j u q : ℝ) (x y : Option ℝ) : ℝ :=
  cycleValue mode m d j u q x.isSome y.isSome - rounding mode q x y

private theorem stepValue_bounds (mode : OutputCharge) {m d j u q : ℝ}
    (hm : 0 ≤ m) (hd : 0 ≤ d) (hj : 0 ≤ j) (hu : 0 ≤ u)
    (hq : q ∈ Set.Icc 0 (mode.limit m d j u))
    (x y : Option ℝ) (hx : ∀ t, x = some t → 0 ≤ t) :
    stepValue mode m d j u q x y ∈ Set.Icc 0 (chargeBias mode m d j u q) := by
  cases mode
  · simp only [stepValue,rounding,sub_zero]
    exact creditPotential_bounds false m d j q hm hd hj hq _ _
  · simp only [stepValue,rounding,sub_zero]
    exact creditPotential_bounds true m d j q hm hd hj hq _ _
  obtain ⟨ha,hb,hc,_⟩ := runAdvancePrice_bounds m d j u q
  have h := mul_nonneg hu hq.1
  cases x with
  | none =>
    cases y <;> simp only [Set.mem_Icc,stepValue,cycleValue,rounding,chargeBias,Option.isSome_none,
      Bool.false_eq_true,ite_false] <;> constructor <;> linarith only [hm,ha]
  | some t =>
    have hl := mul_nonneg hq.1 (sub_nonneg.mpr (Nat.le_ceil t))
    have hr := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (hx t rfl)).le hq.1
    cases y <;> simp only [Set.mem_Icc,stepValue,cycleValue,rounding,chargeBias,Option.isSome_none,
      Option.isSome_some,Bool.false_eq_true,ite_false,ite_true] <;>
      constructor <;> linarith only [hm,hd,hj,ha,hb,hc,hq.1,h,hl,hr]

/-- Count an integer at the common endpoint of two steps only on
the second one. At the end of a run keep the closed right endpoint
from `Covers`. -/
private def assigned (x y : Option ℝ) (continues : Bool) : Finset ℕ :=
  match x,y with
  | some t, some v => Ico ⌈t⌉₊ (if continues then ⌈v⌉₊ else ⌊v⌋₊ + 1)
  | _,_ => ∅

private def crossings (f : ℕ → Option ℝ) (K : ℕ) : ℕ :=
  ∑ k ∈ range K, (assigned (f k) (f (k+1)) (f (k+2)).isSome).card

private theorem count_step {x y u : ℝ} (hx : 0 ≤ x) (hxy : x < y)
    (hu : y - x - 1 ≤ u) (hu' : u < 1) (z : Bool) :
    let n := (assigned (some x) (some y) z).card
    n ≤ 2 ∧ (n : ℝ) + ((⌈x⌉₊ : ℝ) - x) ≤
      1 + u + if z then ((⌈y⌉₊ : ℝ) - y) else 1 := by
  have hy := hx.trans hxy.le
  let b := if z then ⌈y⌉₊ else ⌊y⌋₊ + 1
  have hb : ⌈x⌉₊ ≤ b := by
    unfold b
    split
    · exact Nat.ceil_mono hxy.le
    · exact Nat.ceil_le.mpr (hxy.trans_le (by
        rw [Nat.cast_add, Nat.cast_one]
        exact (Nat.lt_floor_add_one y).le)).le
  have he : (assigned (some x) (some y) z).card = b - ⌈x⌉₊ := Nat.card_Ico ..
  rw [he]
  have hl : (b : ℝ) < (⌈x⌉₊ : ℝ) + 3 := by
    unfold b
    split
    · linarith only [Nat.ceil_lt_add_one hy,Nat.le_ceil x,hu,hu']
    · push_cast
      linarith only [Nat.floor_le hy,Nat.le_ceil x,hu,hu']
  have ht : b < ⌈x⌉₊ + 3 := by exact_mod_cast hl
  dsimp only
  refine ⟨by omega,?_⟩
  rw [Nat.cast_sub hb]
  unfold b
  split
  · linarith only [hu]
  · push_cast
    linarith only [hu,Nat.floor_le hy]

private theorem crossing_payment (mode : OutputCharge) {m d j u q : ℝ}
    (hu : u < 1) (hq : 0 ≤ q)
    (x y z : Option ℝ) (hs : ∀ t v, x = some t → y = some v →
      0 ≤ t ∧ t < v ∧ v - t - 1 ≤ u) :
    slotCost m d (billedStep mode.separatesSmooth j z.isSome) x.isSome y.isSome +
      q * (assigned x y z.isSome).card + rounding mode q x y ≤
      slotCost m d (billedStep mode.separatesSmooth j z.isSome + extraStep mode u q z.isSome)
        x.isSome y.isSome + rounding mode q y z := by
  have hr : 0 ≤ rounding mode q y z := by
    cases mode <;> cases y <;> cases z <;> first
    | exact le_rfl
    | exact mul_nonneg hq (sub_nonneg.mpr (Nat.le_ceil _))
  cases x with
  | none =>
    have hz : rounding mode q none y = 0 := by cases mode <;> rfl
    simpa [slotCost,assigned,hz] using hr
  | some t =>
    cases y with
    | none =>
      have hz : rounding mode q (some t) none = 0 := by cases mode <;> rfl
      simpa [slotCost,assigned,hz] using hr
    | some v =>
      obtain ⟨ht,hv,hs'⟩ := hs t v rfl rfl
      obtain ⟨hp,ha⟩ := count_step ht hv hs' hu z.isSome
      have hp' : ((assigned (some t) (some v) z.isSome).card : ℝ) ≤ 2 := by exact_mod_cast hp
      have h₂ := mul_le_mul_of_nonneg_left hp' hq
      have h₃ := mul_le_mul_of_nonneg_left ha hq
      cases mode with
      | uniform | restart =>
        simp only [slotCost,Option.isSome_some,ite_true,extraStep,rounding]
        linarith only [h₂]
      | advance =>
        cases z <;> simp only [slotCost,Option.isSome_some,Option.isSome_none,ite_true,
          Bool.false_eq_true,ite_false,extraStep,rounding] at h₃ ⊢ <;> linarith only [h₃]

private theorem step_payment (mode : OutputCharge) {m d j u q : ℝ}
    (hm : 0 ≤ m) (hu : u < 1) (hq : q ∈ Set.Icc 0 (mode.limit m d j u))
    (x y z : Option ℝ) (hs : ∀ t v, x = some t → y = some v →
      0 ≤ t ∧ t < v ∧ v - t - 1 ≤ u) :
    slotCost m d (billedStep mode.separatesSmooth j z.isSome) x.isSome y.isSome +
      q * (assigned x y z.isSome).card + stepValue mode m d j u q y z ≤
      mode.price m d j u q + stepValue mode m d j u q x y := by
  have hf := cycle_feasible mode hm hq.2 x.isSome y.isSome z.isSome
  unfold stepValue
  have hr := crossing_payment mode (m := m) (d := d) (j := j) hu hq.1 x y z hs
  linarith only [hr,hf]

/-- The receiver can fund all continuing steps even at the speed limit.
The frame comparison covers at least this much for a skipped frame. -/
theorem runCredit_bounds {m d j u room slots stops : ℝ} (hm : 0 ≤ m)
    (hu : 0 ≤ u) (hr : 0 ≤ room) :
    let q := runCredit m d j u room slots stops
    q ∈ Set.Icc 0 room ∧ (1+u)*q ≤ m := by
  intro q
  have hp : 0 < 1+u := by positivity
  have hc : 0 ≤ min room (m/(1+u)) := le_min hr (div_nonneg hm hp.le)
  have hv : q ∈ Set.Icc 0 (min room (m/(1+u))) := by
    unfold q runCredit
    dsimp only
    split
    · exact ⟨le_min hc (div_nonneg (le_max_left ..) (by change 0 ≤ 1+1+u; positivity)),
        min_le_left ..⟩
    · exact ⟨hc,le_rfl⟩
  exact ⟨⟨hv.1,hv.2.trans (min_le_left ..)⟩,
    by rw [mul_comm]; exact (le_div_iff₀ hp).mp (hv.2.trans (min_le_right ..))⟩

/-- The least nonnegative surcharge covering an isolated play and
a terminal pair once every slot has been given the mute allowance. -/
theorem runBreakPrice_le_iff (m d j u q e : ℝ) :
    runBreakPrice m d j u q ≤ e ↔
    0 ≤ e ∧ d ≤ m + e ∧ d + j/3 + (2+u)*q ≤ 2*m + e := by
  change max (max 0 (d-m)) (d+(j/(1+1+1)+(1+1+u)*q)-(m+m)) ≤ e ↔ _
  norm_num [max_le_iff]
  constructor
  · rintro ⟨⟨h,hd⟩,hp⟩
    exact ⟨h,by linarith only [hd],by linarith only [hp]⟩
  · rintro ⟨h,hd,hp⟩
    exact ⟨⟨h,by linarith only [hd]⟩,by linarith only [hp]⟩

theorem slotDiscount_bounds {q : ℝ} (hq : 0 ≤ q) :
    slotDiscount q ∈ Set.Icc 0 q := by
  change q / Real.exp maxClockLogRateK / Real.exp maxClockLogRateK ∈ Set.Icc 0 q
  rw [maxClockLogRateK_eq]
  have he := Real.one_le_exp (show 0 ≤ maxClockLogRate by unfold maxClockLogRate; norm_num)
  exact ⟨by positivity, (div_le_self (by positivity) he).trans (div_le_self hq he)⟩

private theorem hinge_price {a b s v z cap x : ℝ} (hs : 0 < s)
    (hv : 0 ≤ v) (hz : 0 ≤ z) (hx : x ∈ Set.Icc 0 cap) :
    let q := if v < s*z then min cap (max 0 (a-b)/s) else cap
    z * max a (b + s*q) - v*q ≤ z * max a (b + s*x) - v*x := by
  intro q
  have ha := le_max_left a (b+s*x)
  have hb := le_max_right a (b+s*x)
  by_cases h : v < s*z
  · have eq : q = min cap (max 0 (a-b)/s) := ite_eq_left h
    rcases lt_or_ge q x with hq | hq
    · have he : q = max 0 (a-b)/s := eq.trans (min_eq_right
        (le_of_not_gt fun hlt => hq.not_ge ((eq.trans (min_eq_left hlt.le)).symm ▸ hx.2)))
      have hl : a ≤ b+s*q := by
        have ht := (le_max_right 0 (a-b)).trans ((div_le_iff₀ hs).mp he.ge)
        linarith only [ht]
      rw [max_eq_right hl]
      linarith only [mul_le_mul_of_nonneg_left hb hz,
        mul_le_mul_of_nonneg_right h.le (sub_nonneg.mpr hq.le)]
    have ht : q ≤ max 0 (a-b)/s := eq.le.trans (min_le_right ..)
    have hl : max a (b+s*q) ≤ max a (b+s*x) := by
      refine max_le ha ?_
      have hd := (le_div_iff₀ hs).mp ht
      rcases max_choice 0 (a-b) with he | he <;> rw [he] at hd
      · linarith only [hd,hb,mul_nonneg hs.le hx.1]
      · linarith only [hd,ha]
    exact sub_le_sub (mul_le_mul_of_nonneg_left hl hz) (mul_le_mul_of_nonneg_left hq hv)
  have he : x ≤ q := by simpa only [q,ite_eq_right h] using hx.2
  have ht : max a (b+s*q) ≤ max a (b+s*x) + s*(q-x) :=
    max_le (le_add_of_le_of_nonneg ha (mul_nonneg hs.le (sub_nonneg.mpr he)))
      (by linarith only [hb])
  linarith only [mul_le_mul_of_nonneg_left ht hz,
    mul_le_mul_of_nonneg_right (not_lt.mp h) (sub_nonneg.mpr he)]

/-- Lowest joint slot and break charge among credits backed by both
the frame budget and the speed limit, with the same break-rate bound.
This only minimizes the allowance in deliveredOutputRate. -/
theorem runCredit_minimizes {m d j u room slots stops x : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ slots) (hz : 0 ≤ stops)
    (hx : x ∈ Set.Icc 0 room) (hs : (1+u)*x ≤ m) :
    let q := runCredit m d j u room slots stops
    slots * (m - slotDiscount q) + stops * runBreakPrice m d j u q ≤
    slots * (m - slotDiscount x) + stops * runBreakPrice m d j u x := by
  let a := max 0 (d-m)
  let b := d+j/3-2*m
  let v := slots * slotDiscount (1:ℝ)
  have eq (t : ℝ) : runBreakPrice m d j u t = max a (b + (2+u)*t) := by
    change max a (d+(j/(1+1+1)+(1+1+u)*t)-(m+m)) = _
    unfold b
    congr 1
    ring
  have hs' : x ≤ m/(1+u) :=
    (le_div_iff₀ (by positivity : 0 < 1+u)).mpr ((mul_comm _ _).le.trans hs)
  have h := hinge_price (a := a) (b := b) (s := 2+u) (by positivity)
    (mul_nonneg hv (slotDiscount_bounds zero_le_one).1) hz
    (show x ∈ Set.Icc 0 (min room (m/(1+u))) from ⟨hx.1,le_min hx.2 hs'⟩)
  have hk : a-b = max m (m+m-d) - j/3 := by
    unfold a b
    rw [← max_sub_sub_right,← max_sub_sub_right]
    rw [max_comm]
    congr 1 <;> ring
  have ht : AlgScalar.lt (sMul slots (slotDiscount s1))
      (sMul (sAdd (sAdd s1 s1) u) stops) = true ↔ v < (2+u)*stops := by
    change decide (v < (1+1+u)*stops) = true ↔ _
    rw [decide_eq_true_iff]
    norm_num
  have he : runCredit m d j u room slots stops = if v < (2+u)*stops then
      min (min room (m/(1+u))) (max 0 (a-b)/(2+u)) else min room (m/(1+u)) := by
    unfold runCredit
    dsimp only
    simp only [ht,hk]
    change (if v < (2+u)*stops then min (min room (m/(1+u)))
      (max 0 (max m (m+m-d)-j/(1+1+1))/(1+1+u)) else min room (m/(1+u))) = _
    norm_num
  have disc (t : ℝ) : slots * (m - slotDiscount t) = slots*m - v*t := by
    change slots * (m - t / Real.exp maxClockLogRateK / Real.exp maxClockLogRateK) =
      slots*m - slots * (1 / Real.exp maxClockLogRateK / Real.exp maxClockLogRateK)*t
    ring
  dsimp only at h ⊢
  rw [disc,disc,eq,eq,he]
  linarith only [h]

/-- Charge a terminal step at the following break. An unfinished
prefix can leave at most one such fee and one rounding credit. -/
private def terminalFee (m j u q : ℝ) : ℝ := max 0 (j/3 + (2+u)*q - m)

private def runDebt (m j u q : ℝ) (x y : Option ℝ) : ℝ :=
  rounding .advance q x y + if x.isSome ∧ y = none then terminalFee m j u q else 0

private theorem runDebt_bounds {m j u q : ℝ} (hq : 0 ≤ q)
    (x y : Option ℝ) (hx : ∀ t, x = some t → 0 ≤ t) :
    runDebt m j u q x y ∈ Set.Icc 0 (q + terminalFee m j u q) := by
  have hf : 0 ≤ terminalFee m j u q := le_max_left ..
  refine ⟨add_nonneg ?_ (by split <;> first | exact hf | exact le_rfl),
    add_le_add ?_ (by split <;> first | exact le_rfl | exact hf)⟩
  · cases x <;> cases y <;> first
    | exact le_rfl
    | exact mul_nonneg hq (sub_nonneg.mpr (Nat.le_ceil _))
  cases x with
  | none => exact hq
  | some t =>
    cases y with
    | none => exact hq
    | some _ =>
      exact mul_le_of_le_one_right hq (sub_le_iff_le_add'.mpr (Nat.ceil_lt_add_one (hx t rfl)).le)

private theorem delivered_payment {m d j u q : ℝ} (hu : u < 1)
    (hq : 0 ≤ q) (hc : (1+u)*q ≤ m) (x y z : Option ℝ)
    (hs : ∀ t v, x = some t → y = some v → 0 ≤ t ∧ t < v ∧ v - t - 1 ≤ u) :
    slotCost m d (billedStep true j z.isSome) x.isSome y.isSome +
      q * (assigned x y z.isSome).card + runDebt m j u q x y ≤
    m + runBreakPrice m d j u q * (if x.isSome ∧ y = none then 1 else 0) +
      runDebt m j u q y z := by
  have hv := crossing_payment .advance (m := m) (d := d) (j := j) hu hq x y z hs
  let e := runBreakPrice m d j u q
  obtain ⟨_,hd,hp⟩ := (runBreakPrice_le_iff m d j u q e).mp le_rfl
  have hf : 0 ≤ terminalFee m j u q := le_max_left ..
  have hl : j/3 + (2+u)*q - m ≤ terminalFee m j u q := le_max_right ..
  have he : terminalFee m j u q ≤ m + e - d :=
    max_le (by linarith only [hd]) (by linarith only [hp])
  unfold runDebt
  rw [← add_assoc]
  refine (add_le_add hv le_rfl).trans ?_
  cases x <;> cases y <;> cases z <;>
    simp only [OutputCharge.separatesSmooth,slotCost,billedStep,extraStep,
      Option.isSome_some,Option.isSome_none,reduceCtorEq,
      Bool.false_eq_true,ite_true,ite_false,true_and,false_and,mul_one,mul_zero] <;>
    linarith only [hf,hl,he,hc]

private theorem unplayed_mono (f : ℕ → Option ℝ) {i j : ℕ} (h : i ≤ j) :
    neverPlayed f i ≤ neverPlayed f j :=
  card_le_card (filter_subset_filter _ (range_mono h))

/-- Between successive played positions separated by at least two samples,
no adjacent continuous pair can cross an interior source frame. -/
private theorem interior_unplayed {f : ℕ → Option ℝ}
    (hm : ∀ ⦃i k x y⦄, i < k → f i = some x → f k = some y → x < y)
    {k n : ℕ} {x y : ℝ} (hx : lastPlayed f k = some x) (hy : f k = some y)
    (hgap : x + 2 ≤ y) (hn : x < n) (hn' : (n : ℝ) < y) : ¬PlaysFrame f n := by
  obtain ⟨ht,hl⟩ := lastPlayed_some hx
  rintro ⟨i,a,b,ha,hb,_,hab,han,hnb⟩
  have order {i j : ℕ} {a b : ℝ} (hi : f i = some a) (hj : f j = some b) (h : a < b) :
      i < j := by
    rcases lt_trichotomy i j with hlt|rfl|hgt
    · exact hlt
    · exact (h.ne (Option.some.inj (hi.symm.trans hj))).elim
    · exact (h.not_ge (hm hgt hj hi).le).elim
  have hi := order ha hy (han.trans_lt hn')
  have hj := order hl hb (hn.trans_le hnb)
  have h₁ : i = k - 1 - trailing f k := by
    by_contra h
    exact (Option.some_ne_none a) (ha.symm.trans (eq_none_of_trailing (K := k) (by omega) hi))
  have h₂ : i+1 = k := by
    by_contra h
    exact (Option.some_ne_none b) (hb.symm.trans (eq_none_of_trailing (K := k) (by omega) (by omega)))
  rw [← h₁] at hl
  rw [h₂] at hb
  rw [Option.some.inj (ha.symm.trans hl), Option.some.inj (hb.symm.trans hy)] at hab
  exact hab.not_ge hgap

/-- Extra source-frame misses on slots that actually play. -/
def Gap.skips (N : ℕ) (f : ℕ → Option ℝ) : ℝ :=
  ∑ k ∈ range N, if (f k).isSome then (missedAt f k : ℝ) else 0

def Gap.mute (f : ℕ → Option ℝ) (k : ℕ) : ℝ := if (f k).isSome then 0 else 1

def Gap.mutes (N : ℕ) (f : ℕ → Option ℝ) : ℝ := ∑ k ∈ range N, Gap.mute f k

/-- The cursor counts uncovered source frames strictly below the last
played position rounded down. It is only used for analysis. -/
private def cursor (f : ℕ → Option ℝ) (k : ℕ) : ℝ :=
  neverPlayed f ⌊(lastPlayed f k).getD 0⌋₊

/-- Each positive resumption charge can be assigned to distinct integer
frames strictly between the previous and new positions. -/
private theorem skip_le {f : ℕ → Option ℝ}
    (hn : ∀ k x, f k = some x → 0 ≤ x)
    (hm : ∀ ⦃i k x y⦄, i < k → f i = some x → f k = some y → x < y)
    {k : ℕ} {y : ℝ} (hy : f k = some y) :
    (missedAt f k : ℝ) + cursor f k ≤ cursor f (k+1) := by
  unfold cursor
  rw [lastPlayed_succ_some hy]
  cases hx : lastPlayed f k with
  | none =>
    have he : ¬ ∃ i < k, (f i).isSome := by
      rintro ⟨i,hi,hs⟩
      simp [eq_none_of_lastPlayed_none hx i hi] at hs
    simp [missedAt,hy,he,neverPlayed]
  | some x =>
    obtain ⟨ht,h⟩ := lastPlayed_some hx
    have hxy := hm (by omega) h hy
    have hz : ⌊1 - (y-x)⌋.toNat = 0 := by
      apply Int.toNat_eq_zero.mpr
      have hlt : ⌊1 - (y-x)⌋ < 1 := Int.floor_lt.mpr (by norm_num; linarith)
      omega
    rw [missedAt_of_lastPlayed hy hx,hz,add_zero]
    let m := (⌊y-x-1⌋ - (trailing f k : ℤ)).toNat
    change (m : ℝ) + (neverPlayed f ⌊x⌋₊ : ℝ) ≤ (neverPlayed f ⌊y⌋₊ : ℝ)
    rw [← Nat.cast_add, Nat.cast_le]
    by_cases hm0 : m = 0
    · rw [hm0,zero_add]
      exact unplayed_mono f (Nat.floor_mono hxy.le)
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm0
    have hmy : (m : ℝ) ≤ y-x-1 := by
      refine le_trans ?_ (Int.floor_le _)
      have hle : (m : ℤ) ≤ ⌊y-x-1⌋ := by unfold m at *; omega
      exact_mod_cast hle
    have hfx := Nat.floor_le (hn _ _ h)
    have hlim : ⌊x⌋₊ + 1 + m ≤ ⌊y⌋₊ := Nat.le_floor (by
      push_cast
      linarith only [hmy,hfx])
    refine le_trans ?_ (unplayed_mono f hlim)
    have hint : ∑ i ∈ range m, unplayedAt f (⌊x⌋₊ + 1 + i) = m := by
      refine (sum_congr rfl (g := fun _ => 1) fun i hi => unplayedAt_of_not
        (interior_unplayed hm hx hy (by linarith only [hm1,hmy]) ?_ ?_)).trans (by simp)
      · push_cast
        exact (Nat.lt_floor_add_one x).trans_le (le_add_of_nonneg_right (Nat.cast_nonneg _))
      · have hi' : (i : ℝ) < m := Nat.cast_lt.mpr (mem_range.mp hi)
        push_cast
        linarith only [hi',hfx,hmy]
    rw [neverPlayed_eq_sum _ (_ + m), sum_range_add, hint, ← neverPlayed_eq_sum, add_comm m]
    exact Nat.add_le_add_right (unplayed_mono f (Nat.le_succ _)) _

set_option linter.concreteInstances false
variable [pop : WorldPrior ℝ] [TimingSupport pop]
variable {H : Type} {R : ℕ} [DecidableEq H] (dep : Deployment H R)
  (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)
  (p : UnifiedSpace H R) (r : Fin R)

local notation "W" => unifiedWorld dep p
local notation "S" => unifiedTightSolution dep la c kn
local notation "F" => CodedSolution.plays (unifiedTightSolution dep la c kn) (unifiedWorld dep p) la
local notation "J" => stepPrice dep.rate kn.speedBound (EvalWeights.ofWeights c)
local notation "A" => outputPrice dep.rate kn.speedBound (EvalWeights.ofWeights c)
local notation "B" => playBias (c.missed : ℝ) c.discontinuities J

omit [DecidableEq H] pop in
theorem stepPrice_real (u : ℝ) :
    stepPrice dep.rate u (EvalWeights.ofWeights c) =
      c.roughness * unifiedJumpRoughCap dep u := by
  let e : ℝ := (((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ)) * maxClockLogRateK
  let x := (1 + u) * Real.exp e - (1 - u) * Real.exp (-e)
  change (c.roughness : ℝ) * (x * x * dep.rate * Real.exp maxClockLogRateK) = _
  unfold x e unifiedJumpRoughCap
  rw [maxClockLogRateK_eq, ← sq]
  norm_num [neg_mul]

include hk in
private theorem rough_le (k : ℕ) :
    (W).roughnessCost F r k ≤ ENNReal.ofReal (unifiedJumpRoughCap dep kn.speedBound) :=
  unifiedWorld_roughnessCost_le_jumpCap dep p (plays := F) hk.speedBound_nonneg hk.speedBound_lt_one
    (fun i _ _ _ hx hy _ _ => unifiedTightSolution_adj_step dep la c kn
      hk.speedBound_nonneg (W) la i hx hy)
    (fun _ _ _ hx => (S).nonneg_of_plays (W) la hx) r k

/-- Only defer triples of plays, using exactly the objective's speed
and its next continuous step. -/
def billedRoughness (byRuns : Bool) (w : World H R) (f : Fin R → ℕ → Option ℝ)
    (r : Fin R) (k : ℕ) : ℝ≥0∞ :=
  if byRuns && (f r k).isSome && (f r (k+1)).isSome && (f r (k+2)).isSome then 0
  else w.roughnessCost f r k

omit [DecidableEq H] pop in
theorem accrued_roughness_eq (byRuns : Bool) (w : World H R) (f : Fin R → ℕ → Option ℝ)
    (T : Time) :
    w.accruedOutputs (w.roughnessCost f) T =
      w.accruedOutputs (billedRoughness byRuns w f) T +
      (if byRuns then w.accruedOutputs (smoothRoughness w f) T else 0) := by
  cases byRuns
  · exact (add_zero _).symm
  · simp only [ite_true,World.accruedOutputs,← mul_add,← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [← tsum_add]
    refine tsum_congr fun k => ?_
    split_ifs
    · unfold smoothRoughness billedRoughness
      cases f i k <;> cases f i (k+1) <;> cases f i (k+2) <;> simp
    · simp

omit [DecidableEq H] pop in
private theorem billed_le (byRuns : Bool) (w : World H R) (f : Fin R → ℕ → Option ℝ) (k : ℕ) :
    billedRoughness byRuns w f r k ≤ w.roughnessCost f r k := by
  unfold billedRoughness
  split
  · exact zero_le
  · exact le_rfl

omit [DecidableEq H] pop in
theorem step_nonneg (u : ℝ) : 0 ≤ stepPrice dep.rate u (EvalWeights.ofWeights c) := by
  rw [stepPrice_real]
  exact mul_nonneg c.roughness.coe_nonneg (unifiedJumpRoughCap_nonneg _ _)

include hk in
private theorem billed_step_le (byRuns : Bool) (k : ℕ) {x y : ℝ}
    (hx : F r k = some x) (hy : F r (k+1) = some y) :
    c.roughness * (billedRoughness byRuns (W) F r k).toReal ≤
      billedStep byRuns J (F r (k+2)).isSome := by
  rw [stepPrice_real]
  cases byRuns
  · have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top (rough_le dep la c hk p r k)
    rw [ENNReal.toReal_ofReal (unifiedJumpRoughCap_nonneg dep _)] at hr
    exact mul_le_mul_of_nonneg_left hr c.roughness.coe_nonneg
  · cases hz : F r (k+2) with
    | some z => simp [billedRoughness,billedStep,hx,hy,hz]
    | none =>
      have hu := unifiedWorld_roughnessCost_le_restartCap dep p (plays := F)
        hk.speedBound_nonneg hk.speedBound_lt_one
        (fun i _ _ _ h₁ h₂ _ _ => unifiedTightSolution_adj_step dep la c kn
          hk.speedBound_nonneg (W) la i h₁ h₂)
        (fun _ _ _ h => (S).nonneg_of_plays (W) la h) r k hz
      have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hu
      rw [ENNReal.toReal_ofReal (div_nonneg (unifiedJumpRoughCap_nonneg dep _) (by norm_num))] at hr
      simpa [billedRoughness,billedStep,hz,mul_div_assoc] using
        mul_le_mul_of_nonneg_left hr c.roughness.coe_nonneg

variable (byRuns : Bool)

local notation "slot" => billedPrice byRuns (c.missed : ℝ) c.discontinuities J
local notation "initialBias" => billedBias byRuns (c.missed : ℝ) c.discontinuities J

private def outputBill (w : World H R) (f : Fin R → ℕ → Option ℝ) (r : Fin R) (k : ℕ) : ℝ :=
  c.roughness * (billedRoughness byRuns w f r k).toReal + c.missed * (missedAt (f r) k : ℝ) +
    c.discontinuities * (discontinuityAt (f r) k : ℝ)

include hk in
private theorem outputBill_exact (k : ℕ) :
    outputBill c byRuns (W) F r k ≤
      slotCost c.missed c.discontinuities (billedStep byRuns J (F r (k+2)).isSome)
        (F r k).isSome (F r (k+1)).isSome +
        c.missed * (if (F r k).isSome then (missedAt (F r) k : ℝ) else 0) := by
  have mono : ∀ ⦃i k x y⦄, i < k → F r i = some x → F r k = some y → x < y :=
    fun {_ _ _ _} => unifiedTightSolution_plays_strictMono dep la c kn hk.speedBound_nonneg
      hk.speedBound_lt_one (W) la r
  have zero (h : ¬ PlaysContinuously (F r) k) : billedRoughness byRuns (W) F r k = 0 :=
    nonpos_iff_eq_zero.mp ((billed_le r byRuns (W) F k).trans_eq ((W).roughnessCost_eq_zero_of_break h))
  unfold outputBill
  cases hx : F r k with
  | none =>
    have hb : ¬ PlaysContinuously (F r) k := by simp [PlaysContinuously,hx]
    simp [zero hb,discontinuityAt,hx,Spec.missedAt_of_none hx,slotCost]
  | some x =>
    cases hy : F r (k+1) with
    | none =>
      have hb : ¬ PlaysContinuously (F r) k := by simp [PlaysContinuously,hy]
      simp [zero hb,discontinuityAt,hx,hb,slotCost]
      exact (add_comm ..).le
    | some y =>
      have hu := (abs_le.mp (unifiedTightSolution_adj_step dep la c kn
        hk.speedBound_nonneg (W) la r hx hy)).2
      have hc : PlaysContinuously (F r) k :=
        ⟨x,y,hx,hy,mono k.lt_succ_self hx hy,by linarith only [hu,hk.speedBound_lt_one]⟩
      have hr := billed_step_le dep la c hk p r byRuns k hx hy
      simp [discontinuityAt,hc,slotCost,hx]
      linarith only [hr]

include hk in
private theorem skipped_step (k : ℕ) :
    (if (F r k).isSome then (missedAt (F r) k : ℝ) else 0) + cursor (F r) k ≤
      cursor (F r) (k+1) := by
  cases hx : F r k with
  | none => simp [cursor,lastPlayed_succ_none hx]
  | some x =>
    exact skip_le (fun _ _ h => (S).nonneg_of_plays (W) la h)
      (fun {_ _ _ _} => unifiedTightSolution_plays_strictMono dep la c kn hk.speedBound_nonneg
        hk.speedBound_lt_one (W) la r) hx

include hk in
private theorem outputBill_le (k : ℕ) :
    outputBill c byRuns (W) F r k + c.missed * cursor (F r) k ≤
      slotCost c.missed c.discontinuities (billedStep byRuns J (F r (k+2)).isSome)
        (F r k).isSome (F r (k+1)).isSome +
        c.missed * cursor (F r) (k+1) := by
  have h := outputBill_exact dep la c hk p r byRuns k
  have hs := mul_le_mul_of_nonneg_left (skipped_step dep la c hk p r k) c.missed.coe_nonneg
  rw [mul_add] at hs
  exact (add_le_add_left h _).trans (by rw [add_assoc]; exact add_le_add le_rfl hs)

variable (mode : OutputCharge)

local notation "ceilingCredit" =>
  mode.limit (c.missed : ℝ) c.discontinuities J kn.speedBound
local notation "priceAt" => mode.price (c.missed : ℝ) c.discontinuities J kn.speedBound
local notation "biasAt" => chargeBias mode (c.missed : ℝ) c.discontinuities J kn.speedBound

include hk in
private theorem adjacent {k : ℕ} {x y : ℝ} (hx : F r k = some x) (hy : F r (k+1) = some y) :
    0 ≤ x ∧ x < y ∧ y - x - 1 ≤ kn.speedBound := by
  have h := abs_le.mp (unifiedTightSolution_adj_step dep la c kn
    hk.speedBound_nonneg (W) la r hx hy)
  exact ⟨(S).nonneg_of_plays (W) la hx, by linarith only [h.1,hk.speedBound_lt_one], h.2⟩

include hk in
private theorem outputSum_le {q : ℝ} (hq : q ∈ Set.Icc 0 ceilingCredit) (K : ℕ) :
    (∑ k ∈ range K, outputBill c mode.separatesSmooth (W) F r k) + q * crossings (F r) K ≤
      c.missed * cursor (F r) K + priceAt q * (K : ℝ) + biasAt q := by
  let h := fun k => stepValue mode c.missed c.discontinuities J kn.speedBound q
    (F r k) (F r (k+1))
  have bounds (k : ℕ) : h k ∈ Set.Icc 0 (biasAt q) :=
    stepValue_bounds mode c.missed.coe_nonneg c.discontinuities.coe_nonneg
      (step_nonneg dep c _) hk.speedBound_nonneg hq _ _
      (fun _ hx => (S).nonneg_of_plays (W) la hx)
  refine (le_add_of_nonneg_right (bounds K).1).trans ?_
  induction K with
  | zero =>
    simp only [crossings,range_zero,sum_empty,Nat.cast_zero,mul_zero,add_zero,zero_add,
      cursor,lastPlayed,Option.getD_none,Nat.floor_zero,neverPlayed,filter_empty,card_empty]
    exact (bounds 0).2
  | succ K ih =>
    have hstep := step_payment mode c.missed.coe_nonneg hk.speedBound_lt_one hq
      (F r K) (F r (K+1)) (F r (K+2)) (fun _ _ => adjacent dep la c hk p r)
    have hs := outputBill_le dep la c hk p r mode.separatesSmooth K
    unfold crossings at ih ⊢
    rw [sum_range_succ,sum_range_succ,Nat.cast_add,Nat.cast_succ]
    unfold h at ih ⊢
    linarith only [ih,hstep,hs]

/-- Common deterministic horizon for source frames and for output
samples after source time zero. -/
def sampleBudget (T : Time) : ℕ := ⌈dep.rate * Real.exp maxClockLogRate * T⌉₊

theorem speaker_count_le_budget (T : Time) :
    speakerSampleCount dep p r T ≤ speakerSampleCount dep p r 0 + sampleBudget dep T := by
  let k := speakerSampleCount dep p r 0
  let n := sampleBudget dep T
  have ho : 0 ≤ ((W).speaker r).out k := Nat.find_spec (exists_out_ge dep p r 0)
  have h := (unifiedWorld_out_sub_bounds dep p r (Nat.le_add_right k n)).1
  rw [Nat.cast_add,add_sub_cancel_left] at h
  have ht : T ≤ Real.exp (-maxClockLogRate) * ((n : ℝ) / dep.rate) := by
    rw [Real.exp_neg, inv_mul_eq_div,le_div_iff₀ (Real.exp_pos _),le_div_iff₀ dep.rate_pos]
    exact (show T * Real.exp maxClockLogRate * dep.rate =
      dep.rate * Real.exp maxClockLogRate * T by ring).le.trans (Nat.le_ceil _)
  apply Nat.find_min' (exists_out_ge dep p r T)
  exact (ht.trans h).trans (sub_le_self _ ho)

private theorem cursor_le (T : Time) {N : ℕ}
    (hn : ∀ n, (W).source.capture n < T → n < N) :
    cursor (F r) (speakerSampleCount dep p r T) ≤ (neverPlayed (F r) N : ℝ) := by
  unfold cursor
  apply Nat.cast_le.mpr
  apply unplayed_mono
  cases hx : lastPlayed (F r) (speakerSampleCount dep p r T) with
  | none => simp
  | some x =>
    obtain ⟨ht,hx'⟩ := lastPlayed_some hx
    have hc := (codedSolution_plays_capture_lt_out (S) (W) la r _ hx').2
    have ho := not_le.mp (Nat.find_min (exists_out_ge dep p r T)
      (show speakerSampleCount dep p r T - 1 - trailing (F r) (speakerSampleCount dep p r T)
        < speakerSampleCount dep p r T by omega))
    rw [Int.floor_toNat] at hc
    exact (hn _ (hc.trans ho)).le

omit pop in
private theorem settled_count (f : ℕ → Option ℝ) (n N K : ℕ) (hn : n ≤ N)
    (h : ∀ i < n, ∀ k, Covers f k i → k < K)
    (hc : ∀ k x y, f k = some x → f (k+1) = some y → x < y ∧ y < x + 2) :
    n ≤ neverPlayed f N + crossings f K := by
  let skipped := (range N).filter fun i => ¬ PlaysFrame f i
  let frames := fun k => assigned (f k) (f (k+1)) (f (k+2)).isSome
  have inside (i : ℕ) (hi : i < n) (k : ℕ) (x y : ℝ) (hx : f k = some x)
      (hy : f (k+1) = some y) (hl : x ≤ i) (hr : (i : ℝ) < y ∨ f (k+2) = none)
      (hu : (i : ℝ) ≤ y) : i ∈ (range K).biUnion frames := by
    obtain ⟨ht,hb⟩ := hc k x y hx hy
    have hk := h i hi k ⟨x,y,hx,hy,ht,hb,hl,hu⟩
    refine mem_biUnion.mpr ⟨k,mem_range.mpr hk,?_⟩
    simp only [frames,hx,hy,assigned,mem_Ico]
    refine ⟨Nat.ceil_le.mpr hl,?_⟩
    split
    · rename_i hs
      exact Nat.lt_ceil.mpr (hr.resolve_right (by intro he; simp [he] at hs))
    · exact Nat.lt_succ_of_le (Nat.le_floor hu)
  have hsub : range n ⊆ skipped ∪ (range K).biUnion frames := by
    intro i hi
    have hin := mem_range.mp hi
    by_cases hp : PlaysFrame f i
    · obtain ⟨k,x,y,hx,hy,_,_,hl,hh⟩ := hp
      apply mem_union_right
      rcases hh.lt_or_eq with ht|he
      · exact inside i hin k x y hx hy hl (.inl ht) hh
      cases hz : f (k+2) with
      | none => exact inside i hin k x y hx hy hl (.inr hz) hh
      | some z =>
        have ht := he.trans_lt (hc (k+1) y z hy hz).1
        exact inside i hin (k+1) y z hy hz he.ge (.inl ht) ht.le
    exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (hin.trans_le hn),hp⟩)
  exact (card_range n).symm.le.trans ((card_le_card hsub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)))

local notation "slow" => dep.rate / Real.exp maxClockLogRate
local notation "drain" => tightHardLatencyCap dep kn

include hk in
/-- All sufficiently old source frames are either never played or
already assigned to a continuous output step. The last drain interval
is left out, including any step that might first play after T. -/
private theorem old_frames_le (T : Time) {N : ℕ}
    (hn : ∀ n, (W).source.capture n < T → n < N) :
    slow * (T - drain) ≤ (neverPlayed (F r) N : ℝ) +
      crossings (F r) (speakerSampleCount dep p r T) := by
  let n := ⌈slow * (T - drain)⌉₊
  have he (i : ℕ) (hi : i < n) : (W).source.capture i + drain < T := by
    have hu := (unifiedWorld_capture_sub_bounds dep p (Nat.zero_le i)).2
    rw [unifiedWorld_capture_zero, sub_zero, Nat.cast_zero, sub_zero] at hu
    have hh : (i : ℝ) < slow * (T - drain) := Nat.lt_ceil.mp hi
    have hr := dep.rate_pos
    have hp := Real.exp_pos maxClockLogRate
    rw [div_mul_eq_mul_div, lt_div_iff₀ hp] at hh
    rw [← mul_div_assoc, le_div_iff₀ hr] at hu
    apply lt_of_mul_lt_mul_right _ hr.le
    linarith only [hh,hu]
  have hN : n ≤ N := le_of_not_gt fun h => (Nat.lt_irrefl N)
    (hn N (lt_of_le_of_lt (le_add_of_nonneg_right (tightHardLatencyCap_pos dep kn).le) (he N h)))
  refine (Nat.le_ceil _).trans ?_
  have hc := settled_count (F r) n N (speakerSampleCount dep p r T) hN (by
    intro i hi k hk'
    obtain ⟨x,_,hx,_,_,_,hxi,_⟩ := hk'
    have hl := unifiedTightSolution_played_sample_lag_le dep la c hk p r hx hxi
    have ht : ((W).speaker r).out k < T := by
      linarith only [he i hi, hl, tightSpeakerHardLatencyCap_le dep r kn,
        div_pos (Real.exp_pos maxClockLogRate) dep.rate_pos]
    apply lt_of_not_ge
    intro h
    have hu : T ≤ ((W).speaker r).out (speakerSampleCount dep p r T) :=
      Nat.find_spec (exists_out_ge dep p r T)
    exact ht.not_ge (hu.trans (((W).speaker r).out_strictMono.monotone h))) (by
    intro k x y hx hy
    have ha := adjacent dep la c hk p r hx hy
    exact ⟨ha.2.1,by linarith only [ha.2.2,hk.speedBound_lt_one]⟩)
  exact_mod_cast hc

omit pop in
private theorem early_intersection {b e u δ q p a : ℝ}
    (hu : 0 ≤ u) (hd : δ ∈ Set.Icc (0 : ℝ) 1) (hr : 3*δ < 2+u)
    (hb : b ≤ a) (he : e+(2+u)*q ≤ 3*a) (hl : (1+u)*q ≤ a)
    (hq : q ∈ Set.Icc (0 : ℝ) p) :
    let y := min (min (b/(1+u)) (max 0 (3*b-e)/(2+u))) p
    max b (max ((e+(2+u)*y)/3) ((1+u)*y)) - δ*y ≤ a - δ*q := by
  intro y
  have h₁ : 0 < 1+u := by positivity
  have h₂ : 0 < 2+u := by positivity
  have hy : y ≤ b/(1+u) := (min_le_left ..).trans (min_le_left ..)
  have hy' : y ≤ max 0 (3*b-e)/(2+u) := (min_le_left ..).trans (min_le_right ..)
  rw [sub_le_iff_le_add,max_le_iff,max_le_iff]
  rcases lt_or_ge q y with h|h
  · have hb' := (le_div_iff₀ h₁).mp hy
    have he' := (le_div_iff₀ h₂).mp hy'
    have hp := mul_pos (hq.1.trans_lt h) h₂
    have hpos : 0 < 3*b-e := by
      apply lt_of_not_ge
      intro hz
      rw [max_eq_left hz] at he'
      exact hp.not_ge he'
    rw [max_eq_right hpos.le] at he'
    have hd' := mul_le_mul_of_nonneg_left h.le hd.1
    exact ⟨by linarith only [hb,hd'],by linarith only [hb,hd',he'],by linarith only [hb,hd',hb']⟩
  have hs := mul_le_mul_of_nonneg_right hr.le (sub_nonneg.mpr h)
  have ht := mul_le_mul_of_nonneg_right (show δ ≤ 1+u by linarith only [hd.2,hu])
    (sub_nonneg.mpr h)
  refine ⟨?_,by linarith only [he,hs],by linarith only [hl,ht]⟩
  rcases h.eq_or_lt with h|h
  · linarith only [congrArg (δ * ·) h,hb]
  have hbound := lt_of_lt_of_le h hq.2
  have hyc : y = min (b/(1+u)) (max 0 (3*b-e)/(2+u)) :=
    min_eq_left (le_of_lt (lt_of_not_ge fun hp => hbound.ne (min_eq_right hp)))
  rcases min_choice (b/(1+u)) (max 0 (3*b-e)/(2+u)) with hv|hv
  · have hx := (div_le_iff₀ h₁).mp (hyc.trans hv).ge
    linarith only [hl,ht,hx]
  · have hx := (le_max_right 0 (3*b-e)).trans ((div_le_iff₀ h₂).mp (hyc.trans hv).ge)
    linarith only [he,hs,hx]

omit pop in
private theorem late_intersection {b e u δ q p a : ℝ}
    (hu : 0 ≤ u) (hd : δ ∈ Set.Icc (0 : ℝ) 1) (hr : 2+u ≤ 3*δ)
    (hb : b ≤ a) (he : e+(2+u)*q ≤ 3*a) (hl : (1+u)*q ≤ a)
    (hq : q ∈ Set.Icc (0 : ℝ) p) :
    let y := min (max (b/(1+u)) (e/(1+2*u))) p
    max b (max ((e+(2+u)*y)/3) ((1+u)*y)) - δ*y ≤ a - δ*q := by
  intro y
  have h₁ : 0 < 1+u := by positivity
  have h₂ : 0 < 1+2*u := by positivity
  rw [sub_le_iff_le_add,max_le_iff,max_le_iff]
  rcases le_or_gt q y with h|h
  · have hs := mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr h)
    have ht := mul_le_mul_of_nonneg_left h hd.1
    refine ⟨by linarith only [hb,ht],by linarith only [he,hs],?_⟩
    rcases le_max_iff.mp (show y ≤ max (b/(1+u)) (e/(1+2*u)) from min_le_left ..) with h|h
    · linarith only [hb,ht,(le_div_iff₀ h₁).mp h]
    · linarith only [he,hs,(le_div_iff₀ h₂).mp h]
  have ht := mul_le_mul_of_nonneg_right (show δ ≤ 1+u by linarith only [hd.2,hu])
    (sub_nonneg.mpr h.le)
  have hbound := lt_of_lt_of_le h hq.2
  have hyc : y = max (b/(1+u)) (e/(1+2*u)) :=
    min_eq_left (le_of_lt (lt_of_not_ge fun hp => hbound.ne (min_eq_right hp)))
  have hb' := (div_le_iff₀ h₁).mp ((le_max_left _ _).trans hyc.ge)
  have he' := (div_le_iff₀ h₂).mp ((le_max_right _ _).trans hyc.ge)
  exact ⟨by linarith only [hl,ht,hb'],by linarith only [hl,ht,he'],by linarith only [hl,ht]⟩

omit pop in
/-- Among prices supported by a potential on the two play flags and
credits within the skip budget, the advance comparison gives the least
discounted charge. This optimizes the accounting for this step bound. -/
private theorem runAdvance_le_of_feasible {m d j u room q a : ℝ} (hu : 0 ≤ u)
    (hq : q ∈ Set.Icc 0 room) (h : Bool → Bool → ℝ)
    (hf : ∀ x y z, slotCost m d (billedStep true j z + ((1+u)*q + if z then 0 else q)) x y +
      h y z ≤ a + h x y) :
    let y := min (runAdvanceCredit m d j u) room
    runAdvancePrice m d j u y - slotDiscount y ≤ a - slotDiscount q := by
  have h₀ := hf false false false
  have h₁ := hf false true false
  have h₂ := hf true false true
  have h₃ := hf false true true
  have h₄ := hf true true false
  have h₅ := hf true true true
  simp only [slotCost,billedStep,Bool.false_eq_true,ite_false,ite_true] at h₀ h₁ h₂ h₃ h₄ h₅
  let b := max m ((m+d)/2)
  let e := m+d+j/3
  let δ := slotDiscount (1 : ℝ)
  have hd : δ ∈ Set.Icc 0 1 := slotDiscount_bounds zero_le_one
  have hb : b ≤ a := max_le (by linarith only [h₀]) (by linarith only [h₁,h₂])
  have he : e + (2+u)*q ≤ 3*a := by unfold e; linarith only [h₂,h₃,h₄]
  have hl : (1+u)*q ≤ a := by linarith only [h₅]
  have disc (x : ℝ) : slotDiscount x = δ*x := by
    change x / Real.exp maxClockLogRateK / Real.exp maxClockLogRateK =
      1 / Real.exp maxClockLogRateK / Real.exp maxClockLogRateK * x
    ring
  have ht : AlgScalar.lt (sMul (sAdd (sAdd s1 s1) s1) (slotDiscount (s1 : ℝ)))
      (sAdd (sAdd s1 s1) u) = true ↔ 3*δ < 2+u := by
    change decide ((1+1+1)*δ < 1+1+u) = true ↔ _
    rw [decide_eq_true_iff]
    norm_num
  have hc : runAdvanceCredit m d j u = if 3*δ < 2+u then
      min (b/(1+u)) (max 0 (3*b-e)/(2+u)) else max (b/(1+u)) (e/(1+2*u)) := by
    unfold runAdvanceCredit
    dsimp only
    simp only [ht]
    change (if 3*δ < 2+u then min (max m ((m+d)/(1+1))/(1+u))
      (max 0 ((1+1+1)*max m ((m+d)/(1+1))-(m+d+j/(1+1+1)))/(1+1+u))
      else max (max m ((m+d)/(1+1))/(1+u)) ((m+d+j/(1+1+1))/(1+(1+1)*u))) = _
    unfold b e
    norm_num
  dsimp only
  rw [runAdvancePrice_real,disc,disc,hc]
  split
  · exact early_intersection hu hd (by assumption) hb he hl hq
  · exact late_intersection hu hd (le_of_not_gt (by assumption)) hb he hl hq

section Advance

local notation "C" => EvalWeights.ofWeights c
local notation "cfg" => AlgConfig.ofDeployment dep
local notation "tp" => tightParamsOfDeployment dep la c kn

omit [TimingSupport pop] in
include hk in
theorem deliveryCredit_bounds :
    deliveryCredit cfg tp C mode ∈ Set.Icc 0 (mode.limit (c.missed : ℝ) c.discontinuities J kn.speedBound) := by
  have hr : 0 ≤ skipRoom cfg tp C := div_nonneg (le_max_left ..)
    (mul_pos dep.rate_pos (Real.exp_pos _)).le
  have hb := mode.limit_nonneg c.missed.coe_nonneg c.discontinuities.coe_nonneg
    (step_nonneg dep c kn.speedBound) hk.speedBound_nonneg
  exact ⟨le_min hb hr, min_le_left ..⟩

omit [TimingSupport pop] in
include hk in
/-- The rate used by the full timing comparison attains the least
discounted slot price over the four cycles. The skip budget is the same
one used to repay the credit on every unplayed frame. -/
theorem creditedSlot_advance_isLeast :
    IsLeast {net : ℝ | ∃ q ∈ Set.Icc (0 : ℝ) (skipRoom cfg tp C),
      ∃ (a : ℝ) (h : Bool → Bool → ℝ), net = a - slotDiscount q ∧
        ∀ x y z, slotCost c.missed c.discontinuities (billedStep true J z +
          ((1+kn.speedBound)*q + if z then 0 else q)) x y + h y z ≤ a + h x y}
      (creditedSlot cfg tp C .advance) := by
  constructor
  · let q := deliveryCredit cfg tp C .advance
    have hq := deliveryCredit_bounds dep la c hk .advance
    exact ⟨q,⟨hq.1,min_le_right ..⟩,runAdvancePrice (c.missed : ℝ) c.discontinuities J kn.speedBound q,
      cycleValue .advance c.missed c.discontinuities J kn.speedBound q,rfl,
      cycle_feasible .advance c.missed.coe_nonneg hq.2⟩
  · rintro _ ⟨q,hq,a,h,rfl,hf⟩
    exact runAdvance_le_of_feasible hk.speedBound_nonneg hq h hf

end Advance

omit pop in
theorem slotDiscount_le_price (byRuns : Bool) {m d j q : ℝ} (hm : 0 ≤ m) (hj : 0 ≤ j)
    (hq : q ∈ Set.Icc 0 (crossingCredit byRuns m d j)) :
    slotDiscount q ≤ billedPrice byRuns m d j := by
  refine (slotDiscount_bounds hq.1).2.trans ?_
  have h := (le_crossingCredit_iff byRuns hm).mp hq.2
  cases byRuns
  · change j+2*q ≤ slotPrice m d j at h
    change q ≤ slotPrice m d j
    linarith only [h,hq.1,hj]
  change 2*q ≤ runPrice m d j ∧ _ at h
  change q ≤ runPrice m d j
  linarith only [h.1,hq.1]

variable (kn) in
def creditBoundary (q : ℝ) : ℝ := slotDiscount q + q * slow * drain

include hk in
private theorem credit_le (T : Time) {N : ℕ}
    (hn : ∀ n, (W).source.capture n < T → n < N) {q : ℝ} (hq : 0 ≤ q) :
    slotDiscount q * sampleBudget dep T ≤ creditBoundary dep kn q +
      q * (neverPlayed (F r) N : ℝ) + q * crossings (F r) (speakerSampleCount dep p r T) := by
  have hd := (slotDiscount_bounds hq).1
  have hr := dep.rate_pos
  have ht := tightHardLatencyCap_pos dep kn
  unfold creditBoundary
  have hv := mul_pos hr (Real.exp_pos maxClockLogRate)
  by_cases hp : 0 ≤ T
  · have hw := mul_le_mul_of_nonneg_left
      (Nat.ceil_lt_add_one (mul_nonneg hv.le hp)).le hd
    have he : slotDiscount q * (dep.rate * Real.exp maxClockLogRate * T) = q * slow * T := by
      change q / Real.exp maxClockLogRateK / Real.exp maxClockLogRateK * _ = _
      rw [maxClockLogRateK_eq]
      field_simp
    unfold sampleBudget
    linarith only [hw, he, mul_le_mul_of_nonneg_left (old_frames_le dep la c hk p r T hn) hq]
  have hz : sampleBudget dep T = 0 :=
    Nat.ceil_eq_zero.mpr (mul_nonpos_of_nonneg_of_nonpos hv.le (not_le.mp hp).le)
  rw [hz, Nat.cast_zero, mul_zero]
  positivity

omit [DecidableEq H] pop in
theorem outputPrice_nonneg (u : ℝ) : 0 ≤ outputPrice dep.rate u (EvalWeights.ofWeights c) :=
  c.missed.coe_nonneg.trans (slotPrice_bounds _ _ _).1

omit [DecidableEq H] pop in
private theorem outputBill_nonneg (w : World H R) (f : Fin R → ℕ → Option ℝ) (k : ℕ) :
    0 ≤ outputBill c byRuns w f r k := by
  unfold outputBill
  positivity

include hk in
private theorem outputBill_ofReal (k : ℕ) :
    ENNReal.ofReal (outputBill c byRuns (W) F r k) =
      c.roughness * billedRoughness byRuns (W) F r k + c.missed * (missedAt (F r) k : ℝ≥0∞) +
        c.discontinuities * (discontinuityAt (F r) k : ℝ≥0∞) := by
  unfold outputBill
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  simp only [ENNReal.ofReal_mul (NNReal.coe_nonneg _),ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_natCast,ENNReal.ofReal_toReal
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        ((billed_le r byRuns (W) F k).trans (rough_le dep la c hk p r k)))]

/-- Price each pre-capture sample at the same uniform slot price.
The initial random clock offset then contributes one integrable term. -/
def startupWeights (u : ℝ) : Weights :=
  { c with missed := ⟨outputPrice dep.rate u (EvalWeights.ofWeights c), outputPrice_nonneg dep c u⟩ }

/-- The cumulative advance comparison can have a larger gross slot price.
It must pay that price also for samples before the first source capture. -/
def chargeStartup (u q : ℝ) : Weights :=
  match mode with
  | .advance => { c with missed := ⟨runAdvancePrice c.missed c.discontinuities
      (stepPrice dep.rate u (EvalWeights.ofWeights c)) u q,
      c.missed.coe_nonneg.trans (runAdvancePrice_bounds ..).1⟩ }
  | _ => startupWeights dep c u

local notation "early" => chargeStartup dep c mode kn.speedBound

omit pop [DecidableEq H] in
private theorem price_le_startup (q : ℝ) : priceAt q ≤ ((early q).missed : ℝ) := by
  cases mode
  · exact le_rfl
  · exact billedPrice_le true _ _ _ c.missed.coe_nonneg
  · exact le_rfl

omit pop in
theorem slotDiscount_le_chargePrice {m d j u q : ℝ}
    (hm : 0 ≤ m) (hj : 0 ≤ j) (hu : 0 ≤ u) (hq : q ∈ Set.Icc 0 (mode.limit m d j u)) :
    slotDiscount q ≤ mode.price m d j u q := by
  cases mode
  · exact slotDiscount_le_price false hm hj hq
  · exact slotDiscount_le_price true hm hj hq
  · refine (slotDiscount_bounds hq.1).2.trans (le_trans ?_ (runAdvancePrice_bounds m d j u q).2.2.2)
    linarith only [mul_nonneg hu hq.1]

include hk in
private theorem speaker_bill_le (T : Time) {N : ℕ}
    (hn : ∀ n, (W).source.capture n < T → n < N) {q : ℝ} (hq : q ∈ Set.Icc 0 ceilingCredit) :
    let K := speakerSampleCount dep p r T
    ((c.roughness : ℝ≥0∞) * ∑ k ∈ range K, billedRoughness mode.separatesSmooth (W) F r k) +
      (c.missed * ∑ k ∈ range K, (missedAt (F r) k : ℝ≥0∞)) +
      (c.discontinuities * ∑ k ∈ range K, (discontinuityAt (F r) k : ℝ≥0∞)) ≤
    ENNReal.ofReal ((early q).missed : ℝ) * speakerSampleCount dep p r 0 +
      (ENNReal.ofReal (biasAt q + creditBoundary dep kn q) +
        ENNReal.ofReal (priceAt q - slotDiscount q) * sampleBudget dep T) +
      ENNReal.ofReal (c.missed + q) * (neverPlayed (F r) N : ℝ≥0∞) := by
  intro K
  have ha := (early q).missed.coe_nonneg
  have hs : 0 ≤ priceAt q := c.missed.coe_nonneg.trans (missed_le_chargePrice ..)
  have hd := (slotDiscount_bounds hq.1).1
  have hq' := hq.1
  have hm := add_nonneg c.missed.coe_nonneg hq'
  have hv := sub_nonneg.mpr (slotDiscount_le_chargePrice mode c.missed.coe_nonneg
    (step_nonneg dep c kn.speedBound) hk.speedBound_nonneg hq)
  have hb : 0 ≤ biasAt q + creditBoundary dep kn q := by
    have h := stepValue_bounds mode c.missed.coe_nonneg c.discontinuities.coe_nonneg
      (step_nonneg dep c kn.speedBound) hk.speedBound_nonneg hq none none (by simp)
    refine add_nonneg (h.1.trans h.2) ?_
    exact add_nonneg hd (mul_nonneg (mul_nonneg hq' (div_pos dep.rate_pos (Real.exp_pos _)).le)
      (tightHardLatencyCap_pos dep kn).le)
  have hu : (∑ k ∈ range K, outputBill c mode.separatesSmooth (W) F r k) ≤
      ((early q).missed : ℝ) * (speakerSampleCount dep p r 0 : ℝ) + (biasAt q + creditBoundary dep kn q +
        (priceAt q - slotDiscount q) * sampleBudget dep T) +
        (c.missed + q) * (neverPlayed (F r) N : ℝ) := by
    have ho := outputSum_le dep la c hk p r mode hq K
    have hc := credit_le dep la c hk p r T hn hq.1
    have ht : (K : ℝ) ≤ (speakerSampleCount dep p r 0 : ℝ) + sampleBudget dep T := by
      exact_mod_cast speaker_count_le_budget dep p r T
    dsimp only [K] at ho ht ⊢
    linarith only [ho, hc, mul_le_mul_of_nonneg_left (cursor_le dep la c (kn := kn) p r T hn) c.missed.coe_nonneg,
      mul_le_mul_of_nonneg_left ht hs, mul_le_mul_of_nonneg_right
        (price_le_startup dep c (kn := kn) mode q)
        (Nat.cast_nonneg (α := ℝ) (speakerSampleCount dep p r 0))]
  have h := ENNReal.ofReal_le_ofReal hu
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => outputBill_nonneg c r mode.separatesSmooth (W) F i),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add hb (by positivity)] at h
  simp only [ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hv, ENNReal.ofReal_mul hm,
    ENNReal.ofReal_natCast] at h
  simp only [outputBill_ofReal dep la c hk p r mode.separatesSmooth, sum_add_distrib,← mul_sum] at h
  exact h

private theorem aggregate_output_price (T : Time) (N : ℕ) (q : ℝ)
    (earlyPrice : Weights) (fixed debit : ℝ≥0∞)
    (h : ∀ r, let K := speakerSampleCount dep p r T
      c.roughness * (∑ k ∈ range K, billedRoughness mode.separatesSmooth (W) F r k) +
        c.missed * (∑ k ∈ range K, (missedAt (F r) k : ℝ≥0∞)) +
        c.discontinuities * (∑ k ∈ range K, (discontinuityAt (F r) k : ℝ≥0∞)) ≤
      ENNReal.ofReal (earlyPrice.missed : ℝ) * speakerSampleCount dep p r 0 + fixed +
        ENNReal.ofReal (c.missed + q) * (neverPlayed (F r) N : ℝ≥0∞) +
        debit * (∑ k ∈ range K, (discontinuityAt (F r) k : ℝ≥0∞))) :
    c.roughness * (W).accruedOutputs (billedRoughness mode.separatesSmooth (W) F) T +
      c.missed * (W).accruedOutputs (fun i k => (missedAt (F i) k : ℝ≥0∞)) T +
      c.discontinuities * (W).accruedOutputs (fun i k => (discontinuityAt (F i) k : ℝ≥0∞)) T ≤
    preCaptureCost dep earlyPrice p + fixed +
      (R : ℝ≥0∞)⁻¹ * ∑ j : Fin R,
        ENNReal.ofReal (c.missed + q) * (neverPlayed (F j) N : ℝ≥0∞) +
      debit * (W).accruedOutputs (fun i k => (discontinuityAt (F i) k : ℝ≥0∞)) T := by
  have ho := exists_out_ge dep p
  unfold preCaptureCost
  simp only [World.accruedOutputs_eq_sum _ _ (fun i => ho i T),
    World.accruedOutputs_eq_sum _ _ (fun i => ho i 0),sum_const,card_range,nsmul_eq_mul,mul_one]
  rw [mul_left_comm (c.roughness : ℝ≥0∞),mul_left_comm (c.missed : ℝ≥0∞),
    mul_left_comm (c.discontinuities : ℝ≥0∞),← mul_add,← mul_add,
    mul_left_comm (earlyPrice.missed : ℝ≥0∞),mul_left_comm debit,mul_sum _ _ debit]
  rw [mul_sum _ _ (c.roughness : ℝ≥0∞),mul_sum _ _ (c.missed : ℝ≥0∞),
    mul_sum _ _ (c.discontinuities : ℝ≥0∞),← sum_add_distrib,← sum_add_distrib]
  have he : (earlyPrice.missed : ℝ≥0∞) = ENNReal.ofReal (earlyPrice.missed : ℝ) :=
    ENNReal.ofReal_coe_nnreal.symm
  rw [he]
  refine (mul_le_mul_right (sum_le_sum fun i _ => h i) _).trans ?_
  rw [sum_add_distrib,mul_add]
  refine add_le_add ?_ le_rfl
  rw [sum_add_distrib,mul_add]
  refine add_le_add ?_ le_rfl
  rw [sum_add_distrib,mul_add,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_assoc,← mul_sum]
  exact add_le_add le_rfl ((mul_le_mul_left (ENNReal.inv_mul_le_one _) _).trans (one_mul _).le)

include hk in
/-- Discount every settled frame at the slow capture rate. Repay
the discount on each skipped frame before taking the speaker mean. -/
theorem billed_outputs_with_credit_le (T : Time) {N : ℕ}
    (hn : ∀ n, (W).source.capture n < T → n < N) {q : ℝ} (hq : q ∈ Set.Icc 0 ceilingCredit) :
    c.roughness * (W).accruedOutputs (billedRoughness mode.separatesSmooth (W) F) T +
      c.missed * (W).accruedOutputs (fun i k => (missedAt (F i) k : ℝ≥0∞)) T +
      c.discontinuities * (W).accruedOutputs (fun i k => (discontinuityAt (F i) k : ℝ≥0∞)) T ≤
    preCaptureCost dep (early q) p +
      (ENNReal.ofReal (biasAt q + creditBoundary dep kn q) +
        ENNReal.ofReal (priceAt q - slotDiscount q) * sampleBudget dep T) +
      (R : ℝ≥0∞)⁻¹ * ∑ j : Fin R,
        ENNReal.ofReal (c.missed + q) * (neverPlayed (F j) N : ℝ≥0∞) := by
  refine (aggregate_output_price dep la c (kn := kn) p mode T N q (early q) _ 0
    (fun i => ?_)).trans_eq (by rw [zero_mul,add_zero])
  simpa only [zero_mul,add_zero] using speaker_bill_le dep la c hk p i mode T hn hq

include hk in
theorem billed_outputs_with_skips_le (T : Time) {N : ℕ}
    (hn : ∀ n, (W).source.capture n < T → n < N) :
    c.roughness * (W).accruedOutputs (billedRoughness byRuns (W) F) T +
      c.missed * (W).accruedOutputs (fun i k => (missedAt (F i) k : ℝ≥0∞)) T +
      c.discontinuities * (W).accruedOutputs (fun i k => (discontinuityAt (F i) k : ℝ≥0∞)) T ≤
    preCaptureCost dep (startupWeights dep c kn.speedBound) p +
      (ENNReal.ofReal initialBias + ENNReal.ofReal slot * sampleBudget dep T) +
      (R : ℝ≥0∞)⁻¹ * ∑ j : Fin R, c.missed * (neverPlayed (F j) N : ℝ≥0∞) := by
  let which := if byRuns then OutputCharge.restart else OutputCharge.uniform
  have hnq : 0 ≤ which.limit (c.missed : ℝ) c.discontinuities J kn.speedBound := by
    cases byRuns <;> exact crossingCredit_nonneg ..
  have h := billed_outputs_with_credit_le dep la c hk p which T hn
    (q := 0) ⟨le_rfl, hnq⟩
  have hz : slotDiscount (0 : ℝ) = 0 := by
    change (0 : ℝ) / Real.exp maxClockLogRateK / Real.exp maxClockLogRateK = 0
    rw [zero_div, zero_div]
  simp only [creditBoundary, hz, zero_mul, add_zero, sub_zero, ENNReal.ofReal_coe_nnreal] at h
  unfold which at h
  cases byRuns <;> exact h

include hk in
/-- The source charge only includes frames without a covering step. This
allows the timing argument to spend their unused timing allowance. -/
theorem outputs_with_skips_le (T : Time) {N : ℕ}
    (hn : ∀ n, (W).source.capture n < T → n < N) :
    c.roughness * (W).accruedOutputs ((W).roughnessCost F) T +
      c.missed * (W).accruedOutputs (fun i k => (missedAt (F i) k : ℝ≥0∞)) T +
      c.discontinuities * (W).accruedOutputs (fun i k => (discontinuityAt (F i) k : ℝ≥0∞)) T ≤
    preCaptureCost dep (startupWeights dep c kn.speedBound) p +
      (ENNReal.ofReal B + ENNReal.ofReal A * sampleBudget dep T) +
      (R : ℝ≥0∞)⁻¹ * ∑ j : Fin R, c.missed * (neverPlayed (F j) N : ℝ≥0∞) :=
  billed_outputs_with_skips_le dep la c hk p false T hn

include hk in
theorem outputs_le (T : Time) :
    c.roughness * (W).accruedOutputs ((W).roughnessCost F) T +
      c.missed * (W).accruedOutputs (fun i k => (missedAt (F i) k : ℝ≥0∞)) T +
      c.discontinuities * (W).accruedOutputs (fun i k => (discontinuityAt (F i) k : ℝ≥0∞)) T ≤
    preCaptureCost dep (startupWeights dep c kn.speedBound) p +
      (ENNReal.ofReal B + ENNReal.ofReal (c.missed + A) * sampleBudget dep T) := by
  have hn (n : ℕ) (h : (W).source.capture n < T) : n < sampleBudget dep T :=
    Nat.cast_lt.mp ((unifiedWorld_capture_lt_bound dep p h).trans_le (Nat.le_ceil _))
  refine (outputs_with_skips_le dep la c hk p T hn).trans ?_
  have h := sum_le_sum (s := univ) (fun j _ => mul_le_mul_right
    (Nat.cast_le (α := ℝ≥0∞) |>.mpr (neverPlayed_le (F j) (sampleBudget dep T))) (c.missed : ℝ≥0∞))
  refine (add_le_add le_rfl (mul_le_mul_right h _)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc (R : ℝ≥0∞)⁻¹]
  refine (add_le_add le_rfl (mul_le_mul_left (ENNReal.inv_mul_le_one _) _)).trans_eq ?_
  rw [one_mul, ENNReal.ofReal_add c.missed.coe_nonneg (outputPrice_nonneg dep c _),
    ENNReal.ofReal_coe_nnreal,add_mul]
  ac_rfl

section MuteBill

local notation "exitFee" => (c.missed : ℝ) + c.discontinuities + J / 3

omit [DecidableEq H] pop in
private theorem next_mute (f : ℕ → Option ℝ) (K n : ℕ) :
    ∑ k ∈ range K, Gap.mute f (k+n) ≤ Gap.mutes K f + n := by
  induction n with
  | zero => simp [Gap.mutes]
  | succ n ih =>
    have he := sum_range_succ' (fun k => Gap.mute f (k+n)) K
    rw [sum_range_succ] at he
    simp only [Nat.add_right_comm _ 1 n] at he
    rw [Nat.cast_succ]
    simp only [← Nat.add_assoc]
    have h0 : 0 ≤ Gap.mute f (0+n) := by unfold Gap.mute; split <;> norm_num
    have h1 : Gap.mute f (K+n) ≤ 1 := by unfold Gap.mute; split <;> norm_num
    linarith only [he,ih,h0,h1]

include hk in
private theorem rough_to_break (k : ℕ) :
    c.roughness * billedRoughness true (W) F r k ≤
      ENNReal.ofReal (J/3) * discontinuityAt (F r) (k+1) := by
  by_cases h : PlaysContinuously (F r) k
  · obtain ⟨x,y,hx,hy,_⟩ := h
    cases hz : F r (k+2) with
    | some z => simp [billedRoughness,hx,hy,hz]
    | none =>
      have hs : discontinuityAt (F r) (k+1) = 1 := by
        have hn : ¬ PlaysContinuously (F r) (k+1) := by
          rintro ⟨_,_,_,h,_⟩
          rw [hz] at h
          contradiction
        simp [discontinuityAt,hy,hn]
      have hf : billedRoughness true (W) F r k ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top
          ((billed_le r true (W) F k).trans (rough_le dep la c hk p r k))
      have he := ENNReal.ofReal_le_ofReal (billed_step_le dep la c hk p r true k hx hy)
      rw [ENNReal.ofReal_mul c.roughness.coe_nonneg,ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_toReal hf,hz] at he
      rw [hs,Nat.cast_one,mul_one]
      exact he
  · rw [nonpos_iff_eq_zero.mp ((billed_le r true (W) F k).trans_eq
      ((W).roughnessCost_eq_zero_of_break h)),mul_zero]
    exact zero_le

include hk in
/-- Once continuous triples are accounted for, a remaining speed change
requires a break on the following step. At most one such break falls
outside the prefix, independently of the length of the interruption. -/
theorem rough_breaks_le (K : ℕ) :
    c.roughness * (∑ k ∈ range K, billedRoughness true (W) F r k) ≤
      ENNReal.ofReal (J/3) + ENNReal.ofReal (J/3) *
        ∑ k ∈ range K, (discontinuityAt (F r) k : ℝ≥0∞) := by
  let d := fun k => (discontinuityAt (F r) k : ℝ≥0∞)
  rw [mul_sum]
  refine (sum_le_sum fun k _ => rough_to_break dep la c hk p r k).trans ?_
  rw [← mul_sum]
  have h : ∑ k ∈ range K, d (k+1) ≤ ∑ k ∈ range (K+1), d k := by
    rw [sum_range_succ']
    exact le_self_add
  have hd : d K ≤ 1 := by
    simp [d,discontinuityAt]
    split <;> norm_num
  rw [sum_range_succ,add_comm] at h
  refine (mul_le_mul_right (h.trans (add_le_add hd le_rfl)) _).trans_eq ?_
  rw [mul_add,mul_one]

include hk in
private theorem rough_to_mute (k : ℕ) :
    c.roughness * (billedRoughness true (W) F r k).toReal ≤ J / 3 * Gap.mute (F r) (k+2) := by
  by_cases h : PlaysContinuously (F r) k
  · obtain ⟨x,y,hx,hy,_⟩ := h
    refine (billed_step_le dep la c hk p r true k hx hy).trans_eq ?_
    unfold Gap.mute billedStep
    cases (F r (k+2)).isSome <;> simp
  · have hz := nonpos_iff_eq_zero.mp
      ((billed_le r true (W) F k).trans_eq ((W).roughnessCost_eq_zero_of_break h))
    rw [hz,ENNReal.toReal_zero,mul_zero]
    exact mul_nonneg (div_nonneg (step_nonneg dep c _) (by norm_num))
      (by unfold Gap.mute; split <;> norm_num)

include hk in
/-- Only the non-smooth part. This keeps interruption accounting
independent of how many muted slots follow each break. -/
theorem rough_mutes_le (K : ℕ) :
    c.roughness * (∑ k ∈ range K, billedRoughness true (W) F r k) ≤
      ENNReal.ofReal (J/3 * 2) + ENNReal.ofReal (J/3) * ENNReal.ofReal (Gap.mutes K (F r)) := by
  have hj := div_nonneg (step_nonneg dep c kn.speedBound) (by norm_num : (0:ℝ) ≤ 3)
  have h := sum_le_sum (s := range K) fun k _ => rough_to_mute dep la c hk p r k
  rw [← mul_sum,← mul_sum] at h
  have h' := ENNReal.ofReal_le_ofReal (h.trans (mul_le_mul_of_nonneg_left
    (next_mute (F r) K 2) hj))
  rw [ENNReal.ofReal_mul c.roughness.coe_nonneg,ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg),
    Nat.cast_ofNat,mul_add,add_comm (J/3 * Gap.mutes K (F r))] at h'
  have hf (k : ℕ) : billedRoughness true (W) F r k ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((billed_le r true (W) F k).trans (rough_le dep la c hk p r k))
  simp only [ENNReal.ofReal_toReal (hf _)] at h'
  exact h'.trans (ENNReal.ofReal_add_le.trans (add_le_add le_rfl (ENNReal.ofReal_mul hj).le))

include hk in
private theorem bill_to_mute (k : ℕ) :
    outputBill c true (W) F r k ≤
      (c.missed : ℝ) * (if (F r k).isSome then (missedAt (F r) k : ℝ) else 0) +
      c.missed * Gap.mute (F r) k + c.discontinuities * Gap.mute (F r) (k+1) +
      J / 3 * Gap.mute (F r) (k+2) := by
  refine (outputBill_exact dep la c hk p r true k).trans ?_
  have hj := step_nonneg dep c kn.speedBound
  unfold Gap.mute
  cases (F r k).isSome <;> cases (F r (k+1)).isSome <;> cases (F r (k+2)).isSome <;>
    simp only [slotCost,billedStep,Bool.false_eq_true,↓reduceIte,mul_one,mul_zero] <;>
    linarith only [hj,c.discontinuities.coe_nonneg]

include hk in
/-- The last two slots can be affected by a mute beyond the horizon.
Their combined allowance is constant in the length of the prefix. -/
private theorem mute_bill (K : ℕ) :
    ∑ k ∈ range K, outputBill c true (W) F r k ≤
      c.missed * Gap.skips K (F r) + exitFee * (Gap.mutes K (F r) + 2) := by
  refine (sum_le_sum fun k _ => bill_to_mute dep la c hk p r k).trans ?_
  simp only [sum_add_distrib,← mul_sum,Gap.skips]
  have hd := mul_le_mul_of_nonneg_left (next_mute (F r) K 1) c.discontinuities.coe_nonneg
  have hj := step_nonneg dep c kn.speedBound
  have he := mul_le_mul_of_nonneg_left (next_mute (F r) K 2) (div_nonneg hj (by norm_num : (0:ℝ) ≤ 3))
  simp only [Gap.mutes,Nat.cast_one,Nat.cast_ofNat] at hd he ⊢
  linarith only [hd,he,c.discontinuities.coe_nonneg,c.missed.coe_nonneg]

include hk in
theorem mute_outputs_le (K : ℕ) :
    c.roughness * (∑ k ∈ range K, billedRoughness true (W) F r k) +
      c.missed * (∑ k ∈ range K, (missedAt (F r) k : ℝ≥0∞)) +
      c.discontinuities * (∑ k ∈ range K, (discontinuityAt (F r) k : ℝ≥0∞)) ≤
    ENNReal.ofReal (c.missed * Gap.skips K (F r) + exitFee * (Gap.mutes K (F r) + 2)) := by
  have h := ENNReal.ofReal_le_ofReal (mute_bill dep la c hk p r K)
  rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => outputBill_nonneg c r true (W) F k)] at h
  simpa only [outputBill_ofReal dep la c hk p r true, sum_add_distrib,← mul_sum] using h

end MuteBill

section Refresh
local notation "C" => EvalWeights.ofWeights c
local notation "cfg" => AlgConfig.ofDeployment dep
local notation "basic" => max (c.missed : ℝ) J
local notation "excess" => max (0 : ℝ) ((c.discontinuities : ℝ) - basic)
local notation "P" => refreshSlot cfg kn.speedBound C
omit [DecidableEq H] pop in
private theorem foldr_max (f : Fin R → ℝ) (l : List (Fin R)) :
    let z := l.foldr (fun r b => max (f r) b) 0
    0 ≤ z ∧ ∀ r ∈ l, f r ≤ z := by
  induction l with
  | nil => exact ⟨le_rfl, fun _ h => by cases h⟩
  | cons i l ih =>
    refine ⟨le_max_of_le_right ih.1,fun j hj => ?_⟩
    rcases List.mem_cons.mp hj with h|h
    · subst j; exact le_max_left ..
    exact le_max_of_le_right (ih.2 j h)

omit [DecidableEq H] pop in
theorem refreshSlot_bounds :
    basic ≤ P ∧ ∀ r : Fin R,
      basic + excess * ((refreshCapacity (c.missed : ℝ) c.discontinuities
        ((cfg).outBlock r) : ℝ) / ((cfg).outBlock r : ℝ)) ≤ P := by
  let f := fun i : Fin R => excess * ((refreshCapacity (c.missed : ℝ) c.discontinuities
    ((cfg).outBlock i)) : ℝ) / ((cfg).outBlock i : ℝ)
  have h := foldr_max f (List.finRange R)
  refine ⟨le_add_of_nonneg_right h.1, fun i => add_le_add le_rfl ?_⟩
  rw [← mul_div_assoc]
  exact h.2 i (List.mem_finRange _)

omit [DecidableEq H] pop in
theorem refreshSlot_nonneg : 0 ≤ P :=
  c.missed.coe_nonneg.trans ((le_max_left ..).trans (refreshSlot_bounds dep c (kn := kn)).1)

include hk in
/-- A break excludes both a mute and a speed-change charge at that
slot. Extra skipped frames advance the unplayed cursor. -/
private theorem refresh_sum (K : ℕ) :
    ∑ k ∈ range K, outputBill c false (W) F r k ≤
      c.missed * cursor (F r) K + basic * K +
      excess * ∑ k ∈ range K, (discontinuityAt (F r) k : ℝ) := by
  induction K with
  | zero =>
    simp [cursor,lastPlayed,neverPlayed]
  | succ k ih =>
    have h := outputBill_le dep la c hk p r false k
    have ha : (c.missed : ℝ) ≤ basic := le_max_left ..
    have hj : J ≤ basic := le_max_right ..
    have hd : (c.discontinuities : ℝ) - basic ≤ excess := le_max_right ..
    have hc : slotCost c.missed c.discontinuities
        (billedStep false J (F r (k+2)).isSome) (F r k).isSome (F r (k+1)).isSome ≤
        basic + excess * (discontinuityAt (F r) k : ℝ) := by
      rw [unifiedTightSolution_discontinuityAt_eq_some_none dep la c hk]
      cases hx : F r k <;> cases hy : F r (k+1) <;>
        simp [slotCost,billedStep]
      linarith only [hd,hj,ha]
    rw [sum_range_succ,sum_range_succ,Nat.cast_succ]
    linarith only [ih,h,hc]

variable [Fintype H]

include hk in
private theorem refresh_bill (T : Time) {N : ℕ}
    (hn : ∀ n, (W).source.capture n < T → n < N) :
    let K := speakerSampleCount dep p r T
    ∑ k ∈ range K, outputBill c false (W) F r k ≤
      P * speakerSampleCount dep p r 0 + (2*excess + P * sampleBudget dep T) +
        c.missed * (neverPlayed (F r) N : ℝ) := by
  intro K
  have hs : (K : ℝ) ≤ (speakerSampleCount dep p r 0 : ℝ) + sampleBudget dep T := by
    exact_mod_cast speaker_count_le_budget dep p r T
  have hd := mul_le_mul_of_nonneg_left (breaks_prefix_rate dep la c hk p r K)
    (show 0 ≤ excess from le_max_left ..)
  have hu := mul_le_mul_of_nonneg_right ((refreshSlot_bounds dep c (kn := kn)).2 r)
    (Nat.cast_nonneg (α := ℝ) K)
  have ht := mul_le_mul_of_nonneg_left hs (refreshSlot_nonneg dep c (kn := kn))
  have hc := mul_le_mul_of_nonneg_left (cursor_le dep la c (kn := kn) p r T hn) c.missed.coe_nonneg
  have hsum := refresh_sum dep la c hk p r K
  linarith only [hd,hu,ht,hc,hsum]

def refreshStartup (u : ℝ) : Weights :=
  {c with missed := (refreshSlot cfg u C).toNNReal}

include hk in
theorem refresh_outputs_le (T : Time) {N : ℕ}
    (hn : ∀ n, (W).source.capture n < T → n < N) {q : ℝ} (hq : 0 ≤ q) :
    c.roughness * (W).accruedOutputs (billedRoughness false (W) F) T +
      c.missed * (W).accruedOutputs (fun i k => (missedAt (F i) k : ℝ≥0∞)) T +
      c.discontinuities * (W).accruedOutputs (fun i k => (discontinuityAt (F i) k : ℝ≥0∞)) T ≤
    preCaptureCost dep (refreshStartup dep c kn.speedBound) p +
      (ENNReal.ofReal (2*excess) + ENNReal.ofReal P * sampleBudget dep T) +
      (R : ℝ≥0∞)⁻¹ * ∑ j : Fin R,
        ENNReal.ofReal (c.missed + q) * (neverPlayed (F j) N : ℝ≥0∞) := by
  refine (aggregate_output_price dep la c (kn := kn) p .uniform T N q _ _ 0
    (fun i => ?_)).trans_eq (by rw [zero_mul,add_zero])
  intro K
  rw [zero_mul,add_zero]
  have h := ENNReal.ofReal_le_ofReal (refresh_bill dep la c hk p i T hn)
  have hp := refreshSlot_nonneg dep c (kn := kn)
  have hx : 0 ≤ excess := le_max_left ..
  rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => outputBill_nonneg c i false (W) F k),
    ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_add (by positivity)
    (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)] at h
  simp only [ENNReal.ofReal_mul hp, ENNReal.ofReal_mul c.missed.coe_nonneg, ENNReal.ofReal_natCast,
    outputBill_ofReal dep la c hk p i false, sum_add_distrib,← mul_sum] at h
  simp only [refreshStartup, Real.coe_toNNReal _ hp, OutputCharge.separatesSmooth]
  exact h.trans (add_le_add le_rfl (mul_le_mul_left
    (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hq)) _))

include hk in
omit [Fintype H] in
/-- Keep the exact interruption count until integration. A missed output,
a speed change and a break cannot all be billed on the same slot. -/
theorem start_outputs_le (T : Time) {N : ℕ}
    (hn : ∀ n, (W).source.capture n < T → n < N) {q : ℝ} (hq : 0 ≤ q) :
    c.roughness * (W).accruedOutputs (billedRoughness false (W) F) T +
      c.missed * (W).accruedOutputs (fun i k => (missedAt (F i) k : ℝ≥0∞)) T +
      c.discontinuities * (W).accruedOutputs (fun i k => (discontinuityAt (F i) k : ℝ≥0∞)) T ≤
    preCaptureCost dep {c with missed := (basic).toNNReal} p +
      ENNReal.ofReal basic * sampleBudget dep T +
      (R : ℝ≥0∞)⁻¹ * ∑ j : Fin R,
        ENNReal.ofReal (c.missed + q) * (neverPlayed (F j) N : ℝ≥0∞) +
      ENNReal.ofReal excess *
        (W).accruedOutputs (fun i k => (discontinuityAt (F i) k : ℝ≥0∞)) T := by
  refine aggregate_output_price dep la c (kn := kn) p .uniform T N q _ _ _ (fun i => ?_)
  intro K
  have hp : 0 ≤ basic := c.missed.coe_nonneg.trans (le_max_left ..)
  have hx : 0 ≤ excess := le_max_left ..
  have hs : (K : ℝ) ≤ (speakerSampleCount dep p i 0 : ℝ) + sampleBudget dep T := by
    exact_mod_cast speaker_count_le_budget dep p i T
  have h : ∑ k ∈ range K, outputBill c false (W) F i k ≤
      basic * speakerSampleCount dep p i 0 + basic * sampleBudget dep T +
      (c.missed + q) * (neverPlayed (F i) N : ℝ) +
      excess * ∑ k ∈ range K, (discontinuityAt (F i) k : ℝ) := by
    have hc := mul_le_mul_of_nonneg_left (cursor_le dep la c (kn := kn) p i T hn) c.missed.coe_nonneg
    have hq' := mul_nonneg hq (Nat.cast_nonneg (α := ℝ) (neverPlayed (F i) N))
    linarith only [hc, hq', mul_le_mul_of_nonneg_left hs hp, refresh_sum dep la c hk p i K]
  have he := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => outputBill_nonneg c i false (W) F k),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity)
    (by positivity), ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hx,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => Nat.cast_nonneg _)] at he
  simp only [ENNReal.ofReal_mul hp, ENNReal.ofReal_mul (add_nonneg c.missed.coe_nonneg hq),
    ENNReal.ofReal_natCast, outputBill_ofReal dep la c hk p i false, sum_add_distrib, ← mul_sum] at he
  simp only [Real.coe_toNNReal _ hp, OutputCharge.separatesSmooth]
  exact he

end Refresh

section Delivered

local notation "m" => (c.missed : ℝ)
local notation "fee" q:max => runBreakPrice m c.discontinuities J kn.speedBound q
local notation "lastFee" q:max => terminalFee m J kn.speedBound q

include hk in
private theorem delivered_sum {q : ℝ} (hq : 0 ≤ q) (hc : (1+kn.speedBound)*q ≤ m) (K : ℕ) :
    (∑ k ∈ range K, outputBill c true (W) F r k) + q * crossings (F r) K ≤
      m * cursor (F r) K + m * K + (fee q) *
        (∑ k ∈ range K, (discontinuityAt (F r) k : ℝ)) + (q + lastFee q) := by
  let h := fun k => runDebt m J kn.speedBound q (F r k) (F r (k+1))
  have bounds (k : ℕ) : h k ∈ Set.Icc 0 (q + lastFee q) :=
    runDebt_bounds hq _ _ (fun _ hx => (S).nonneg_of_plays (W) la hx)
  suffices (∑ k ∈ range K, outputBill c true (W) F r k) + q * crossings (F r) K + h 0 ≤
      m * cursor (F r) K + m * K + (fee q) *
        (∑ k ∈ range K, (discontinuityAt (F r) k : ℝ)) + h K by
    exact (le_add_of_nonneg_right (bounds 0).1).trans (this.trans (add_le_add le_rfl (bounds K).2))
  induction K with
  | zero =>
    simp [crossings,cursor,lastPlayed,neverPlayed]
  | succ k ih =>
    have hs := delivered_payment (d := c.discontinuities) (j := J)
      hk.speedBound_lt_one hq hc (F r k) (F r (k+1)) (F r (k+2))
      (fun _ _ => adjacent dep la c hk p r)
    have hd : (discontinuityAt (F r) k : ℝ) =
        if (F r k).isSome ∧ F r (k+1) = none then 1 else 0 := by
      rw [unifiedTightSolution_discontinuityAt_eq_some_none dep la c hk]
      split <;> simp only [Nat.cast_one,Nat.cast_zero]
    rw [← hd] at hs
    unfold crossings at ih ⊢
    rw [sum_range_succ,sum_range_succ,sum_range_succ,Nat.cast_add,Nat.cast_succ]
    unfold h at ih ⊢
    linarith only [ih,hs,outputBill_le dep la c hk p r true k]

variable (kn) in
/-- At the horizon, one terminal step and one unfinished rounded
crossing may still be unpaid. The source drain is also finite. -/
def runBoundary (q : ℝ) : ℝ :=
  q + max 0 (J / 3 + (2+kn.speedBound)*q - m) + creditBoundary dep kn q

include hk in
private theorem delivered_bill (T : Time) {N : ℕ}
    (hn : ∀ n, (W).source.capture n < T → n < N) {q room : ℝ}
    (hq : q ∈ Set.Icc 0 room) (hc : (1+kn.speedBound)*q ≤ m) :
    let K := speakerSampleCount dep p r T
    ∑ k ∈ range K, outputBill c true (W) F r k ≤
      m * speakerSampleCount dep p r 0 + (runBoundary dep c kn q +
        (m - slotDiscount q) * sampleBudget dep T) + (m + room) * (neverPlayed (F r) N : ℝ) +
        (fee q) * ∑ k ∈ range K, (discontinuityAt (F r) k : ℝ) := by
  have ht : (speakerSampleCount dep p r T : ℝ) ≤
      (speakerSampleCount dep p r 0 : ℝ) + sampleBudget dep T := by
    exact_mod_cast speaker_count_le_budget dep p r T
  have h := delivered_sum dep la c hk p r hq.1 hc (speakerSampleCount dep p r T)
  change _ ≤ _ + (q + lastFee q + creditBoundary dep kn q + _) + _ + _
  linarith only [h,credit_le dep la c hk p r T hn hq.1,
    mul_le_mul_of_nonneg_left ht c.missed.coe_nonneg,
    mul_le_mul_of_nonneg_left (cursor_le dep la c (kn := kn) p r T hn) c.missed.coe_nonneg,
    mul_le_mul_of_nonneg_right hq.2 (Nat.cast_nonneg (α := ℝ) (neverPlayed (F r) N))]

include hk in
/-- Keep the delivered-frame discount and the actual break count
together. The larger replacement price on a skipped frame is paid
from the very same frame comparison as for the advance bound. -/
theorem delivered_outputs_le (T : Time) {N : ℕ}
    (hn : ∀ n, (W).source.capture n < T → n < N) {q room : ℝ}
    (hq : q ∈ Set.Icc 0 room) (hc : (1+kn.speedBound)*q ≤ m) :
    c.roughness * (W).accruedOutputs (billedRoughness true (W) F) T +
      c.missed * (W).accruedOutputs (fun i k => (missedAt (F i) k : ℝ≥0∞)) T +
      c.discontinuities * (W).accruedOutputs (fun i k => (discontinuityAt (F i) k : ℝ≥0∞)) T ≤
    preCaptureCost dep c p +
      (ENNReal.ofReal (runBoundary dep c kn q) +
        ENNReal.ofReal (m - slotDiscount q) * sampleBudget dep T) +
      (R : ℝ≥0∞)⁻¹ * ∑ j : Fin R,
        ENNReal.ofReal (m + room) * (neverPlayed (F j) N : ℝ≥0∞) +
      ENNReal.ofReal (fee q) *
        (W).accruedOutputs (fun i k => (discontinuityAt (F i) k : ℝ≥0∞)) T := by
  refine aggregate_output_price dep la c (kn := kn) p .advance T N room c _ _ (fun i => ?_)
  intro K
  have hs : 0 ≤ m - slotDiscount q := sub_nonneg.mpr
    ((slotDiscount_bounds hq.1).2.trans (by linarith only [hc,mul_nonneg hk.speedBound_nonneg hq.1]))
  have hd := ((runBreakPrice_le_iff _ _ _ _ _ (fee q)).mp le_rfl).1
  have hm := add_nonneg c.missed.coe_nonneg (hq.1.trans hq.2)
  have hb : 0 ≤ runBoundary dep c kn q :=
    add_nonneg (add_nonneg hq.1 (le_max_left ..)) (add_nonneg (slotDiscount_bounds hq.1).1
      (mul_nonneg (mul_nonneg hq.1 (div_pos dep.rate_pos (Real.exp_pos _)).le)
        (tightHardLatencyCap_pos dep kn).le))
  have he := ENNReal.ofReal_le_ofReal (delivered_bill dep la c hk p i T hn hq hc)
  rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => outputBill_nonneg c i true (W) F k),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity)
    (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add hb (by positivity), ENNReal.ofReal_mul hd,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => Nat.cast_nonneg _)] at he
  simpa only [ENNReal.ofReal_mul hs, ENNReal.ofReal_mul c.missed.coe_nonneg, ENNReal.ofReal_mul hm,
    ENNReal.ofReal_natCast, outputBill_ofReal dep la c hk p i true, sum_add_distrib, ← mul_sum,
    OutputCharge.separatesSmooth] using he

end Delivered

end Unisono.Solutions.Tight.Bellman
