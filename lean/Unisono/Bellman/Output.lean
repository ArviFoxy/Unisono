-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Kernel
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
potential. A second comparison uses pairs of adjacent samples to charge
only interrupted runs. Both pay separately for source frames skipped on
resumption.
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
private theorem outputBill_le (k : ℕ) :
    outputBill c byRuns (W) F r k + c.missed * cursor (F r) k ≤
      slotCost c.missed c.discontinuities (billedStep byRuns J (F r (k+2)).isSome)
        (F r k).isSome (F r (k+1)).isSome +
        c.missed * cursor (F r) (k+1) := by
  have mono : ∀ ⦃i k x y⦄, i < k → F r i = some x → F r k = some y → x < y :=
    fun {_ _ _ _} => unifiedTightSolution_plays_strictMono dep la c kn hk.speedBound_nonneg
      hk.speedBound_lt_one (W) la r
  have zero (h : ¬ PlaysContinuously (F r) k) : billedRoughness byRuns (W) F r k = 0 :=
    nonpos_iff_eq_zero.mp ((billed_le r byRuns (W) F k).trans_eq ((W).roughnessCost_eq_zero_of_break h))
  unfold outputBill
  cases hx : F r k with
  | none =>
    have hb : ¬ PlaysContinuously (F r) k := by simp [PlaysContinuously,hx]
    simp [zero hb,discontinuityAt,hx,Spec.missedAt_of_none hx,slotCost,cursor,
      lastPlayed_succ_none hx]
  | some x =>
    have hs := mul_le_mul_of_nonneg_left
      (skip_le (fun _ _ h => (S).nonneg_of_plays (W) la h) mono hx) c.missed.coe_nonneg
    cases hy : F r (k+1) with
    | none =>
      have hb : ¬ PlaysContinuously (F r) k := by simp [PlaysContinuously,hy]
      simp [zero hb,discontinuityAt,hx,hb,slotCost]
      linarith only [hs]
    | some y =>
      have hu := (abs_le.mp (unifiedTightSolution_adj_step dep la c kn
        hk.speedBound_nonneg (W) la r hx hy)).2
      have hc : PlaysContinuously (F r) k :=
        ⟨x,y,hx,hy,mono k.lt_succ_self hx hy,by linarith only [hu,hk.speedBound_lt_one]⟩
      have hr := billed_step_le dep la c hk p r byRuns k hx hy
      simp [discontinuityAt,hc,slotCost]
      linarith only [hs,hr]

local notation "limit" => crossingCredit byRuns (c.missed : ℝ) c.discontinuities J

include hk in
private theorem outputSum_le {q : ℝ} (hq : q ∈ Set.Icc 0 limit) (K : ℕ) :
    (∑ k ∈ range K, outputBill c byRuns (W) F r k) + 2*q * continuousBefore (F r) K ≤
      c.missed * cursor (F r) K + slot * (K : ℝ) + initialBias := by
  let h := fun k => creditPotential byRuns c.missed c.discontinuities J q
    (F r k).isSome (F r (k+1)).isSome
  have bounds (k : ℕ) : 0 ≤ h k ∧ h k ≤ initialBias :=
    creditPotential_bounds _ _ _ _ _ c.missed.coe_nonneg c.discontinuities.coe_nonneg
      (step_nonneg dep c _) hq _ _
  refine (le_add_of_nonneg_right (bounds K).1).trans ?_
  induction K with
  | zero =>
    simp only [continuousBefore,range_zero,sum_empty,filter_empty,card_empty,Nat.cast_zero,
      mul_zero,add_zero,zero_add,cursor,lastPlayed,Option.getD_none,Nat.floor_zero,neverPlayed]
    exact (bounds 0).2
  | succ K ih =>
    let cost := fun j => slotCost c.missed c.discontinuities j
      (F r K).isSome (F r (K+1)).isSome
    let j := billedStep byRuns J (F r (K+2)).isSome
    have ht : cost (j+2*q) + h (K+1) ≤ slot + h K :=
      creditPotential_feasible _ c.missed.coe_nonneg hq.2 _ _ _
    have hs : outputBill c byRuns (W) F r K + c.missed * cursor (F r) K ≤
        cost j + c.missed * cursor (F r) (K+1) := outputBill_le dep la c hk p r byRuns K
    rw [sum_range_succ,Nat.cast_succ]
    by_cases hc : PlaysContinuously (F r) K
    · rw [continuousBefore_succ_of hc, Nat.cast_succ]
      obtain ⟨_,_,hx,hy,_⟩ := hc
      have he : cost (j+2*q) = cost j + 2*q := by simp [cost, slotCost, hx, hy]
      linarith only [ih,ht,hs,he]
    rw [continuousBefore_succ_of_not hc]
    have he : cost j ≤ cost (j+2*q) := by
      unfold cost slotCost
      split_ifs <;> first | exact le_rfl | exact le_add_of_nonneg_right (by have := hq.1; positivity)
    linarith only [ih,ht,hs,he]

/-- Common deterministic horizon for source frames and for output
samples after source time zero. -/
def sampleBudget (T : Time) : ℕ := ⌈dep.rate * Real.exp maxClockLogRate * T⌉₊

private theorem count_le (T : Time) :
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
    (h : ∀ i < n, ∀ k, Covers f k i → k < K) :
    n ≤ neverPlayed f N + 2 * continuousBefore f K := by
  let steps := (range K).filter (PlaysContinuously f)
  let skipped := (range N).filter fun i => ¬ PlaysFrame f i
  let frames (k : ℕ) : Finset ℕ := {⌈(f k).getD 0⌉₊, ⌈(f k).getD 0⌉₊+1}
  have hsub : range n ⊆ skipped ∪ steps.biUnion frames := by
    intro i hi
    have hin := mem_range.mp hi
    by_cases hp : PlaysFrame f i
    · obtain ⟨k,hk⟩ := hp
      have hk' := h i hin k hk
      obtain ⟨x,y,hx,hy,hxy,hu,hl,hh⟩ := hk
      refine mem_union_right _ (mem_biUnion.mpr ⟨k,mem_filter.mpr
        ⟨mem_range.mpr hk', x,y,hx,hy,hxy,hu⟩,?_⟩)
      have hlo : ⌈x⌉₊ ≤ i := Nat.ceil_le.mpr hl
      have hhi : i < ⌈x⌉₊+2 := by
        apply (Nat.cast_lt (α := ℝ)).mp
        push_cast
        linarith only [hh,hu,Nat.le_ceil x]
      simp only [frames,hx,Option.getD_some,mem_insert,mem_singleton]
      omega
    exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (hin.trans_le hn),hp⟩)
  rw [mul_comm]
  exact (card_range n).symm.le.trans ((card_le_card hsub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left
      (card_biUnion_le_card_mul steps frames 2 fun _ _ => card_le_two) _)))

local notation "slow" => dep.rate / Real.exp maxClockLogRate
local notation "drain" => tightHardLatencyCap dep kn

include hk in
/-- All sufficiently old source frames are either never played or
already assigned to a continuous output step. The last drain interval
is left out, including any step that might first play after T. -/
private theorem old_frames_le (T : Time) {N : ℕ}
    (hn : ∀ n, (W).source.capture n < T → n < N) :
    slow * (T - drain) ≤ (neverPlayed (F r) N : ℝ) +
      2 * continuousBefore (F r) (speakerSampleCount dep p r T) := by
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
    exact ht.not_ge (hu.trans (((W).speaker r).out_strictMono.monotone h)))
  exact_mod_cast hc

omit pop in
theorem slotDiscount_bounds {q : ℝ} (hq : 0 ≤ q) :
    slotDiscount q ∈ Set.Icc 0 q := by
  change q / Real.exp maxClockLogRateK / Real.exp maxClockLogRateK ∈ Set.Icc 0 q
  rw [maxClockLogRateK_eq]
  have he := Real.one_le_exp (show 0 ≤ maxClockLogRate by unfold maxClockLogRate; norm_num)
  exact ⟨by positivity, (div_le_self (by positivity) he).trans (div_le_self hq he)⟩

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
      q * (neverPlayed (F r) N : ℝ) + 2*q * continuousBefore (F r) (speakerSampleCount dep p r T) := by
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

include hk in
private theorem speaker_bill_le (T : Time) {N : ℕ}
    (hn : ∀ n, (W).source.capture n < T → n < N) {q : ℝ} (hq : q ∈ Set.Icc 0 limit) :
    let K := speakerSampleCount dep p r T
    ((c.roughness : ℝ≥0∞) * ∑ k ∈ range K, billedRoughness byRuns (W) F r k) +
      (c.missed * ∑ k ∈ range K, (missedAt (F r) k : ℝ≥0∞)) +
      (c.discontinuities * ∑ k ∈ range K, (discontinuityAt (F r) k : ℝ≥0∞)) ≤
    ENNReal.ofReal A * speakerSampleCount dep p r 0 +
      (ENNReal.ofReal (initialBias + creditBoundary dep kn q) +
        ENNReal.ofReal (slot - slotDiscount q) * sampleBudget dep T) +
      ENNReal.ofReal (c.missed + q) * (neverPlayed (F r) N : ℝ≥0∞) := by
  intro K
  have ha := outputPrice_nonneg dep c kn.speedBound
  have hs : 0 ≤ slot := c.missed.coe_nonneg.trans (missed_le_billedPrice ..)
  have hd := (slotDiscount_bounds hq.1).1
  have hq' := hq.1
  have hm := add_nonneg c.missed.coe_nonneg hq'
  have hv := sub_nonneg.mpr (slotDiscount_le_price byRuns c.missed.coe_nonneg
    (step_nonneg dep c kn.speedBound) hq)
  have hb : 0 ≤ initialBias + creditBoundary dep kn q := by
    have h := creditPotential_bounds byRuns _ _ _ _ c.missed.coe_nonneg
      c.discontinuities.coe_nonneg (step_nonneg dep c kn.speedBound) hq false false
    refine add_nonneg (h.1.trans h.2) ?_
    exact add_nonneg hd (mul_nonneg (mul_nonneg hq' (div_pos dep.rate_pos (Real.exp_pos _)).le)
      (tightHardLatencyCap_pos dep kn).le)
  have hu : (∑ k ∈ range K, outputBill c byRuns (W) F r k) ≤
      A * (speakerSampleCount dep p r 0 : ℝ) + (initialBias + creditBoundary dep kn q +
        (slot - slotDiscount q) * sampleBudget dep T) +
        (c.missed + q) * (neverPlayed (F r) N : ℝ) := by
    have ho := outputSum_le dep la c hk p r byRuns hq K
    have hc := credit_le dep la c hk p r T hn hq.1
    have ht : (K : ℝ) ≤ (speakerSampleCount dep p r 0 : ℝ) + sampleBudget dep T := by
      exact_mod_cast count_le dep p r T
    dsimp only [K] at ho ht ⊢
    linarith only [ho, hc, mul_le_mul_of_nonneg_left (cursor_le dep la c (kn := kn) p r T hn) c.missed.coe_nonneg,
      mul_le_mul_of_nonneg_left ht hs, mul_le_mul_of_nonneg_right
        (show slot ≤ A from billedPrice_le _ _ _ _ c.missed.coe_nonneg)
        (Nat.cast_nonneg (α := ℝ) (speakerSampleCount dep p r 0))]
  have h := ENNReal.ofReal_le_ofReal hu
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => outputBill_nonneg c r byRuns (W) F i),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add hb (by positivity)] at h
  simp only [ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hv, ENNReal.ofReal_mul hm,
    ENNReal.ofReal_natCast] at h
  simp only [outputBill_ofReal dep la c hk p r byRuns, sum_add_distrib,← mul_sum] at h
  exact h

/-- Price each pre-capture sample at the same uniform slot price.
The initial random clock offset then contributes one integrable term. -/
def startupWeights (u : ℝ) : Weights :=
  { c with missed := ⟨outputPrice dep.rate u (EvalWeights.ofWeights c), outputPrice_nonneg dep c u⟩ }

include hk in
/-- Discount every settled frame at the slow capture rate. Repay
the discount on each skipped frame before taking the speaker mean. -/
theorem billed_outputs_with_credit_le (T : Time) {N : ℕ}
    (hn : ∀ n, (W).source.capture n < T → n < N) {q : ℝ} (hq : q ∈ Set.Icc 0 limit) :
    c.roughness * (W).accruedOutputs (billedRoughness byRuns (W) F) T +
      c.missed * (W).accruedOutputs (fun i k => (missedAt (F i) k : ℝ≥0∞)) T +
      c.discontinuities * (W).accruedOutputs (fun i k => (discontinuityAt (F i) k : ℝ≥0∞)) T ≤
    preCaptureCost dep (startupWeights dep c kn.speedBound) p +
      (ENNReal.ofReal (initialBias + creditBoundary dep kn q) +
        ENNReal.ofReal (slot - slotDiscount q) * sampleBudget dep T) +
      (R : ℝ≥0∞)⁻¹ * ∑ j : Fin R,
        ENNReal.ofReal (c.missed + q) * (neverPlayed (F j) N : ℝ≥0∞) := by
  have ho := exists_out_ge dep p
  unfold preCaptureCost
  simp only [World.accruedOutputs_eq_sum _ _ (fun i => ho i T),
    World.accruedOutputs_eq_sum _ _ (fun i => ho i 0),sum_const,card_range,nsmul_eq_mul,mul_one]
  rw [mul_left_comm (c.roughness : ℝ≥0∞),mul_left_comm (c.missed : ℝ≥0∞),
    mul_left_comm (c.discontinuities : ℝ≥0∞),← mul_add,← mul_add,
    mul_left_comm ((startupWeights dep c kn.speedBound).missed : ℝ≥0∞)]
  rw [mul_sum _ _ (c.roughness : ℝ≥0∞),mul_sum _ _ (c.missed : ℝ≥0∞),
    mul_sum _ _ (c.discontinuities : ℝ≥0∞),← sum_add_distrib,← sum_add_distrib]
  have he : ((startupWeights dep c kn.speedBound).missed : ℝ≥0∞) = ENNReal.ofReal A :=
    ENNReal.ofReal_coe_nnreal.symm
  rw [he]
  refine (mul_le_mul_right (sum_le_sum fun i _ => speaker_bill_le dep la c hk p i byRuns T hn hq) _).trans ?_
  rw [sum_add_distrib,mul_add]
  refine add_le_add ?_ le_rfl
  rw [sum_add_distrib,mul_add,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_assoc,← mul_sum]
  exact add_le_add le_rfl ((mul_le_mul_left (ENNReal.inv_mul_le_one _) _).trans (one_mul _).le)

include hk in
theorem billed_outputs_with_skips_le (T : Time) {N : ℕ}
    (hn : ∀ n, (W).source.capture n < T → n < N) :
    c.roughness * (W).accruedOutputs (billedRoughness byRuns (W) F) T +
      c.missed * (W).accruedOutputs (fun i k => (missedAt (F i) k : ℝ≥0∞)) T +
      c.discontinuities * (W).accruedOutputs (fun i k => (discontinuityAt (F i) k : ℝ≥0∞)) T ≤
    preCaptureCost dep (startupWeights dep c kn.speedBound) p +
      (ENNReal.ofReal initialBias + ENNReal.ofReal slot * sampleBudget dep T) +
      (R : ℝ≥0∞)⁻¹ * ∑ j : Fin R, c.missed * (neverPlayed (F j) N : ℝ≥0∞) := by
  have h := billed_outputs_with_credit_le dep la c hk p byRuns T hn
    (show (0 : ℝ) ∈ Set.Icc 0 limit from ⟨le_rfl, crossingCredit_nonneg ..⟩)
  have hz : slotDiscount (0 : ℝ) = 0 := by
    change (0 : ℝ) / Real.exp maxClockLogRateK / Real.exp maxClockLogRateK = 0
    rw [zero_div, zero_div]
  simpa only [creditBoundary, hz, zero_mul, add_zero, sub_zero, ENNReal.ofReal_coe_nnreal] using h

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

end Unisono.Solutions.Tight.Bellman
