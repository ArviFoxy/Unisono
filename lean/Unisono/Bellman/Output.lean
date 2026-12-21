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

private def pairPotential (byRuns : Bool) (m d j : ℝ) (x y : Bool) : ℝ :=
  if byRuns then
    let a := runPrice m d j
    if x then (if y then j/3 + d else d + a) else 2*a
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

private theorem pairPotential_bounds (byRuns : Bool) (m d j : ℝ)
    (hm : 0 ≤ m) (hd : 0 ≤ d) (hj : 0 ≤ j) (x y : Bool) :
    0 ≤ pairPotential byRuns m d j x y ∧
      pairPotential byRuns m d j x y ≤ billedBias byRuns m d j := by
  cases byRuns
  · have hb : 0 ≤ playBias m d j := le_max_left _ _
    cases x <;> simp [pairPotential,billedBias,potential,hb]
  · obtain ⟨ha,hb,hc⟩ := runPrice_bounds m d j
    cases x <;> cases y <;> simp only [pairPotential,billedBias,Bool.false_eq_true,
      ite_false,ite_true] <;> constructor <;> linarith only [hm,hd,hj,ha,hb,hc]

private theorem pairPotential_feasible (byRuns : Bool) (m d j : ℝ) (hm : 0 ≤ m)
    (x y z : Bool) :
    slotCost m d (billedStep byRuns j z) x y + pairPotential byRuns m d j y z ≤
      billedPrice byRuns m d j + pairPotential byRuns m d j x y := by
  cases byRuns
  · exact slotPrice_feasible m d j x y
  · obtain ⟨ha,hb,hc⟩ := runPrice_bounds m d j
    cases x <;> cases y <;> cases z <;>
      simp only [slotCost, billedStep, pairPotential, billedPrice, Bool.false_eq_true,
        ite_false, ite_true] <;> linarith only [hm,ha,hb,hc]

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
private theorem step_nonneg (u : ℝ) : 0 ≤ stepPrice dep.rate u (EvalWeights.ofWeights c) := by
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

include hk in
private theorem outputSum_le (K : ℕ) :
    (∑ k ∈ range K, outputBill c byRuns (W) F r k) ≤
      c.missed * cursor (F r) K + slot * (K : ℝ) + initialBias := by
  let h := fun k => pairPotential byRuns c.missed c.discontinuities J
    (F r k).isSome (F r (k+1)).isSome
  have bounds (k : ℕ) : 0 ≤ h k ∧ h k ≤ initialBias :=
    pairPotential_bounds _ _ _ _ c.missed.coe_nonneg c.discontinuities.coe_nonneg
      (step_nonneg dep c _) _ _
  have hn := (bounds K).1
  refine (le_add_of_nonneg_right hn).trans ?_
  clear hn
  induction K with
  | zero =>
    simp only [range_zero,sum_empty,Nat.cast_zero,mul_zero,add_zero,zero_add]
    simp only [cursor, lastPlayed, Option.getD_none, Nat.floor_zero, neverPlayed, range_zero,
      filter_empty,card_empty,Nat.cast_zero,mul_zero,zero_add]
    exact (bounds 0).2
  | succ K ih =>
    have ht : slotCost c.missed c.discontinuities (billedStep byRuns J (F r (K+2)).isSome)
        (F r K).isSome (F r (K+1)).isSome + h (K+1) ≤ slot + h K :=
      pairPotential_feasible _ _ _ _ c.missed.coe_nonneg _ _ _
    rw [sum_range_succ,Nat.cast_succ]
    linarith only [ih,ht,outputBill_le dep la c hk p r byRuns K]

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
    (hn : ∀ n, (W).source.capture n < T → n < N) :
    let K := speakerSampleCount dep p r T
    ((c.roughness : ℝ≥0∞) * ∑ k ∈ range K, billedRoughness byRuns (W) F r k) +
      (c.missed * ∑ k ∈ range K, (missedAt (F r) k : ℝ≥0∞)) +
      (c.discontinuities * ∑ k ∈ range K, (discontinuityAt (F r) k : ℝ≥0∞)) ≤
    ENNReal.ofReal A * speakerSampleCount dep p r 0 +
      (ENNReal.ofReal initialBias + ENNReal.ofReal slot * sampleBudget dep T) +
      c.missed * (neverPlayed (F r) N : ℝ≥0∞) := by
  intro K
  have ha := outputPrice_nonneg dep c kn.speedBound
  have hs : 0 ≤ slot := c.missed.coe_nonneg.trans (missed_le_billedPrice ..)
  have hb : 0 ≤ initialBias := by
    have h := pairPotential_bounds byRuns _ _ _ c.missed.coe_nonneg
      c.discontinuities.coe_nonneg (step_nonneg dep c kn.speedBound) false false
    exact h.1.trans h.2
  have hu : (∑ k ∈ range K, outputBill c byRuns (W) F r k) ≤
      A * (speakerSampleCount dep p r 0 : ℝ) + (initialBias + slot * sampleBudget dep T) +
        c.missed * (neverPlayed (F r) N : ℝ) := by
    refine (outputSum_le dep la c hk p r byRuns K).trans ?_
    have ht : (K : ℝ) ≤ (speakerSampleCount dep p r 0 : ℝ) + sampleBudget dep T := by
      exact_mod_cast count_le dep p r T
    linarith only [mul_le_mul_of_nonneg_left (cursor_le dep la c (kn := kn) p r T hn) c.missed.coe_nonneg,
      mul_le_mul_of_nonneg_left ht hs, mul_le_mul_of_nonneg_right
        (show slot ≤ A from billedPrice_le _ _ _ _ c.missed.coe_nonneg)
        (Nat.cast_nonneg (α := ℝ) (speakerSampleCount dep p r 0))]
  have h := ENNReal.ofReal_le_ofReal hu
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => outputBill_nonneg c r byRuns (W) F i),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add hb (by positivity)] at h
  simp only [ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hs, ENNReal.ofReal_mul c.missed.coe_nonneg,
    ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_natCast] at h
  simp only [outputBill_ofReal dep la c hk p r byRuns, sum_add_distrib,← mul_sum] at h
  exact h

/-- Price each pre-capture sample at the same uniform slot price.
The initial random clock offset then contributes one integrable term. -/
def startupWeights (u : ℝ) : Weights :=
  { c with missed := ⟨outputPrice dep.rate u (EvalWeights.ofWeights c), outputPrice_nonneg dep c u⟩ }

include hk in
/-- The two output comparisons use the same cursor and charge the same
skips. Only the uninterrupted triples can leave this bill. -/
theorem billed_outputs_with_skips_le (T : Time) {N : ℕ}
    (hn : ∀ n, (W).source.capture n < T → n < N) :
    c.roughness * (W).accruedOutputs (billedRoughness byRuns (W) F) T +
      c.missed * (W).accruedOutputs (fun i k => (missedAt (F i) k : ℝ≥0∞)) T +
      c.discontinuities * (W).accruedOutputs (fun i k => (discontinuityAt (F i) k : ℝ≥0∞)) T ≤
    preCaptureCost dep (startupWeights dep c kn.speedBound) p +
      (ENNReal.ofReal initialBias + ENNReal.ofReal slot * sampleBudget dep T) +
      (R : ℝ≥0∞)⁻¹ * ∑ j : Fin R, c.missed * (neverPlayed (F j) N : ℝ≥0∞) := by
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
  refine (mul_le_mul_right (sum_le_sum fun i _ => speaker_bill_le dep la c hk p i byRuns T hn) _).trans ?_
  rw [sum_add_distrib,mul_add]
  refine add_le_add ?_ le_rfl
  rw [sum_add_distrib,mul_add,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_assoc,← mul_sum]
  exact add_le_add le_rfl ((mul_le_mul_left (ENNReal.inv_mul_le_one _) _).trans (one_mul _).le)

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
