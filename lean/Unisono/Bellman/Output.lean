-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Kernel
public import Unisono.Bellman.Settlement
import Unisono.Solutions.Adaptive.UnifiedTightCausal
import Unisono.Solutions.Adaptive.UnifiedRoughnessBound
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
potential. Source frames skipped on resumption are paid separately.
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

private def cursor (f : ℕ → Option ℝ) (k : ℕ) := (lastPlayed f k).getD 0

/-- Only the forward distance since the last played position can be
charged on a resumption. The first play does not incur a skip. -/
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
    simpa [missedAt,hy,he] using hn k y hy
  | some x =>
    obtain ⟨ht,h⟩ := lastPlayed_some hx
    have hxy := hm (by omega) h hy
    have hz : ⌊1 - (y-x)⌋.toNat = 0 := by
      apply Int.toNat_eq_zero.mpr
      have hlt : ⌊1 - (y-x)⌋ < 1 := Int.floor_lt.mpr (by norm_num; linarith)
      omega
    have hle : (⌊y-x-1⌋ - (trailing f k : ℤ)).toNat ≤ ⌊y-x⌋₊ := by
      rw [← Int.floor_toNat]
      exact Int.toNat_le_toNat ((sub_le_self _ (by positivity)).trans
        (Int.floor_mono (sub_le_self _ zero_le_one)))
    rw [missedAt_of_lastPlayed hy hx,hz,add_zero]
    exact le_sub_iff_add_le.mp ((Nat.cast_le.mpr hle).trans (Nat.floor_le (sub_nonneg.mpr hxy.le)))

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

private def outputBill (w : World H R) (f : Fin R → ℕ → Option ℝ) (r : Fin R) (k : ℕ) : ℝ :=
  c.roughness * (w.roughnessCost f r k).toReal + c.missed * (missedAt (f r) k : ℝ) +
    c.discontinuities * (discontinuityAt (f r) k : ℝ)

include hk in
private theorem outputBill_le (k : ℕ) :
    outputBill c (W) F r k + c.missed * cursor (F r) k ≤
      slotCost c.missed c.discontinuities J ((F r k).isSome) ((F r (k+1)).isSome) +
        c.missed * cursor (F r) (k+1) := by
  have mono : ∀ ⦃i k x y⦄, i < k → F r i = some x → F r k = some y → x < y :=
    fun {_ _ _ _} => unifiedTightSolution_plays_strictMono dep la c kn hk.speedBound_nonneg
      hk.speedBound_lt_one (W) la r
  have zero (h : ¬ PlaysContinuously (F r) k) := (W).roughnessCost_eq_zero_of_break h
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
      have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top (rough_le dep la c hk p r k)
      rw [ENNReal.toReal_ofReal (unifiedJumpRoughCap_nonneg dep _)] at hr
      simp [discontinuityAt,hc,slotCost,stepPrice_real]
      linarith only [hs,mul_le_mul_of_nonneg_left hr c.roughness.coe_nonneg]

include hk in
private theorem outputSum_le (K : ℕ) :
    (∑ k ∈ range K, outputBill c (W) F r k) ≤
      c.missed * cursor (F r) K + A * (K : ℝ) + B := by
  let h := fun k => potential c.missed c.discontinuities J (F r k).isSome
  have hb : 0 ≤ B := le_max_left _ _
  have hn : 0 ≤ h K := by unfold h potential; split <;> first | exact hb | exact le_rfl
  refine (le_add_of_nonneg_right hn).trans ?_
  clear hn
  induction K with
  | zero =>
    simp only [range_zero,sum_empty,Nat.cast_zero,mul_zero,add_zero,zero_add]
    change h 0 ≤ (c.missed : ℝ) * 0 + B
    rw [mul_zero,zero_add]
    unfold h potential
    split
    · exact le_rfl
    · exact hb
  | succ K ih =>
    have ht : slotCost c.missed c.discontinuities J (F r K).isSome (F r (K+1)).isSome +
        h (K+1) ≤ A + h K := slotPrice_feasible _ _ _ _ _
    rw [sum_range_succ,Nat.cast_succ]
    linarith only [ih,ht,outputBill_le dep la c hk p r K]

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

private theorem cursor_le (T : Time) :
    cursor (F r) (speakerSampleCount dep p r T) ≤ (sampleBudget dep T : ℝ) := by
  unfold cursor
  cases hx : lastPlayed (F r) (speakerSampleCount dep p r T) with
  | none => exact Nat.cast_nonneg _
  | some x =>
    obtain ⟨ht,hx'⟩ := lastPlayed_some hx
    have hc := (codedSolution_plays_capture_lt_out (S) (W) la r _ hx').2
    have ho := not_le.mp (Nat.find_min (exists_out_ge dep p r T)
      (show speakerSampleCount dep p r T - 1 - trailing (F r) (speakerSampleCount dep p r T)
        < speakerSampleCount dep p r T by omega))
    have hn := unifiedWorld_capture_lt_bound dep p (hc.trans ho)
    rw [Int.floor_toNat] at hn
    have hfloor : ⌊x⌋₊ < sampleBudget dep T := Nat.cast_lt.mp (hn.trans_le (Nat.le_ceil _))
    exact (Nat.lt_floor_add_one x).le.trans (by exact_mod_cast Nat.succ_le_of_lt hfloor)

omit [DecidableEq H] pop in
theorem outputPrice_nonneg (u : ℝ) : 0 ≤ outputPrice dep.rate u (EvalWeights.ofWeights c) :=
  c.missed.coe_nonneg.trans (slotPrice_bounds _ _ _).1

omit [DecidableEq H] pop in
private theorem outputBill_nonneg (w : World H R) (f : Fin R → ℕ → Option ℝ) (k : ℕ) :
    0 ≤ outputBill c w f r k := by
  unfold outputBill
  positivity

include hk in
private theorem outputBill_ofReal (k : ℕ) :
    ENNReal.ofReal (outputBill c (W) F r k) =
      c.roughness * (W).roughnessCost F r k + c.missed * (missedAt (F r) k : ℝ≥0∞) +
        c.discontinuities * (discontinuityAt (F r) k : ℝ≥0∞) := by
  unfold outputBill
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  simp only [ENNReal.ofReal_mul (NNReal.coe_nonneg _),ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_natCast,ENNReal.ofReal_toReal
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (rough_le dep la c hk p r k))]

include hk in
private theorem speaker_bill_le (T : Time) :
    let K := speakerSampleCount dep p r T
    ((c.roughness : ℝ≥0∞) * ∑ k ∈ range K, (W).roughnessCost F r k) +
      (c.missed * ∑ k ∈ range K, (missedAt (F r) k : ℝ≥0∞)) +
      (c.discontinuities * ∑ k ∈ range K, (discontinuityAt (F r) k : ℝ≥0∞)) ≤
    ENNReal.ofReal A * speakerSampleCount dep p r 0 +
      (ENNReal.ofReal B + ENNReal.ofReal (c.missed + A) * sampleBudget dep T) := by
  intro K
  have ha := outputPrice_nonneg dep c kn.speedBound
  have hb : 0 ≤ B := le_max_left _ _
  have hu : (∑ k ∈ range K, outputBill c (W) F r k) ≤
      A * (speakerSampleCount dep p r 0 : ℝ) + (B + (c.missed + A) * sampleBudget dep T) := by
    refine (outputSum_le dep la c hk p r K).trans ?_
    have ht : (K : ℝ) ≤ (speakerSampleCount dep p r 0 : ℝ) + sampleBudget dep T := by
      exact_mod_cast count_le dep p r T
    linarith only [mul_le_mul_of_nonneg_left (cursor_le dep la c (kn := kn) p r T) c.missed.coe_nonneg,
      mul_le_mul_of_nonneg_left ht ha]
  have h := ENNReal.ofReal_le_ofReal hu
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => outputBill_nonneg c r (W) F i),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add hb (by positivity),
    ENNReal.ofReal_mul ha, ENNReal.ofReal_mul (add_nonneg c.missed.coe_nonneg ha),
    ENNReal.ofReal_natCast,ENNReal.ofReal_natCast] at h
  simp only [outputBill_ofReal dep la c hk p r, sum_add_distrib,← mul_sum] at h
  exact h

/-- Price each pre-capture sample at the same uniform slot price.
The initial random clock offset then contributes one integrable term. -/
def startupWeights (u : ℝ) : Weights :=
  { c with missed := ⟨outputPrice dep.rate u (EvalWeights.ofWeights c), outputPrice_nonneg dep c u⟩ }

include hk in
theorem outputs_le (T : Time) :
    c.roughness * (W).accruedOutputs ((W).roughnessCost F) T +
      c.missed * (W).accruedOutputs (fun i k => (missedAt (F i) k : ℝ≥0∞)) T +
      c.discontinuities * (W).accruedOutputs (fun i k => (discontinuityAt (F i) k : ℝ≥0∞)) T ≤
    preCaptureCost dep (startupWeights dep c kn.speedBound) p +
      (ENNReal.ofReal B + ENNReal.ofReal (c.missed + A) * sampleBudget dep T) := by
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
  refine (mul_le_mul_right (sum_le_sum fun i _ => speaker_bill_le dep la c hk p i T) _).trans ?_
  rw [sum_add_distrib,mul_add,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_assoc,← mul_sum]
  exact add_le_add le_rfl ((mul_le_mul_left (ENNReal.inv_mul_le_one _) _).trans (one_mul _).le)

end Unisono.Solutions.Tight.Bellman
