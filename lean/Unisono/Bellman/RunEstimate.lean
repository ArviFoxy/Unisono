-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.DeliveryEstimate
public import Unisono.Bellman.Refill
import Unisono.Solutions.Adaptive.UnifiedTightMeasurable

/-!
# Price a timer decision with consecutive receipts

A single probability of a late packet cannot distinguish one outage from
many isolated misses. Use the realized order of receipts on the issued
trajectory to evaluate the two deadlines, then condition their signed
difference on the retained sender state. The alternative can change
subsequent actions. Its actual continuation is priced separately.
-/
@[expose] public noncomputable section

namespace Unisono.Solutions.Tight.Bellman.Timer.Receipts

open MeasureTheory Filter Finset Selection
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel Unisono.Spec.Streaming.RunMeasurable
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.UnifiedTightWindowKernel

set_option linter.concreteInstances false

section Ordered
variable {m d : ℝ} (a : ℕ → Bool)

private theorem scan_succ (m d : ℝ) (n : ℕ) :
    receiptScan m d a (n+1) =
      let r := receiptScan m d a n
      let z := gapAdvance m d (a n) r.2
      (r.1 + z.1, z.2) := by
  rw [receiptScan,List.range_succ,List.foldl_append]
  rfl

private theorem scan_eq (m d : ℝ) (n : ℕ) :
    receiptScan m d a n = (Gap.orderedCost m d a n, Gap.credit m d a n) := by
  induction n with
  | zero => simp only [Gap.orderedCost,range_zero,sum_empty,Gap.credit]; rfl
  | succ n ih =>
    rw [scan_succ,ih]
    simp only [Gap.orderedCost,sum_range_succ,Gap.credit,Gap.settlement]

/-- The executable forward scan attains the full-information binary
play/mute floor on the given deadlines, including interruption costs. -/
theorem scan_least (hm : 0 ≤ m) (hd : 0 ≤ d) (n : ℕ) :
    IsLeast (Gap.paid m d n '' {x | Gap.feasible a n x}) (receiptScan m d a n).1 := by
  rw [scan_eq,Gap.orderedCost_eq hm hd]
  exact Gap.isLeast a n hm hd

/-- Either the remaining run is worth surrendering or it is worth
paying to keep playing. The boundary debits the smaller of these two. -/
theorem cut_price (hm : 0 ≤ m) (hd : 0 ≤ d) {n N : ℕ} (hn : n ≤ N) :
    Gap.optimum m d a N = (receiptScan m d a n).1 + (Gap.scan m d a n (N-n)).1 +
      min (receiptScan m d a n).2 (Gap.premium m d a N n) := by
  rw [scan_eq]
  induction n with
  | zero =>
    simp only [Gap.credit,Gap.orderedCost,range_zero,sum_empty,zero_add,
      min_eq_left (Gap.premium_mem a N hm hd 0).1,add_zero,Nat.sub_zero,Gap.optimum]
  | succ n ih =>
    have h : N-n = N-(n+1)+1 := by omega
    have he := Gap.advance_balance (m := m) (a n) (Gap.credit_mem hm hd a n)
      (Gap.premium_mem a N hm hd (n+1))
    rw [ih (by omega)]
    simp only [Gap.orderedCost,sum_range_succ,Gap.settlement,Gap.premium,h,Gap.scan,
      Gap.credit] at he ⊢
    linarith only [he]

/-- The part of the full bill assigned to the prefix when the suffix
can react. This is the value added to an initially muted suffix. -/
def prefixPrice (m d : ℝ) (N n : ℕ) : ℝ :=
  Gap.optimum m d a N - (Gap.scan m d a n (N-n)).1

theorem boundary (hm : 0 ≤ m) (hd : 0 ≤ d) {n N : ℕ} (hn : n ≤ N) :
    prefixPrice a m d N n - (receiptScan m d a n).1 ∈ Set.Icc 0 d := by
  have hc := Gap.credit_mem hm hd a n
  have hp := Gap.premium_mem a N hm hd n
  rw [prefixPrice,cut_price a hm hd hn,add_right_comm,add_sub_cancel_right,add_sub_cancel_left,
    scan_eq]
  exact ⟨le_min hc.1 hp.1,(min_le_right ..).trans hp.2⟩

/-- Both errors lie in the same interval, so the difference pays at
most one break divided by the number of blocks. Miss prices can differ
because the deadlines earn different tracking and latency credits. -/
theorem comparison_boundary (b : ℕ → Bool) {m' : ℝ} (hm : 0 ≤ m) (hm' : 0 ≤ m')
    (hd : 0 ≤ d) {n N : ℕ} (hn : n ≤ N) :
    |(prefixPrice a m d N n - prefixPrice b m' d N n) / (max 1 n : ℕ) -
      ((receiptScan m d a n).1 - (receiptScan m' d b n).1) / (max 1 n : ℕ)| ≤
      d / (max 1 n : ℕ) := by
  obtain ⟨ha,hA⟩ := boundary a hm hd hn
  obtain ⟨hb,hB⟩ := boundary b hm' hd hn
  rw [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ ↑(max 1 n))]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact abs_le.mpr ⟨by linarith only [ha,hB],by linarith only [hb,hA]⟩

private def quiet (a : ℕ → Bool) (n : ℕ) := n == 0 || a (n-1)

private theorem counts_succ (n : ℕ) :
    runCounts a (n+1) =
      let x := runCounts a n
      if a n then (x.1 + 1, if quiet a n then x.2 else x.2 + 1) else x := by
  rw [runCounts,List.range_succ,List.foldl_append]
  rfl

/-- Each completed available run costs at least the smaller of a
miss and a stop. It cannot cost more than a stop. The open run still
has its unused credit and is excluded from the count of stops. -/
private theorem run_bounds (hm : 0 ≤ m) (hd : 0 ≤ d) (n : ℕ) :
    let z := runCounts a n
    let w := receiptScan m d a n
    z.1 + z.2 + (if quiet a n then 0 else 1) ≤ n ∧
    (if quiet a n then w.2 = 0 else min m d ≤ w.2) ∧ w.2 ≤ d ∧
    w.1 ∈ Set.Icc (z.1*m + z.2*min m d) (z.1*m + z.2*d) ∧
    w.1 + w.2 ≤ n*m := by
  induction n with
  | zero =>
    change 0 ≤ (0 : ℕ) ∧ (0 : ℝ) = 0 ∧ 0 ≤ d ∧
      (0 : ℝ) ∈ Set.Icc ((↑(0 : ℕ) : ℝ)*m + ↑(0 : ℕ)*min m d)
        ((↑(0 : ℕ) : ℝ)*m + ↑(0 : ℕ)*d) ∧ 0 + 0 ≤ ↑(0 : ℕ)*m
    simp only [Nat.cast_zero,zero_mul,add_zero,Set.mem_Icc,le_refl,and_self,hd]
  | succ n ih =>
    obtain ⟨hc,hv,hd',⟨hl,hu⟩,hp⟩ := ih
    have hz : 0 ≤ (receiptScan m d a n).2 := by
      rw [scan_eq]
      exact (Gap.credit_mem hm hd a n).1
    have hq : quiet a (n+1) = a n := by simp [quiet]
    rw [counts_succ,scan_succ]
    cases ha : a n with
    | false =>
      simp only [hq,ha,Bool.false_eq_true,↓reduceIte,Nat.cast_add,Nat.cast_one,Set.mem_Icc]
      change _ ∧ min m d ≤ min d ((receiptScan m d a n).2 + m) ∧
        min d ((receiptScan m d a n).2 + m) ≤ d ∧
        ((receiptScan m d a n).1 + 0 ≥ _ ∧ (receiptScan m d a n).1 + 0 ≤ _) ∧
        (receiptScan m d a n).1 + 0 + min d ((receiptScan m d a n).2 + m) ≤ _
      rw [add_zero]
      exact ⟨by omega, le_min (min_le_right ..) ((min_le_left ..).trans (le_add_of_nonneg_left hz)),
        min_le_left ..,⟨hl,hu⟩, by linarith only [hp,min_le_right d ((receiptScan m d a n).2+m)]⟩
    | true =>
      simp only [hq,ha,↓reduceIte,Nat.cast_add,Nat.cast_one,Set.mem_Icc]
      change _ ∧ (0 : ℝ) = 0 ∧ 0 ≤ d ∧
        (_ ≤ (receiptScan m d a n).1 + (m + (receiptScan m d a n).2) ∧
          (receiptScan m d a n).1 + (m + (receiptScan m d a n).2) ≤ _) ∧
        (receiptScan m d a n).1 + (m + (receiptScan m d a n).2) + 0 ≤ _
      refine ⟨?_,rfl,hd,?_,by linarith only [hp]⟩
      · cases h : quiet a n <;> simp only [h,Bool.false_eq_true,↓reduceIte] at hc ⊢ <;> omega
      cases h : quiet a n <;>
        simp only [h,Bool.false_eq_true,↓reduceIte,Nat.cast_add,Nat.cast_one] at hv ⊢ <;>
        constructor <;> linarith only [hl,hu,hv,hd']

private theorem normalized_bill {q h v : ℝ}
    (hd : 0 ≤ d) (hh : 0 ≤ h) (hcount : q+h ≤ 1) (hcap : v ≤ m)
    (hv : v ∈ Set.Icc (q*m + h*min m d) (q*m + h*d)) :
    entryFactor m d q (q-h) - v ∈ Set.Icc 0 (h * max 0 (d-m)) := by
  rw [entryFactor_real,sub_sub_cancel,max_eq_right hh,Set.mem_Icc]
  constructor
  · apply sub_nonneg.mpr
    rw [← min_add_add_left]
    refine le_min hv.2 ?_
    rcases le_total m d with hmd | hdm
    · rw [min_eq_left hmd]
      linarith only [hcap]
    rw [min_eq_right hdm]
    exact hv.2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (by linarith only [hcount]) hd))
  · have he : d - min m d = max 0 (d-m) := by
      rcases le_total m d with hmd | hdm
      · rw [min_eq_left hmd,max_eq_right (sub_nonneg.mpr hmd)]
      rw [min_eq_right hdm,sub_self,max_eq_left (sub_nonpos.mpr hdm)]
    rw [← he,mul_sub]
    linarith only [hv.1,min_le_left (h*d) ((1-q)*min m d)]

/-- If the sender knew the two exact counts, discarding all run lengths
could only overcharge. The cost per block is at most the frequency of
entries into silence times the positive excess of a stop over a miss. -/
theorem compression_error (hm : 0 ≤ m) (hd : 0 ≤ d) (n : ℕ) :
    let x := pairBill m d a n
    x.1 - (receiptScan m d a n).1 / (max 1 n : ℕ) ∈ Set.Icc 0 x.2 := by
  let z := runCounts a n
  let w := receiptScan m d a n
  let t := ((max 1 n : ℕ) : ℝ)
  have ht : 0 < t := Nat.cast_pos.mpr (by omega)
  obtain ⟨hc,_,_,⟨hlo,hhi⟩,hv⟩ := run_bounds a hm hd n
  have hq : (z.1 : ℝ) / t + z.2 / t ≤ 1 := by
    rw [← add_div,← Nat.cast_add,div_le_one ht]
    exact Nat.cast_le.mpr (by dsimp only [z]; omega)
  have hw : w.1 / t ≤ m := by
    have hp : 0 ≤ w.2 := by
      rw [show w = _ from scan_eq a m d n]
      exact (Gap.credit_mem hm hd a n).1
    rw [div_le_iff₀ ht,mul_comm]
    exact (le_add_of_nonneg_right hp).trans (hv.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_right ..)) hm))
  refine normalized_bill (h := (z.2 : ℝ) / t) (q := (z.1 : ℝ) / t) hd (div_nonneg (Nat.cast_nonneg _) ht.le) hq hw ?_
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,← add_div]
  exact ⟨div_le_div_of_nonneg_right hlo ht.le,div_le_div_of_nonneg_right hhi ht.le⟩

/-- No order beyond adjacent pairs is needed in this price regime. -/
theorem compression_exact (hd : 0 ≤ d) (h : d ≤ m) (n : ℕ) :
    (pairBill m d a n).1 = (receiptScan m d a n).1 / (max 1 n : ℕ) := by
  have hz : (pairBill m d a n).2 = 0 := by
    change _ * max (0 : ℝ) (d-m) = 0
    rw [max_eq_left (sub_nonpos.mpr h),mul_zero]
  obtain ⟨hl,hu⟩ := compression_error a (hd.trans h) hd n
  exact sub_eq_zero.mp (le_antisymm (hu.trans_eq hz) hl)

end Ordered

section Prices
variable {H : Type} {R : ℕ} [DecidableEq H] [pop : WorldPrior ℝ]
  (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (old st : AlgState H R ℝ)
  (a : Fin R → ℕ → ℕ → Bool) (n : ℕ)

local notation "alt" => timerProposal cfg p old st
local notation "i" => fun r => timerBin p r st.levels
local notation "j" => fun r => timerBin p r (alt)
local notation "stopCharge" => p.weights.discontinuities * (cfg.rate / (cfg.capBlock : ℝ))

/-- The empty table charges the same default service fee to each
schedule. That fee cancels, leaving timing, motion and reserve costs. -/
def fixedGain : ℝ :=
  reservedGain (gainAtRows cfg p old st (alt) (fun _ => []))
    (bridgePair cfg p old.levels st.levels (alt))

omit [DecidableEq H] pop in
private theorem fold_change (u v : Fin R → ℕ) (f : Fin R → ℕ → ℝ) :
    (List.finRange R).foldl (fun x r => if u r == v r then x
      else sAdd x (sSub (f r (u r)) (f r (v r)))) s0 =
        ∑ r, (f r (u r) - f r (v r)) := by
  rw [← foldl_sum_finRange]
  congr 1
  funext x r
  by_cases h : u r = v r
  · simp only [h,beq_self_eq_true,↓reduceIte]
    exact (add_eq_left.mpr (sub_self _)).symm
  rw [ite_eq_right (by simpa only [beq_iff_eq] using h)]
  rfl

def blockPrice (r : Fin R) (k : ℕ) : ℝ :=
  let q := receiptPrices cfg p st.lastTarget k
  (receiptScan q.1 q.2 (a r k) n).1 / ((max 1 n : ℕ) : ℝ)

/-- Exact cancellation of the two original service prices. At the
tested commands no empirical delivery charge or prior charge survives
in addition to the ordered play/mute bill. -/
theorem gain_eq (hs : 0 ≤ p.weights.sync) :
    receiptGain cfg p old st a n = fixedGain cfg p old st +
      (∑ r, (blockPrice cfg p st a n r ((i) r) - blockPrice cfg p st a n r ((j) r))) /
        ((max 1 R : ℕ) : ℝ) := by
  let f := fun r => speakerMissFactor cfg p st.edges st.lastTarget r (decisionStats p old st r)
  let raw := fun r k => gridPenalty cfg p * ((f r).getD k 1 - 1)
  let change := fun r k =>
    receiptAdjustment cfg p st.lastTarget k ((f r).getD k 1) (a r k) n
  let u := fun r => raw r ((i) r) - raw r ((j) r)
  let v := fun r => change r ((i) r) - change r ((j) r)
  let cuts := bridgePair cfg p old.levels st.levels (alt)
  let D := ((max 1 R : ℕ) : ℝ)
  have h : timerGain cfg p old st (alt) - gainAtRows cfg p old st (alt) (fun _ => []) =
      (∑ r, u r) / D := by
    have h₀ := timerGain_error cfg p old st (alt) (fun _ => []) hs
    simp only [List.getD_nil] at h₀
    exact h₀
  have hv (r : Fin R) : u r + v r =
      blockPrice cfg p st a n r ((i) r) - blockPrice cfg p st a n r ((j) r) := by
    let P := gridPenalty cfg p
    let T := blockPrice cfg p st a n r
    change P * ((f r).getD ((i) r) 1 - 1) - P * ((f r).getD ((j) r) 1 - 1) +
      ((T ((i) r) - P * (f r).getD ((i) r) 1) - (T ((j) r) - P * (f r).getD ((j) r) 1)) =
      T ((i) r) - T ((j) r)
    ring
  have hv' := fold_change (i) (j) change
  change _ = ∑ r, v r at hv'
  change timerGain cfg p old st (alt) + (cuts.1 - cuts.2) / (1+1) +
    (List.finRange R).foldl (fun x r => if (i) r == (j) r then x
      else sAdd x (sSub (change r ((i) r)) (change r ((j) r)))) s0 / D =
    (gainAtRows cfg p old st (alt) (fun _ => []) + (cuts.1 - cuts.2) / (1+1)) + _ / D
  simp_rw [hv',← hv]
  rw [sum_add_distrib,add_div,← h]
  abel

omit [DecidableEq H] pop in
private theorem scale_entry {s : ℝ} (hs : 0 ≤ s) (m d q z : ℝ) :
    s * entryFactor m d q z = entryFactor (s*m) (s*d) q z := by
  rw [entryFactor_real,entryFactor_real,mul_add,mul_min_of_nonneg _ _ hs,
    mul_left_comm s q,mul_left_comm s (max _ _),mul_left_comm s (1-q),mul_min_of_nonneg _ _ hs]

/-- Price the implemented row in the very same units as the ordered
scan. The only inputs still being estimated here are the missed
fraction and its overlap with the preceding missed block. -/
theorem row_eq (r : Fin R) {k : ℕ} (hk : k ≤ max 1 p.knobs.latGrid)
    (hm : 0 ≤ p.weights.missed * cfg.rate) (hd : 0 ≤ (stopCharge)) :
    let u := decisionStats p old st r
    let q := (speakerMissRisk cfg p st.edges r u).getD k 1
    let z := linkedShare cfg p r u k
    let w := receiptPrices cfg p st.lastTarget k
    forecastMissPrice cfg p * (speakerMissFactor cfg p st.edges st.lastTarget r u).getD k 1 =
      entryFactor w.1 w.2 q z := by
  intro u q z w
  have hs : 0 ≤ forecastMissPrice cfg p := add_nonneg hm hd
  rw [speakerMissFactor_eq cfg p st.edges st.lastTarget r u hk,scale_entry hs,
    breakPriceShare_scale cfg p hm hd]
  rfl

omit [DecidableEq H] pop in
private theorem entry_error {m d : ℝ} (hm : 0 ≤ m) (hd : 0 ≤ d) (q x z : ℝ)
    {h : ℝ} (hh : 0 ≤ h) :
    |entryFactor m d x z - entryFactor m d q (q-h)| ≤
      |x-q| * m + |max 0 (x-z) - h| * d := by
  rw [entryFactor_real,entryFactor_real,sub_sub_cancel,max_eq_right hh,
    ← min_add_add_left,← min_add_add_left]
  refine (abs_min_sub_min_le_max ..).trans (max_le ?_ ?_)
  · rw [add_sub_add_comm,← sub_mul,← sub_mul]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hm,abs_of_nonneg hd]
  · rw [show x*m + (1-x)*min m d - (q*m + (1-q)*min m d) =
        (x-q)*(m-min m d) by ring,abs_mul,abs_of_nonneg (sub_nonneg.mpr (min_le_left m d))]
    exact (mul_le_mul_of_nonneg_left (sub_le_self _ (le_min hm hd)) (abs_nonneg _)).trans
      (le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) hd))

/-- The sender's tariff applied to exact counts in this review. The
second component is the bound for that speaker and deadline. -/
def summaryPrice (r : Fin R) (k : ℕ) : ℝ × ℝ :=
  let q := receiptPrices cfg p st.lastTarget k
  pairBill q.1 q.2 (a r k) n

local notation "P" => summaryPrice cfg p st a n

/-- Error of the actual table entry against the ordered optimum.
The miss probability is charged at its net price and a new outage at
the break price. Compressing exact counts has a one-sided remainder. -/
theorem row_error (r : Fin R) {k : ℕ} (hk : k ≤ max 1 p.knobs.latGrid)
    (hm : 0 ≤ p.weights.missed * cfg.rate) (hd : 0 ≤ (stopCharge)) :
    let u := decisionStats p old st r
    let x := (speakerMissRisk cfg p st.edges r u).getD k 1
    let z := linkedShare cfg p r u k
    let w := receiptPrices cfg p st.lastTarget k
    let t := ((max 1 n : ℕ) : ℝ)
    let q := (runCounts (a r k) n).1 / t
    let h := (runCounts (a r k) n).2 / t
    let err := |x-q| * w.1 + |max 0 (x-z) - h| * w.2
    let price := forecastMissPrice cfg p *
      (speakerMissFactor cfg p st.edges st.lastTarget r u).getD k 1
    price - blockPrice cfg p st a n r k ∈ Set.Icc (-err) (err + ((P) r k).2) := by
  intro u x z w t q h err price
  have h₁ : 0 ≤ w.1 := mul_nonneg (show 0 ≤ forecastMissPrice cfg p from add_nonneg hm hd)
    (missPriceShare_bounds cfg p _ _).1
  have h₂ : 0 ≤ w.2 := hd
  have he : |price - ((P) r k).1| ≤ err := by
    rw [show price = entryFactor w.1 w.2 x z from row_eq cfg p old st r hk hm hd]
    exact entry_error h₁ h₂ q x z (h := h) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hc : ((P) r k).1 - blockPrice cfg p st a n r k ∈ Set.Icc 0 ((P) r k).2 :=
    compression_error (a r k) h₁ h₂ n
  rw [← sub_add_sub_cancel price ((P) r k).1]
  exact ⟨(abs_le.mp he).1.trans (le_add_of_nonneg_right hc.1),add_le_add (abs_le.mp he).2 hc.2⟩

def summaryGain : ℝ :=
  fixedGain cfg p old st +
    (∑ r, (((P) r ((i) r)).1 - ((P) r ((j) r)).1)) / ((max 1 R : ℕ) : ℝ)

def summaryLimit : ℝ :=
  (∑ r, if (i) r = (j) r then 0 else
    max ((P) r ((i) r)).2 ((P) r ((j) r)).2) / ((max 1 R : ℕ) : ℝ)

/-- The two errors are one-sided. Their larger bound suffices when
comparing schedules. An unchanged test adds no allowance. -/
theorem summary_error (hs : 0 ≤ p.weights.sync) (hm : 0 ≤ gridPenalty cfg p) (hd : 0 ≤ (stopCharge)) :
    |summaryGain cfg p old st a n - receiptGain cfg p old st a n| ≤
      summaryLimit cfg p old st a n := by
  have h (r : Fin R) (k : ℕ) :
      ((P) r k).1 - blockPrice cfg p st a n r k ∈ Set.Icc 0 ((P) r k).2 :=
    compression_error (a r k) (mul_nonneg hm (missPriceShare_bounds cfg p _ _).1) hd n
  rw [summaryGain,gain_eq cfg p old st a n hs,add_sub_add_left_eq_sub,
    ← sub_div,← sum_sub_distrib,abs_div,abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ ↑(max 1 R))]
  refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs ..).trans (sum_le_sum fun r _ => ?_))
    (Nat.cast_nonneg _)
  split
  next he => rw [he,sub_self,sub_self,sub_self,abs_zero]
  obtain ⟨hl,hu⟩ := h r ((i) r)
  obtain ⟨hl',hu'⟩ := h r ((j) r)
  rw [sub_sub_sub_comm]
  exact abs_sub_le_iff.mpr
    ⟨((sub_le_self _ hl').trans hu).trans (le_max_left ..),
      ((sub_le_self _ hl).trans hu').trans (le_max_right ..)⟩

/-- Cost of the same deadline tests if the play/mute solver can see
further ahead. Remove the suffix's own charge on each side. -/
def withSuffix (N : ℕ) : ℝ :=
  let price := fun r k =>
    let q := receiptPrices cfg p st.lastTarget k
    prefixPrice (a r k) q.1 q.2 N n / ((max 1 n : ℕ) : ℝ)
  fixedGain cfg p old st + (∑ r, (price r ((i) r) - price r ((j) r))) / ((max 1 R : ℕ) : ℝ)

/-- Extending the play/mute horizon changes the clipped decision
signal by at most one break per review interval. This holds for every
continuation of both receipt sequences, including complete outages. -/
theorem terminal_error (hs : 0 ≤ p.weights.sync) (hm : 0 ≤ gridPenalty cfg p)
    (hd : 0 ≤ (stopCharge)) {N : ℕ} (hn : n ≤ N) (limit : ℝ) :
    |receiptSignal limit (withSuffix cfg p old st a n N) -
      receiptSignal limit (receiptGain cfg p old st a n)| ≤ (stopCharge) / ((max 1 n : ℕ) : ℝ) := by
  have hz := div_nonneg hd (Nat.cast_nonneg (max 1 n))
  have h₀ : |limit - limit| ≤ (stopCharge) / ((max 1 n : ℕ) : ℝ) := by rwa [sub_self,abs_zero]
  have h₁ : |-limit - -limit| ≤ (stopCharge) / ((max 1 n : ℕ) : ℝ) := by rwa [sub_self,abs_zero]
  refine (abs_max_sub_max_le_max ..).trans (max_le h₁ ?_)
  refine (abs_min_sub_min_le_max ..).trans (max_le h₀ ?_)
  have hprice (k : ℕ) : 0 ≤ (receiptPrices cfg p st.lastTarget k).1 :=
    mul_nonneg hm (missPriceShare_bounds cfg p _ _).1
  rw [gain_eq cfg p old st a n hs,withSuffix]
  dsimp only
  rw [add_sub_add_left_eq_sub,← sub_div,← sum_sub_distrib,abs_div,
    abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ ↑(max 1 R))]
  apply (div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < max 1 R))).mpr
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g := fun _ =>
    (stopCharge) / ((max 1 n : ℕ) : ℝ)) fun r _ => ?_).trans ?_)
  · unfold blockPrice
    rw [← sub_div,← sub_div]
    exact comparison_boundary (a r ((i) r)) (a r ((j) r)) (hprice _) (hprice _) hd hn
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_max_right ..)) hz

end Prices

private theorem measurable_scan {Ω : Type} [MeasurableSpace Ω] {m : Ω → ℝ} (d : ℝ)
    {a : Ω → ℕ → Bool} (hm : Measurable m) (ha : ∀ k, MeasurableSet {p | a p k}) (n : ℕ) :
    Measurable (fun p => receiptScan (m p) d (a p) n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    let w := fun p => receiptScan (m p) d (a p) n
    have hz : Measurable fun p => gapAdvance (m p) d (a p n) (w p).2 :=
      Measurable.ite (ha n) ((hm.add ih.snd).prodMk measurable_const)
        (measurable_const.prodMk (measurable_const.min (ih.snd.add hm)))
    simp_rw [scan_succ]
    exact (ih.fst.add hz.fst).prodMk hz.snd

private theorem measurable_accumulate {Ω : Type} [MeasurableSpace Ω] {R : ℕ}
    {i j : Fin R → Ω → ℕ} {f : Fin R → Ω → ℕ → ℝ}
    (h : ∀ r, Measurable (i r) ∧ Measurable (j r) ∧ ∀ k, Measurable fun p => f r p k)
    (l : List (Fin R)) {v : Ω → ℝ} (hv : Measurable v) :
    Measurable fun p => l.foldl (fun x r => if i r p == j r p then x else
      x + (f r p (i r p) - f r p (j r p))) (v p) := by
  induction l generalizing v with
  | nil => exact hv
  | cons r l ih =>
    obtain ⟨hi,hj,hf⟩ := h r
    have ha : Measurable (Function.uncurry (f r)) := measurable_from_prod_countable_left hf
    simp only [List.foldl_cons,beq_iff_eq] at ih ⊢
    exact ih (Measurable.ite (measurableSet_eq_fun hi hj) hv (hv.add
      ((ha.comp (measurable_id.prodMk hi)).sub (ha.comp (measurable_id.prodMk hj)))))

variable {H : Type} {R : ℕ} [DecidableEq H] [pop : WorldPrior ℝ] [TimingSupport pop]
  [Fintype H] (dep : Deployment H R) (la : ℕ+) (c : Weights)
  {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)
local notation "cfg" => AlgConfig.ofDeployment dep
local notation "tp" => tightParamsOfDeployment dep la c kn
local notation "M" => (c.missed : ℝ) * dep.rate

section Replay
variable (b n : ℕ)
local notation "F" => memory dep la c hk b
local notation "kept" => retained dep la c (kn := kn) ∘ view dep la c hk b

/-- For each speaker and grid point, test the successive source blocks
after this handover against the first held copy, including repairs. -/
def closed (kn : TightKnobs ℝ) (p : UnifiedSpace H R) (r : Fin R) (j k : ℕ) : Bool :=
  if ready dep la c kn b r k j p then false else true

private def correction (r : Fin R) (p : UnifiedSpace H R) (j : ℕ) : ℝ :=
  let u := (kept) p
  let row := speakerMissFactor (cfg) (tp) u.2.edges u.2.lastTarget r (decisionStats (tp) u.1 u.2 r)
  receiptAdjustment (cfg) (tp) u.2.lastTarget j (row.getD j s1) (closed dep la c b kn p r j) n

private theorem correction_measurable (r : Fin R) (j : ℕ) :
    Measurable fun p => correction dep la c hk b n r p j := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  have hm : Measurable[(F)] (kept) := comap_measurable _
  have ho := hm.mono ((memory_le dep la c hk b).trans (history_le dep la c hk b)) le_rfl
  obtain ⟨hr,hs⟩ := measurable_timerEntry (cfg) (tp) r j
  have ha (k : ℕ) : MeasurableSet {p | closed dep la c b kn p r j k} := by
    simpa only [closed,ite_eq_right_iff,Bool.false_eq_true,imp_false,Set.compl_ofPred] using
      (ready_measurable dep la c kn b r k j).compl
  have h := measurable_scan ((c.discontinuities : ℝ) * (dep.rate / (cfg).capBlock))
    ((measurable_const (a := forecastMissPrice (cfg) (tp))).mul (hs.comp ho)) ha n
  exact (h.fst.div_const _).sub (measurable_const.mul (hr.comp ho))

theorem posted_measurable :
    Measurable[(F)] fun p => Refill.pricedGain dep la c (kn := kn) ((kept) p) := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  have hm : Measurable[(F)] (kept) := comap_measurable _
  have h := measurable_timerOffers (cfg) (tp)
  have hc := h.2.2.2.comp hm
  exact (h.1.comp hm).add ((hc.fst.sub hc.snd).div_const (1+1))

theorem gain_measurable :
    Measurable fun p => receiptGain (cfg) (tp) ((kept) p).1 ((kept) p).2
      (closed dep la c b kn p) n := by
  have hu := (memory_le dep la c hk b).trans (history_le dep la c hk b)
  have ht (r : Fin R) := tests_observable dep la c hk b r
  have he := measurable_accumulate (i := issuedBin dep la c hk b) (j := proposedBin dep la c hk b)
    (f := correction dep la c hk b n) (fun r =>
      ⟨(ht r).1.mono hu le_rfl,(ht r).2.1.mono hu le_rfl,correction_measurable dep la c hk b n r⟩)
    (List.finRange R) (measurable_const (a := (0 : ℝ)))
  exact ((posted_measurable dep la c hk b).mono hu le_rfl).add (he.div_const _)

/-- Signed replay label. Only active commitments have an opportunity.
Clipping is symmetric so a harmful change counts against a useful one
when neither can be identified from the retained observations. -/
def signal (p : UnifiedSpace H R) : ℝ :=
  if active dep la c hk b p then
    let u := (kept) p
    receiptSignal (M) (receiptGain (cfg) (tp) u.1 u.2 (closed dep la c b kn p) n)
  else 0

/-- Signed prediction from the implemented timer including the reserve. -/
def posted (p : UnifiedSpace H R) : ℝ :=
  if active dep la c hk b p then
    receiptSignal (M) (Refill.pricedGain dep la c (kn := kn) ((kept) p))
  else 0

def response : UnifiedSpace H R → ℝ := unifiedMeasure[signal dep la c hk b n | (F)]

omit [DecidableEq H] [Fintype H] pop in
private theorem limit_nonneg : 0 ≤ (M) := mul_nonneg c.missed.coe_nonneg dep.rate_pos.le

omit [DecidableEq H] [Fintype H] pop in
private theorem clip_bound (g : ℝ) : |receiptSignal (M) g| ≤ (M) := by
  have h := limit_nonneg dep c
  exact abs_le.mpr ⟨le_max_left ..,max_le ((neg_nonpos.mpr h).trans h) (min_le_left ..)⟩

theorem signal_bound (p : UnifiedSpace H R) :
    |signal dep la c hk b n p| ≤ if active dep la c hk b p then (M) else 0 := by
  unfold signal
  split
  · exact clip_bound ..
  exact (abs_zero : |(0 : ℝ)| = 0).le

theorem signal_mem : MemLp (signal dep la c hk b n) 2 unifiedMeasure := by
  have hu := (memory_le dep la c hk b).trans (history_le dep la c hk b)
  have hm : Measurable (signal dep la c hk b n) :=
    Measurable.ite (hu _ (active_observable dep la c hk b))
      (measurable_const.max (measurable_const.min (gain_measurable dep la c hk b n))) measurable_const
  refine MemLp.of_bound hm.aestronglyMeasurable (M) (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs]
  refine (signal_bound dep la c hk b n p).trans ?_
  split
  · exact le_rfl
  exact limit_nonneg dep c

theorem posted_observable : Measurable[(F)] (posted dep la c hk b) :=
  Measurable.ite (active_observable dep la c hk b)
    (measurable_const.max (measurable_const.min (posted_measurable dep la c hk b))) measurable_const

theorem posted_mem : MemLp (posted dep la c hk b) 2 unifiedMeasure := by
  have hu := (memory_le dep la c hk b).trans (history_le dep la c hk b)
  have hm := (posted_observable dep la c hk b).mono hu le_rfl
  refine MemLp.of_bound hm.aestronglyMeasurable (M) (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs]
  unfold posted
  split
  · exact clip_bound ..
  rw [abs_zero]
  exact limit_nonneg dep c

/-- The first error is irreducible at this information level. The
second is the sender's excess error for this particular window. -/
theorem prediction_mse :
    let y := signal dep la c hk b n
    let q := response dep la c hk b n
    let x := posted dep la c hk b
    mse y x = mse y q + mse q x :=
  projection_mse ((memory_le dep la c hk b).trans (history_le dep la c hk b))
    (signal_mem dep la c hk b n) (posted_observable dep la c hk b).stronglyMeasurable
    (posted_mem dep la c hk b)

/-- Exact decision regret against the best deadline switch based on the
retained information. Ties keep the issued command. -/
theorem sign_regret :
    let y := signal dep la c hk b n
    let q := response dep la c hk b n
    let x := posted dep la c hk b
    (∀ A, MeasurableSet[(F)] A → (∫ p in A, y p ∂unifiedMeasure) ≤ opportunity q) ∧
      opportunity q - (∫ p in prefer x, y p ∂unifiedMeasure) =
        ∫ p, wrongSign q x p ∂unifiedMeasure := by
  have hu := (memory_le dep la c hk b).trans (history_le dep la c hk b)
  have hi := (signal_mem dep la c hk b n).integrable (by norm_num)
  exact ⟨(best_selection hu hi).2,selection_error hu hi
    (posted_observable dep la c hk b).stronglyMeasurable⟩

theorem response_le : response dep la c hk b n ≤ᵐ[unifiedMeasure]
    (fun p => if active dep la c hk b p then (M) else 0) := by
  let cap := fun p => if active dep la c hk b p then (M) else 0
  have hu := (memory_le dep la c hk b).trans (history_le dep la c hk b)
  have hm : Measurable[(F)] cap :=
    Measurable.ite (active_observable dep la c hk b) measurable_const measurable_const
  have hi : Integrable cap unifiedMeasure :=
    (integrable_const (M)).indicator (hu _ (active_observable dep la c hk b))
  have h := condExp_mono (m := F) ((signal_mem dep la c hk b n).integrable (by norm_num))
    hi (Eventually.of_forall fun p => (le_abs_self _).trans (signal_bound dep la c hk b n p))
  rw [condExp_of_stronglyMeasurable hu hm.stronglyMeasurable hi] at h
  exact h

def suffixSignal (N : ℕ) (p : UnifiedSpace H R) : ℝ :=
  if active dep la c hk b p then
    let u := (kept) p
    receiptSignal (M) (withSuffix (cfg) (tp) u.1 u.2 (closed dep la c b kn p) n N)
  else 0

/-- The adversary may choose a different terminal horizon at each
commitment. No independence between handovers or disjointness of
review windows is needed. This controls the effect of omitting the
tail of the receipt sequence on the normalized charge. -/
theorem terminal_budget (p : UnifiedSpace H R) (B : ℕ) (α : ℝ≥0)
    (N : ℕ → ℕ) (hn : ∀ j, n ≤ N j) :
    ∑ j ∈ range B, (exposure dep kn B α : ℝ) *
      |suffixSignal dep la c hk j n (N j) p - signal dep la c hk j n p| ≤
      α * ((c.discontinuities : ℝ) * (dep.rate / (cfg).capBlock) / (max 1 n : ℕ)) := by
  have hd := mul_nonneg c.discontinuities.coe_nonneg
    (div_nonneg dep.rate_pos.le (Nat.cast_nonneg (cfg).capBlock))
  refine exposure_sum dep la c hk p B α (div_nonneg hd (Nat.cast_nonneg _)) fun j => ?_
  unfold suffixSignal signal
  split
  · exact terminal_error (cfg) (tp) _ _ _ n c.sync.coe_nonneg
      (penalty_nonneg dep la c (kn := kn)) hd (hn j) (M)
  rw [sub_self,abs_zero]

end Replay

/-- Positive part after projection. Cap pointwise to avoid relying on a
choice of version on null histories. -/
def estimate (n : ℕ) : Refill.Estimate dep la c hk where
  read b p := max 0 (min (if active dep la c hk b p then (M) else 0)
    (response dep la c hk b n p))
  observable b := measurable_const.max ((Measurable.ite (active_observable dep la c hk b)
    measurable_const measurable_const).min stronglyMeasurable_condExp.measurable)
  bounds b p := by
    refine ⟨le_max_left .., max_le ?_ (min_le_left ..)⟩
    split
    · exact limit_nonneg dep c
    exact le_rfl

variable (n : ℕ)
local notation "Q" => estimate dep la c hk n

section SelectionCost
variable (b : ℕ) (e : ℝ≥0)
local notation "F" => memory dep la c hk b
local notation "y" => signal dep la c hk b n

theorem read_eq : (Q).read b =ᵐ[unifiedMeasure] fun p => max 0 (response dep la c hk b n p) := by
  filter_upwards [response_le dep la c hk b n] with p hp
  exact congrArg (max 0) (min_eq_right hp)

/-- The opportunity charged in the Bellman comparison is exactly the
best expected gain on the clipped replay label for this information. -/
theorem price_eq :
    Refill.predicted dep la c hk (Q) b e =
      ENNReal.ofReal ((e : ℝ) * opportunity (response dep la c hk b n)) := by
  unfold Refill.predicted Refill.scaled opportunity
  rw [integral_const_mul,integral_congr_ae (read_eq dep la c hk n b)]

/-- Bound the regret of the posted decision by a quantity observable
from one transport replay per world. The upper bound also pays for
hindsight about future receipts. -/
theorem sign_regret_le_replay :
    let observedGain := signal dep la c hk b n
    let q := response dep la c hk b n
    let x := posted dep la c hk b
    (∫ p, wrongSign q x p ∂unifiedMeasure) ≤ ∫ p, wrongSign observedGain x p ∂unifiedMeasure := by
  intro observedGain q x
  have hu := (memory_le dep la c hk b).trans (history_le dep la c hk b)
  have hi := (signal_mem dep la c hk b n).integrable (by norm_num)
  have ha : MeasurableSet (prefer x) :=
    hu _ (prefer_measurable (posted_observable dep la c hk b).stronglyMeasurable)
  rw [← (sign_regret dep la c hk b n).2]
  simp_rw [error_eq (z := observedGain) (r := x)]
  rw [integral_sub (opportunity_integrable hi) (hi.indicator ha),integral_indicator ha]
  exact sub_le_sub (opportunity_le hu hi) le_rfl

/-- Price the optimal retained-state opportunity by the value of
following the posted sign and the cost of sign errors. A harmful
switch is a negative contribution to the first expectation. -/
theorem price_split :
    let observedGain := signal dep la c hk b n
    let q := response dep la c hk b n
    let x := posted dep la c hk b
    Refill.predicted dep la c hk (Q) b e =
      ENNReal.ofReal ((e : ℝ) * ((∫ p in prefer x, observedGain p ∂unifiedMeasure) +
        ∫ p, wrongSign q x p ∂unifiedMeasure)) := by
  rw [price_eq,sub_eq_iff_eq_add'.mp (sign_regret dep la c hk b n).2]

def replayCharge : ℝ≥0∞ := ENNReal.ofReal ((e : ℝ) * opportunity (y))

theorem price_le_replay :
    Refill.predicted dep la c hk (Q) b e ≤ replayCharge dep la c hk n b e := by
  rw [price_eq]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (opportunity_le ((memory_le dep la c hk b).trans (history_le dep la c hk b))
      ((signal_mem dep la c hk b n).integrable (by norm_num))) e.coe_nonneg)

/-- Compare with the full six-objective continuation, allowing all
future decisions to change. Only positive residuals can defeat the
charge. No restriction is placed on those continuations' performance. -/
theorem shortfall_le_paired (L : ℝ≥0) (N : ℕ) (π τ : Policy dep la c kn) :
    Refill.shortfall dep la c hk (Q) b L N e π τ ≤
      ENNReal.ofReal (opportunity (difference dep la c L N π τ - (e : ℝ) • (y))) := by
  let d := difference dep la c L N π τ
  let r := unifiedMeasure[d | (F)]
  let s := Refill.scaled dep la c hk (Q) b e
  have hu := (memory_le dep la c hk b).trans (history_le dep la c hk b)
  have hd : Integrable d unifiedMeasure := (difference_memLp dep la c L N π τ).integrable (by norm_num)
  have hy : Integrable ((e : ℝ) • (y)) unifiedMeasure :=
    ((signal_mem dep la c hk b n).integrable (by norm_num)).const_mul _
  have hr : Integrable r unifiedMeasure := integrable_condExp
  have hs : Integrable s unifiedMeasure := Refill.scaled_integrable ..
  have hn : 0 ≤ opportunity (-r) := integral_nonneg fun _ => le_max_left ..
  refine ENNReal.ofReal_le_ofReal ((sub_le_self (opportunity (r - s)) hn).trans
    (le_trans ?_ (opportunity_le hu (hd.sub hy))))
  refine integral_mono_ae (opportunity_integrable (hr.sub hs))
    (opportunity_integrable integrable_condExp) ?_
  filter_upwards [condExp_sub hd hy (F),condExp_smul (μ := unifiedMeasure) (e : ℝ) (y) (F),
    read_eq dep la c hk n b] with p hsub hmul he
  apply max_le_max le_rfl
  rw [hsub,Pi.sub_apply,Pi.sub_apply,hmul]
  exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left ((le_max_right ..).trans_eq he.symm)
    e.coe_nonneg)

/-- Replace the two-command component of the actual between-handover
comparison. All decisions outside the menu, receiver settlement and
positive continuation error remain. -/
theorem between_le_receipts (L : ℝ≥0) (N : ℕ) :
    let D := fun i => receiverDebit dep la c L N i (live dep la c hk)
    betweenLoss dep la c L N hk b ≤
      parts dep la c hk b L N (Refill.posteriorTail dep la c hk (Q) b L N e) +
        replayCharge dep la c hk n b e + (D (b+1) - D b) := by
  exact (betweenLoss_le_receiver dep la c L N hk b).trans (add_le_add
    ((Refill.parts_bounds dep la c hk (Q) b L N e).2.trans
      (add_le_add le_rfl (price_le_replay dep la c hk n b e))) le_rfl)

end SelectionCost

/-- Total charge at the same exposure used by the continuation
comparison. Prefixes with no commitment contribute zero. -/
def budget (B : ℕ) (α : ℝ≥0) : ℝ≥0∞ :=
  ∑ b ∈ range B, replayCharge dep la c hk n b (exposure dep kn B α)

theorem budget_le (B : ℕ) (α : ℝ≥0) :
    budget dep la c hk n B α ≤ ENNReal.ofReal ((α : ℝ) * (M)) := by
  let e := exposure dep kn B α
  let f := fun b p => max 0 (signal dep la c hk b n p)
  have hf (b : ℕ) : Integrable (fun p => (e : ℝ) * f b p) unifiedMeasure :=
    (opportunity_integrable ((signal_mem dep la c hk b n).integrable (by norm_num))).const_mul _
  have hp (b : ℕ) (p : UnifiedSpace H R) : 0 ≤ (e : ℝ) * f b p :=
    mul_nonneg e.coe_nonneg (le_max_left ..)
  have hs (p : UnifiedSpace H R) := exposure_sum dep la c hk p B α
    (err := fun b => f b p) (limit_nonneg dep c) (fun b => (max_le (abs_nonneg _)
      (le_abs_self _)).trans (signal_bound dep la c hk b n p))
  have h := integral_mono (integrable_finsetSum (range B) fun b _ => hf b)
    (integrable_const ((α : ℝ) * (M))) hs
  rw [integral_const,probReal_univ,one_smul] at h
  have he := ENNReal.ofReal_le_ofReal h
  rw [integral_finsetSum _ (fun b _ => hf b),
    ENNReal.ofReal_sum_of_nonneg (fun b _ => integral_nonneg (hp b))] at he
  simp_rw [integral_const_mul] at he
  exact he

/-- Every horizon uses its own receiver and continuation settlement.
The receipt budget is uniformly bounded before taking either limit. -/
theorem excess_le_receipts {Msg : Type} {τ : CodedSolution H R Msg}
    (hτ : UnifiedCompared dep la c kn.speedBound Msg τ) (α : ℝ≥0) :
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun l => limsup (fun N => Refill.remaining dep la c hk (Q) l N α +
        budget dep la c hk n (handoversThrough (cfg) N) α) atTop +
      (c.roughness * ENNReal.ofReal (tightSmoothRoughRate dep la c kn) +
        Decision.rate dep la c hk)) atTop := by
  refine (excess_le_receiver_decisions dep la c hk hτ).trans ?_
  refine liminf_le_liminf (Eventually.of_forall fun l => add_le_add ?_ le_rfl)
  refine limsup_le_limsup (Eventually.of_forall fun N => ?_)
  exact (Refill.residual_bounds dep la c hk (Q) l N α).2.trans
    (add_le_add le_rfl (sum_le_sum fun b _ => price_le_replay dep la c hk n b _))

end Unisono.Solutions.Tight.Bellman.Timer.Receipts
