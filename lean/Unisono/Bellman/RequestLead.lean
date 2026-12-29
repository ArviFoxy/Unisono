-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.FirstLate

/-!
# Device lead at a source deadline

A controller can exploit a callback which is requested unusually close
to its output. Assign a lost lead credit to the *last* callback starting
before the desired time. Its request must be at least as late as the
one used by the controller. Each such callback then owns at most one
output block's worth of source deadlines, plus capture rounding. This
assignment allows arbitrary dependence on the delivery path.
-/

@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.RequestLead

open MeasureTheory Filter Finset Callback ProbabilityTheory
open scoped ENNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.Unified

set_option linter.concreteInstances false

variable {H : Type} {R : ℕ} [pop : WorldPrior ℝ] [TimingSupport pop] [DecidableEq H]
  (dep : Deployment H R) (p : UnifiedSpace H R) (la : ℕ+) (r : Fin R)

local notation "B" => dep.devBlockSize (some (dep.device r))
local notation "A" => dep.devBlockSize none
local notation "slow" => Real.exp (-maxClockLogRate)
local notation "fast" => Real.exp maxClockLogRate
local notation "W" => unifiedWorld dep p
local notation "D" => World.speaker (W) r
local notation "src" => CaptureDevice.capture (World.source (W))
local notation "edge" b:max => PlaybackDevice.out (D) (b * B)
local notation "L" n:max => captureLast A la.val n

/-- Charge early device startup only once, outside the recurring rate. -/
def early : ℝ :=
  ∑ i : Fin R, max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device i))

omit [DecidableEq H] [TimingSupport pop] in
theorem early_nn : 0 ≤ early dep p := sum_nonneg fun _ _ => le_max_left ..

omit [DecidableEq H] [TimingSupport pop] in
theorem early_integrable : Integrable (early dep) unifiedMeasure := by
  refine integrable_finsetSum _ fun j _ => ?_
  have hs : MeasurePreserving (Prod.snd : UnifiedSpace H R → DynSpace H R)
      unifiedMeasure dynMeasure := measurePreserving_snd
  have hg : MeasurePreserving (fun ω : DynSpace H R => ω (.devStartG (dep.device j)))
      dynMeasure (gaussianReal 0 1) := measurePreserving_eval_infinitePi dynCoordLaw _
  have hi := (hg.comp hs).integrable_comp_of_integrable
    ((memLp_id_gaussianReal 1).integrable (by simp))
  exact (integrable_const (0 : ℝ)).sup (hi.const_mul pop.startupStd).neg

omit pop [DecidableEq H] in
private theorem blocks (T : ℝ) : dep.rate * fast * T ≤ (↑(Deadline.horizon dep r T * B) : ℝ) := by
  refine (Nat.le_ceil _).trans (Nat.cast_le.mpr ?_)
  change sampleBudget dep T ≤ blockCount B (sampleBudget dep T) * B
  unfold blockCount
  split
  · next he => rw [he]; exact Nat.zero_le _
  · next he =>
    have h := Nat.lt_div_mul_add (a := sampleBudget dep T - 1) (dep.devBlockSize_pos (some (dep.device r)))
    rw [Nat.succ_mul]
    omega

private theorem last_edge (T : ℝ) : T - early dep p ≤ edge (Deadline.horizon dep r T) := by
  let start := fun j => PathSample.devStartTime (extractDyn p.2) (dep.device j)
  have hs : -start r ≤ early dep p := (le_max_right 0 _).trans
    (single_le_sum (f := fun j => max 0 (-start j)) (fun _ _ => le_max_left ..) (mem_univ r))
  let n := Deadline.horizon dep r T * B
  have hl : slow * ((n : ℝ)/dep.rate) ≤ (D).out n - start r :=
    (outAt_sub_bounds (extractHyper p.1) (extractDyn p.2) (extractRegular p.1 p.2) dep r n).1
  have ht : T ≤ slow * ((n : ℝ)/dep.rate) := by
    rw [Real.exp_neg,inv_mul_eq_div,le_div_iff₀ (Real.exp_pos _),le_div_iff₀ dep.rate_pos]
    exact (le_of_eq (by ring : T * fast * dep.rate = dep.rate * fast * T)).trans (blocks dep r T)
  change T - _ ≤ (D).out n
  linarith only [ht,hl,hs]

def late (T e : ℝ) : Finset ℕ :=
  (range (Deadline.horizon dep r T)).filter fun b => p ∈ Deadline.exposed dep r e b

def lost (T e t : ℝ) : Prop :=
  ∃ b ∈ late dep p r T e, edge b < t ∧ t ≤ edge (b+1)

/-- A time inside the reserved lead requires an exposed callback.
The usable time already allows the policy all feasible receipts. -/
theorem usable {T e t h : ℝ} (ht : t ≤ T - early dep p)
    (hr : t ≤ Arrival.readyAt dep p r h T + slow * e)
    (hn : ¬lost dep p r T e t) : t ≤ Arrival.usableAt dep p r h T := by
  have hT := ht.trans (sub_le_self _ (early_nn dep p))
  simp only [Arrival.usableAt]
  split
  · next hex =>
    refine le_min hT (le_max_of_le_right (le_of_not_gt fun hbad => ?_))
    let j := Nat.find hex
    have hj : edge j < t := hbad
    have hm (i k : ℕ) (hik : i ≤ k) : edge i ≤ edge k :=
      (D).out_strictMono.monotone (Nat.mul_le_mul_right _ hik)
    have hlast := ht.trans (last_edge dep p r T)
    let K := Deadline.horizon dep r T
    let b := Nat.findGreatest (fun i => edge i < t) K
    have hjk : j < K := lt_of_not_ge fun h => hj.not_ge (hlast.trans (hm _ _ h))
    have hjb : j ≤ b := Nat.le_findGreatest hjk.le hj
    have hb : edge b < t := Nat.findGreatest_spec (P := fun i => edge i < t) hjk.le hj
    have hbk : b < K := lt_of_not_ge fun h => hb.not_ge (hlast.trans (hm _ _ h))
    have hx : p ∈ Deadline.exposed dep r e b :=
      hb.le.trans (hr.trans (add_le_add ((Nat.find_spec hex).trans ((D).asked_mono hjb)) le_rfl))
    refine hn ⟨b,mem_filter.mpr ⟨mem_range.mpr hbk,hx⟩,hb,le_of_not_gt fun hy => ?_⟩
    exact (Nat.not_succ_le_self b) (Nat.le_findGreatest hbk hy)
  · exact hT

private theorem duration (b : ℕ) : edge (b+1) - edge b ≤ fast * (B / dep.rate) := by
  have h := (devTimeOf_sub_bounds (extractHyper p.1) (extractDyn p.2) (extractRegular p.1 p.2)
    dep (some (dep.device r)) (PathSample.devStartTime (extractDyn p.2) (dep.device r))
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.mul_le_mul_right B (Nat.le_succ b)))
      dep.rate_pos.le)).2
  rw [← sub_div, Nat.succ_mul, Nat.cast_add, add_sub_cancel_left, ← Nat.cast_add, ← Nat.succ_mul] at h
  exact h

private theorem span {i j b : ℕ} {d : ℝ} (h : i ≤ j)
    (hi : edge b < src (L i) + d) (hj : src (L j) + d ≤ edge (b+1)) :
    ((j-i : ℕ) : ℝ) + 1 ≤ leadExposure A B := by
  have hA := dep.devBlockSize_pos none
  have hm : L i ≤ L j := by
    unfold captureLast
    exact Nat.sub_le_sub_right (Nat.mul_le_mul_right _
      (Nat.succ_le_succ (Nat.div_le_div_right (Nat.add_le_add_right h _)))) _
  have hg := (devTimeOf_sub_bounds (extractHyper p.1) (extractDyn p.2) (extractRegular p.1 p.2)
    dep none 0 (div_le_div_of_nonneg_right (Nat.cast_le.mpr hm) dep.rate_pos.le)).1
  have hx : slow * (((L j : ℝ) - L i)/dep.rate) ≤ fast * (B / dep.rate) := by
    rw [sub_div]
    refine hg.trans ?_
    change src (L j) - src (L i) ≤ _
    linarith only [duration dep p r b,hi,hj]
  have hy : (↑(L j) : ℝ) - L i ≤ B * (fast / slow) := by
    rw [← mul_div_assoc, le_div_iff₀ (Real.exp_pos _),mul_comm _ slow,mul_comm (B : ℝ)]
    rw [← mul_div_assoc, ← mul_div_assoc] at hx
    exact (div_le_div_iff_of_pos_right dep.rate_pos).mp hx
  have ha : j + (la.val - 1) ≤ L j := by
    unfold captureLast
    rw [Nat.succ_mul]
    have := Nat.lt_div_mul_add (a := j + (la.val - 1)) hA
    omega
  have hb : L i ≤ i + (la.val - 1) + A := by
    unfold captureLast
    rw [Nat.succ_mul]
    have := Nat.div_mul_le_self (i + (la.val - 1)) A
    omega
  have hz : (↑(j-i : ℕ) : ℝ) + L i ≤ (L j : ℝ) + A := by exact_mod_cast (by omega : j-i + L i ≤ L j + A)
  change _ ≤ ((A+1 : ℕ) : ℝ) + B * (Real.exp maxClockLogRateK / Real.exp (-maxClockLogRateK))
  rw [maxClockLogRateK_eq,Nat.cast_add,Nat.cast_one]
  linarith only [hy,hz]

omit [DecidableEq H] pop in
theorem exposure_nn : 0 ≤ (leadExposure A B : ℝ) := by
  change 0 ≤ ((A+1 : ℕ) : ℝ) + B * (Real.exp maxClockLogRateK / Real.exp (-maxClockLogRateK))
  positivity

/-- Count all affected source frames, even if the controller would
have omitted them anyway. The common shift d may depend on the path. -/
theorem lost_sum (T e d : ℝ) (s : Finset ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (∑ n ∈ s, if lost dep p r T e (src (L n) + d) then x else 0) ≤
      x * leadExposure A B * (late dep p r T e).card := by
  let f (b : ℕ) := s.filter fun n => edge b < src (L n) + d ∧ src (L n) + d ≤ edge (b+1)
  have hf (b : ℕ) : ((f b).card : ℝ) ≤ leadExposure A B := by
    rcases (f b).eq_empty_or_nonempty with h|h
    · rw [h,card_empty,Nat.cast_zero]
      exact exposure_nn dep r
    let i := (f b).min' h
    let j := (f b).max' h
    have hi : i ∈ f b := min'_mem _ _
    have hj : j ∈ f b := max'_mem _ _
    have hn : i ≤ j := min'_le _ _ hj
    have ha : f b ⊆ Finset.Icc i j := fun k hk =>
      mem_Icc.mpr ⟨min'_le _ _ hk,le_max' _ _ hk⟩
    refine (Nat.cast_le.mpr (card_le_card ha)).trans ?_
    rw [Nat.card_Icc,show j+1-i = j-i+1 by omega,Nat.cast_add,Nat.cast_one]
    exact span dep p la r hn (mem_filter.mp hi).2.1 (mem_filter.mp hj).2.2
  have hs : (s.filter fun n => lost dep p r T e (src (L n) + d)) ⊆
      (late dep p r T e).biUnion f := by
    intro n hn
    obtain ⟨hm,b,hb,hh⟩ := mem_filter.mp hn
    exact mem_biUnion.mpr ⟨b,hb,mem_filter.mpr ⟨hm,hh⟩⟩
  have hl := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card hs).trans card_biUnion_le)
  rw [Nat.cast_sum] at hl
  replace hl := hl.trans (sum_le_sum fun b _ => hf b)
  rw [sum_const,nsmul_eq_mul] at hl
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm x, mul_right_comm, mul_comm (leadExposure A B)]
  exact mul_le_mul_of_nonneg_right hl hx

/-- The average charge counts a block only once. In particular its
size is independent of the lookahead and the propagation cutoff. -/
def bill (T e x : ℝ) : ℝ := x * (late dep p r T e).card

private theorem card_eq (T e : ℝ) :
    ((late dep p r T e).card : ℝ) = ∑ b ∈ range (Deadline.horizon dep r T),
      (Deadline.exposed dep r e b).indicator (fun _ => (1 : ℝ)) p := by
  simp only [late,card_filter,Nat.cast_sum,Set.indicator_apply,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

theorem bill_integrable (T e x : ℝ) :
    Integrable (fun q => bill dep q r T e x) unifiedMeasure := by
  simp only [bill,card_eq]
  exact (integrable_finsetSum _ fun b _ =>
    (integrable_const _).indicator (Deadline.measurable_exposed dep r e b)).const_mul x

private theorem mean (T e x : ℝ) (hx : 0 ≤ x) :
    ENNReal.ofReal (∫ q, bill dep q r T e x ∂unifiedMeasure) =
      ENNReal.ofReal x * ∑ b ∈ range (Deadline.horizon dep r T),
        unifiedMeasure (Deadline.exposed dep r e b) := by
  simp only [bill,card_eq]
  rw [integral_const_mul, ENNReal.ofReal_mul hx,
    integral_finsetSum _ (fun b _ =>
      (integrable_const _).indicator (Deadline.measurable_exposed dep r e b))]
  simp only [integral_indicator_const _ (Deadline.measurable_exposed dep r e _),smul_eq_mul,mul_one]
  rw [ENNReal.ofReal_sum_of_nonneg (fun b _ => measureReal_nonneg)]
  exact congrArg _ (sum_congr rfl fun b _ => ENNReal.ofReal_toReal (measure_ne_top _ _))

theorem eventually_bill {e a x : ℝ} (ha : a ∈ Set.Ioo 0 (slow * (dep.speakerLead r - e)))
    (hx : 0 ≤ x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, (∫ q, bill dep q r T e x ∂unifiedMeasure) / T ≤
      x * firstLateLimit dep.rate (dep.speakerLead r - e) B a + ε := by
  let y := firstLateLimit dep.rate (dep.speakerLead r - e) B a
  have hy : 0 ≤ y := Deadline.firstLate_nonneg dep r ha
  have h : longRun (fun T => ENNReal.ofReal (∫ q, bill dep q r T e x ∂unifiedMeasure)) ≤
      ENNReal.ofReal (x*y) := by
    simp only [mean dep r _ _ _ hx]
    rw [ENNReal.ofReal_mul hx]
    exact (longRun_const_mul_le ENNReal.ofReal_ne_top _).trans
      (mul_le_mul_right (Deadline.exposed_rate dep r ha) _)
  have hn := mul_nonneg hx hy
  have hc := h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (hn.trans_lt (lt_add_of_pos_right _ hε))).mpr
    (lt_add_of_pos_right _ hε))
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_lt_of_limsup_lt hc] with T hT hle
  rw [← ENNReal.ofReal_div_of_pos hT] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg hn hε.le)).mp hle.le

end Unisono.Solutions.Tight.Bellman.RequestLead
