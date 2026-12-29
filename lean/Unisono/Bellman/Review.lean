-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Refill

/-!
# Reconsidering a buffer command

The sender can reconsider the issued and proposed commands after a
round. Solve this two-command calculation with its current evidence
held fixed. Charge forecast errors against the actual policy values
under the full prior, without freezing the world or the receivers.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Tight.Bellman.Timer.Review

open MeasureTheory Filter Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel Unisono.Spec.Streaming.RunMeasurable
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedTightWindowKernel

set_option linter.concreteInstances false

variable {H : Type} {R : ℕ}

section Values
variable (v : BufferReview ℝ)

theorem survival (ha : 0 ≤ v.additional) : v.survive ∈ Set.Ico (0 : ℝ) 1 := by
  have h := add_pos_of_pos_of_nonneg zero_lt_one ha
  change v.additional / (1 + v.additional) ∈ Set.Ico (0 : ℝ) 1
  exact ⟨div_nonneg ha h.le, (div_lt_one h).mpr (lt_add_of_pos_left _ zero_lt_one)⟩

private theorem clip_eq (x : ℝ) :
    v.clip x =
      (if v.toProposal.1 then min x (max 0 v.toProposal.2) else x) -
      (if v.toIssued.1 then min 0 (x + max 0 v.toIssued.2) else 0) := by
  let a := max 0 v.toProposal.2
  let b := max 0 v.toIssued.2
  let u := if v.toProposal.1 then min x a else x
  change (if v.toIssued.1 then max u (-b) else u) = u - (if v.toIssued.1 then min 0 (x+b) else 0)
  split
  · have hba : -b ≤ a := (neg_nonpos.mpr (le_max_left ..)).trans (le_max_left ..)
    rcases le_total (-b) x with h|h
    · have hu : -b ≤ u := by unfold u; split; exact le_min h hba; exact h
      rw [max_eq_left hu, min_eq_left (by linarith only [h]), sub_zero]
    have hu : u = x := by unfold u; split; exact min_eq_left (h.trans hba); rfl
    rw [hu, max_eq_right h, min_eq_right (by linarith only [h])]
    abel
  exact (sub_zero u).symm

/-- At each review both incumbents minimize over their own feasible
actions. A common continuation cost cancels from the difference. -/
theorem bellman (x : ℝ) :
    let z := v.flow + v.survive * x
    v.step x =
      (if v.toProposal.1 then min z (max 0 v.toProposal.2) else z) -
      (if v.toIssued.1 then min 0 (z + max 0 v.toIssued.2) else 0) :=
  clip_eq v _

private theorem clip_mono : Monotone v.clip := by
  intro x y h
  unfold BufferReview.clip
  dsimp only
  split <;> split <;> first
    | exact max_le_max (min_le_min h le_rfl) le_rfl
    | exact max_le_max h le_rfl
    | exact min_le_min h le_rfl
    | exact h

private theorem clip_twice (x : ℝ) : v.clip (v.clip x) = v.clip x := by
  let a := max 0 v.toProposal.2
  let b := -(max 0 v.toIssued.2)
  let u := fun z => if v.toProposal.1 then min z a else z
  have h : b ≤ a := (neg_nonpos.mpr (le_max_left ..)).trans (le_max_left ..)
  let f := fun z => if v.toIssued.1 then max (u z) b else u z
  change f (f x) = f x
  unfold f u
  split_ifs
  · rw [min_eq_left (max_le (min_le_right ..) h), max_eq_left (le_max_right ..)]
  · exact max_eq_left (le_max_right ..)
  · exact min_eq_left (min_le_right ..)
  rfl

private theorem clip_lipschitz (x y : ℝ) : |v.clip x - v.clip y| ≤ |x-y| := by
  have lower (a b c : ℝ) : |max a c - max b c| ≤ |a-b| := by
    simpa only [sub_self, abs_zero, max_eq_left (abs_nonneg (a-b))] using
      abs_max_sub_max_le_max a c b c
  have upper (a b c : ℝ) : |min a c - min b c| ≤ |a-b| := by
    simpa only [sub_self, abs_zero, max_eq_left (abs_nonneg (a-b))] using
      abs_min_sub_min_le_max a c b c
  unfold BufferReview.clip
  dsimp only
  split_ifs
  · exact (lower ..).trans (upper ..)
  · exact lower ..
  · exact upper ..
  exact le_rfl

private theorem scale (ha : 0 ≤ v.additional) :
    (1 - v.survive) * (1 + v.additional) = 1 := by
  have h := (add_pos_of_pos_of_nonneg zero_lt_one ha).ne'
  change (1 - v.additional / (1 + v.additional)) * (1 + v.additional) = 1
  rw [sub_mul, one_mul, div_mul_cancel₀ _ h, add_sub_cancel_right]

/-- Closed form used by the evaluator. It includes both one-way
restrictions and does not approximate the number of future reviews. -/
theorem fixedPoint (ha : 0 ≤ v.additional) : v.step v.value = v.value := by
  let x := (1 + v.additional) * v.flow
  let y := v.clip x
  have eq : v.flow = (1 - v.survive) * x := by
    unfold x
    rw [← mul_assoc, scale v ha, one_mul]
  change v.clip (v.flow + v.survive * y) = y
  rw [eq]
  have h := survival v ha
  have idm : v.clip y = y := clip_twice v x
  have mono := clip_mono v
  rcases le_total x y with hxy|hyx
  · refine le_antisymm ((mono ?_).trans_eq idm) (mono (a := x) ?_)
    · linarith only [mul_le_mul_of_nonneg_left hxy (sub_nonneg.mpr h.2.le)]
    linarith only [mul_le_mul_of_nonneg_left hxy h.1]
  refine le_antisymm (mono (b := x) ?_) (idm.ge.trans (mono ?_))
  · linarith only [mul_le_mul_of_nonneg_left hyx h.1]
  linarith only [mul_le_mul_of_nonneg_left hyx (sub_nonneg.mpr h.2.le)]

theorem contraction (ha : 0 ≤ v.additional) (x y : ℝ) :
    |v.step x - v.step y| ≤ v.survive * |x-y| := by
  refine (clip_lipschitz v (v.flow + v.survive*x) (v.flow + v.survive*y)).trans_eq ?_
  rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg (survival v ha).1]

theorem iterate (ha : 0 ≤ v.additional) (x : ℝ) (n : ℕ) :
    |v.step^[n] x - v.value| ≤ v.survive ^ n * |x - v.value| := by
  induction n with
  | zero => rw [Function.iterate_zero_apply, pow_zero, one_mul]
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (survival v ha).1)
    simpa only [fixedPoint v ha] using contraction v ha (v.step^[n] x) v.value

/-- A one-review discrepancy is amplified by at most the expected
number of reviews, including the current one. -/
theorem defect (ha : 0 ≤ v.additional) (x : ℝ) :
    |x - v.value| ≤ (1 + v.additional) * |x - v.step x| := by
  have h := contraction v ha x v.value
  rw [fixedPoint v ha] at h
  have hd : (1-v.survive) * |x-v.value| ≤ |x-v.step x| := by
    linarith only [h, abs_sub_le x (v.step x) v.value]
  have hm := mul_le_mul_of_nonneg_left hd (add_nonneg zero_le_one ha)
  rwa [← mul_assoc, mul_comm _ (1-v.survive), scale v ha, one_mul] at hm

end Values

section Kernel

theorem descent [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (src dst : List (Fin R × ℝ)) :
    (bufferMove cfg p src dst).1 = true ↔ allowDownwardJump cfg p = true ∨
      ∀ r : Fin R, drainFloor p src r ≤ assocGet dst r 0 := by
  change (allowDownwardJump cfg p || (List.finRange R).all fun r =>
    decide (drainFloor p src r ≤ assocGet dst r 0)) = true ↔ _
  simp only [Bool.or_eq_true, List.all_eq_true, List.mem_finRange, forall_const, decide_eq_true_eq]

theorem hold_nonneg [WorldPrior ℝ] (p : DerivedParams ℝ) : 0 ≤ holdRounds p := by
  let x : ℝ := decisionRenewalRate * p.knobs.ermRoundDur
  let q := Real.exp (-x)
  let d := max (1-q) (x*q)
  change 0 ≤ if decide (0 < d) then q/d else 0
  split
  · exact div_nonneg (Real.exp_pos _).le (le_of_lt (of_decide_eq_true ‹_›))
  exact le_rfl

/-- The per-second price assigned to the estimate is the positive
part of the signed forecast, capped at the cost of silence. -/
theorem credit_eq (v : BufferReview ℝ) (M now : ℝ) :
    v.credit M now = max 0 (min M (v.gain now)) := by
  change max 0 (min M (- -v.gain now)) = _
  rw [neg_neg]

/-- Stopping the iteration after n reviews changes the assigned
positive price by at most the discounted terminal discrepancy.
The closed form used by the sender forecast avoids this error. -/
theorem iterate_credit (v : BufferReview ℝ) (ha : 0 ≤ v.additional) (M now x : ℝ) (n : ℕ) :
    |max 0 (min M (now + v.survive * v.step^[n] x)) - v.credit M now| ≤
      v.survive ^ (n+1) * |x - v.value| := by
  rw [credit_eq, pow_succ', mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (iterate v ha x n) (survival v ha).1)
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self,abs_zero,max_eq_right (abs_nonneg (_ : ℝ))]
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self,abs_zero,max_eq_right (abs_nonneg (_ : ℝ))]
  change |now + v.survive * v.step^[n] x - (now + v.survive * v.value)| ≤ _
  rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg (survival v ha).1]

/-- The public renewal hazard is used consistently by both parts of
the score. Before the opportunity to switch is applied, the geometric
sum includes the terminal reserve exactly once. This says nothing
about the realized lifetime at a data-dependent review. -/
theorem exit_once [WorldPrior ℝ] [DecidableEq H] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (hd : 0 < p.knobs.ermRoundDur) (old st : AlgState H R ℝ) (alt : List (Fin R × ℝ)) :
    let v := bufferReview cfg p old st alt
    let cost := fun lv => retentionReserve cfg p old.levels (fun r => assocGet lv r 0)
    v.survive = Real.exp (-(decisionRenewalRate * p.knobs.ermRoundDur)) ∧
      (1+v.additional) * v.exit = (cost st.levels - cost alt) / (max 1 R : ℕ) := by
  intro v cost
  let s := Real.exp (-(decisionRenewalRate * p.knobs.ermRoundDur))
  obtain ⟨hs,ha⟩ := Rise.duration p hd
  have h : 0 < 1-s := sub_pos.mpr hs.2
  have hn : (1+holdRounds p) * (1-s) = 1 := by
    rw [show holdRounds p = s/(1-s) from ha, add_mul, one_mul, div_mul_cancel₀ _ h.ne']
    exact sub_add_cancel _ _
  have ht : retentionShare p = 1-s := max_eq_right h.le
  constructor
  · change holdRounds p / (1 + holdRounds p) = s
    rw [div_eq_mul_inv, show (1+holdRounds p)⁻¹ = 1-s from inv_eq_of_mul_eq_one_right hn,
      show holdRounds p = s/(1-s) from ha, div_mul_cancel₀ _ h.ne']
  change (1+holdRounds p) * ((retentionShare p * cost st.levels -
    retentionShare p * cost alt) / (max 1 R : ℕ)) = _
  rw [ht, ← mul_sub, ← mul_div_assoc, ← mul_assoc, hn, one_mul]

end Kernel

open Unisono.Solutions.Adaptive.UnifiedBoundKernel
variable [pop : WorldPrior ℝ] [TimingSupport pop] [DecidableEq H]
  (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)
  [Fintype H]

local notation "cfg" => AlgConfig.ofDeployment dep
local notation "params" => tightParamsOfDeployment dep la c kn
local notation "M" => (c.missed : ℝ) * dep.rate

section Sender
variable (j : ℕ)

def reviewAt (p : UnifiedSpace H R) : BufferReview ℝ :=
  let u := retained dep la c (kn := kn) (view dep la c hk j p)
  bufferReview (cfg) (params) u.1 u.2 (timerProposal (cfg) (params) u.1 u.2)

/-- Neither the future nor the posterior is needed to compute this score. -/
def score (p : UnifiedSpace H R) : ℝ :=
  if active dep la c hk j p then
    (reviewAt dep la c hk j p).gain (prediction dep la c (kn := kn)
      (retained dep la c (kn := kn) (view dep la c hk j p)))
  else 0

theorem score_observable : Measurable[memory dep la c hk j] (score dep la c hk j) := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  let state := retained dep la c (kn := kn) ∘ view dep la c hk j
  have hm : Measurable[memory dep la c hk j] state := comap_measurable _
  exact Measurable.ite (active_observable dep la c hk j)
    ((measurable_bufferReview (cfg) (params)).comp hm) measurable_const

def estimate : Refill.Estimate dep la c hk where
  read b p := max 0 (min (M) (score dep la c hk b p))
  observable b := measurable_const.max (measurable_const.min (score_observable dep la c hk b))
  bounds b p := by
    refine ⟨le_max_left .., ?_⟩
    unfold score
    split
    · exact max_le (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le) (min_le_left ..)
    exact max_le le_rfl (min_le_right ..)

theorem estimate_spec (p : UnifiedSpace H R) :
    let v := reviewAt dep la c hk j p
    v.step v.value = v.value ∧
    (estimate dep la c hk).read j p = if active dep la c hk j p then
      v.credit (M) (readout dep la c hk j p) else 0 := by
  intro v
  refine ⟨fixedPoint v (hold_nonneg (params)), ?_⟩
  simp only [estimate, score, readout, credit_eq]
  split
  · rfl
  exact max_eq_left (min_le_right ..)

variable (L : ℝ≥0) (n : ℕ)

/-- The value lost by the sign of this forecast, on a fixed pair of
full continuations, separates compression from the prediction rule. -/
theorem selection (π τ : Policy dep la c kn) :
    let d := difference dep la c L n π τ
    let z := unifiedMeasure[d | history dep la c hk j]
    let r := unifiedMeasure[d | memory dep la c hk j]
    let y := score dep la c hk j
    opportunity z - (∫ p in prefer y, d p ∂unifiedMeasure) =
      (∫ p, wrongSign z r p ∂unifiedMeasure) + ∫ p, wrongSign r y p ∂unifiedMeasure := by
  intro d z r y
  have h := selection_error ((memory_le dep la c hk j).trans (history_le dep la c hk j))
    ((difference_memLp dep la c L n π τ).integrable (by norm_num))
    (score_observable dep la c hk j).stronglyMeasurable
  rw [← (compression dep la c hk j L n π τ).1, ← h, sub_add_sub_cancel]

end Sender

section Replay

open Selection (opportunity_integrable prefer_measurable opportunity_le)

omit [Fintype H] [DecidableEq H] pop in
private theorem signed_le {d y : UnifiedSpace H R → ℝ} {A : Set (UnifiedSpace H R)}
    {m : MeasurableSpace (UnifiedSpace H R)}
    (hu : m ≤ Prod.instMeasurableSpace) (ha : MeasurableSet[m] A)
    (hd : Integrable d unifiedMeasure) (hy : Integrable y unifiedMeasure)
    (hm : Measurable[m] y) (hn : ∀ p, 0 ≤ y p) :
    let r := unifiedMeasure[d | m]
    opportunity (r-y) - opportunity (-r) ≤
      (∫ p in Aᶜ, d p ∂unifiedMeasure) + opportunity (A.indicator (d-y)) := by
  intro r
  have hi : Integrable r unifiedMeasure := integrable_condExp
  have hhead : opportunity (r-y) - opportunity (-r) ≤
      (∫ p in Aᶜ, r p ∂unifiedMeasure) + opportunity (A.indicator (r-y)) := by
    unfold opportunity
    rw [← integral_indicator (hu _ ha.compl), ← integral_sub (opportunity_integrable (hi.sub hy))
      (opportunity_integrable hi.neg), ← integral_add (hi.indicator (hu _ ha.compl))
        (opportunity_integrable ((hi.sub hy).indicator (hu _ ha)))]
    refine integral_mono ((opportunity_integrable (hi.sub hy)).sub (opportunity_integrable hi.neg))
      ((hi.indicator (hu _ ha.compl)).add (opportunity_integrable ((hi.sub hy).indicator (hu _ ha))))
      fun p => ?_
    simp only [Pi.sub_apply, Pi.neg_apply]
    by_cases hp : p ∈ A
    · rw [Set.indicator_of_notMem (show p ∉ Aᶜ from fun h => h hp),
        zero_add,Set.indicator_of_mem hp]
      exact sub_le_self _ (le_max_left ..)
    rw [Set.indicator_of_mem (show p ∈ Aᶜ from hp), Set.indicator_of_notMem hp,
      max_self,add_zero]
    exact sub_le_iff_le_add.mpr (max_le (by linarith only [le_max_right 0 (-r p)])
      ((sub_le_self _ (hn p)).trans (le_add_of_nonneg_right (le_max_left ..))))
  rw [show (∫ p in Aᶜ, r p ∂unifiedMeasure) = _ from setIntegral_condExp hu hd ha.compl] at hhead
  refine hhead.trans (add_le_add le_rfl (le_trans (le_of_eq ?_)
    (opportunity_le hu ((hd.sub hy).indicator (hu _ ha)))))
  have he := condExp_sub hd hy m
  rw [condExp_of_stronglyMeasurable hu hm.stronglyMeasurable hy] at he
  apply integral_congr_ae
  filter_upwards [condExp_indicator (hd.sub hy) ha,he] with p hh hp
  rw [hh]
  by_cases h : p ∈ A
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, hp]
  rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]

variable (j : ℕ) (L : ℝ≥0) (n : ℕ) (e : ℝ≥0)
local notation "A" => prefer (score dep la c hk j)
local notation "Y" => Refill.scaled dep la c hk (estimate dep la c hk) j e
local notation "P" => Refill.predicted dep la c hk (estimate dep la c hk) j e

/-- Keep the signed effect where the sender forecast rejects the proposal.
Where the forecast accepts it, pay only the positive excess above its
credit. The cap by the total signed mean permits zero explained credit
if the proposal is harmful even where recommended. -/
def replay (π τ : Policy dep la c kn) : ℝ≥0∞ :=
  let d := difference dep la c L n π τ
  ENNReal.ofReal (min (∫ p, d p ∂unifiedMeasure)
    ((∫ p in (A)ᶜ, d p ∂unifiedMeasure) + opportunity ((A).indicator (d - (Y)))))

/-- This is the scalar payment used in each native replay. Apply
the minimum and positive part to the full-prior means, never to the
individual draws. -/
theorem replay_eq (π τ : Policy dep la c kn) :
    let d := difference dep la c L n π τ
    replay dep la c hk j L n e π τ = ENNReal.ofReal (min (∫ p, d p ∂unifiedMeasure)
      (∫ p, reviewResidual (score dep la c hk j p) ((Y) p) (d p) ∂unifiedMeasure)) := by
  intro d
  have hd := (difference_memLp dep la c L n π τ).integrable (by norm_num)
  have hu := (memory_le dep la c hk j).trans (history_le dep la c hk j)
  have ha := hu _ (prefer_measurable (score_observable dep la c hk j).stronglyMeasurable)
  have hy := Refill.scaled_integrable dep la c hk (estimate dep la c hk) j e
  have he : (∫ p in (A)ᶜ, d p ∂unifiedMeasure) + opportunity ((A).indicator (d - (Y))) =
      ∫ p, reviewResidual (score dep la c hk j p) ((Y) p) (d p) ∂unifiedMeasure := by
    unfold opportunity
    rw [← integral_indicator ha.compl, ← integral_add (hd.indicator ha.compl)
      (opportunity_integrable ((hd.sub hy).indicator ha))]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    change _ = if decide (0 < score dep la c hk j p) then max 0 (d p - (Y) p) else d p
    simp only [decide_eq_true_eq]
    split
    · next h =>
      have hp : p ∈ (A) := h
      rw [Set.indicator_of_notMem (show p ∉ (A)ᶜ from fun hn => hn hp),zero_add,
        Set.indicator_of_mem hp]
      rfl
    · next h =>
      have hp : p ∉ (A) := h
      rw [Set.indicator_of_mem (show p ∈ (A)ᶜ from hp),Set.indicator_of_notMem hp,max_self,add_zero]
  rw [← he]
  rfl

theorem replay_bounds (π τ : Policy dep la c kn) :
    replay dep la c hk j L n e π τ ∈ Set.Icc
      (Refill.shortfall dep la c hk (estimate dep la c hk) j L n e π τ)
      (price dep la c L n π.val - price dep la c L n τ.val) := by
  let d := difference dep la c L n π τ
  have hd := (difference_memLp dep la c L n π τ).integrable (by norm_num)
  have hu := (memory_le dep la c hk j).trans (history_le dep la c hk j)
  have ha := prefer_measurable (score_observable dep la c hk j).stronglyMeasurable
  have hy := Refill.scaled_integrable dep la c hk (estimate dep la c hk) j e
  have hm : Measurable[memory dep la c hk j] (Y) :=
    measurable_const.mul ((estimate dep la c hk).observable j)
  have hn (p) : 0 ≤ (Y) p := mul_nonneg e.coe_nonneg ((estimate dep la c hk).bounds j p).1
  have hl := (Refill.shortfall_bounds dep la c hk (estimate dep la c hk) j L n e π τ).1
  rw [price_sub] at hl
  unfold replay
  rw [ENNReal.ofReal_min,price_sub]
  exact ⟨le_min hl (ENNReal.ofReal_le_ofReal (signed_le hu ha hd hy hm hn)), min_le_left ..⟩

/-- The signed estimate is never larger than summing positive replay
errors. In particular it charges no net gain when the alternative loses
in expectation, even if it wins on some draws. -/
theorem replay_le_positive (π τ : Policy dep la c kn) :
    replay dep la c hk j L n e π τ ≤
      ENNReal.ofReal (opportunity (difference dep la c L n π τ - (Y))) := by
  let d := difference dep la c L n π τ
  have hd := (difference_memLp dep la c L n π τ).integrable (by norm_num)
  have hu := (memory_le dep la c hk j).trans (history_le dep la c hk j)
  have ha := hu _ (prefer_measurable (score_observable dep la c hk j).stronglyMeasurable)
  have hy := Refill.scaled_integrable dep la c hk (estimate dep la c hk) j e
  refine ENNReal.ofReal_le_ofReal ((min_le_right ..).trans ?_)
  unfold opportunity
  rw [← integral_indicator ha.compl, ← integral_add (hd.indicator ha.compl)
    (opportunity_integrable ((hd.sub hy).indicator ha))]
  refine integral_mono ((hd.indicator ha.compl).add
    (opportunity_integrable ((hd.sub hy).indicator ha))) (opportunity_integrable (hd.sub hy))
    fun p => ?_
  by_cases hp : p ∈ (A)
  · rw [Set.indicator_of_notMem (show p ∉ (A)ᶜ from fun h => h hp),
      zero_add,Set.indicator_of_mem hp]
  have he : (Y) p = 0 := by
    have ho : score dep la c hk j p ≤ 0 := le_of_not_gt hp
    change (e : ℝ) * max 0 (min (M) (score dep la c hk j p)) = 0
    rw [max_eq_left ((min_le_right ..).trans ho), mul_zero]
  rw [Set.indicator_of_mem (show p ∈ (A)ᶜ from hp),Set.indicator_of_notMem hp,max_self,
    add_zero,Pi.sub_apply,he,sub_zero]
  exact le_max_right ..

/-- Average the signed payments before optimizing over causal policies.
The two alternatives still have to realize the same prior history. -/
def replayTail : ℝ≥0∞ :=
  ⨆ τ, ⨆ _ : menu dep la c hk j τ, ⨅ π, ⨅ _ : fixed dep la c hk j π,
    replay dep la c hk j L n e π τ

theorem loss_mem :
    let t := replayTail dep la c hk j L n e
    loss dep la c hk j L n ∈ Set.Icc t (t + (P)) := by
  constructor
  · dsimp only [loss,replayTail,fullValue]
    simp only [ENNReal.sub_iInf]
    refine iSup_mono fun τ => iSup_mono fun _ => ?_
    have ht : price dep la c L n τ.val ≠ ⊤ :=
      ne_top_of_le_ne_top (cap_ne_top dep c L) (price_le_cap ..)
    simp_rw [← iInf_sub_finite _ ht]
    exact iInf_mono fun π => iInf_mono fun _ => (replay_bounds dep la c hk j L n e π τ).2
  refine (Refill.loss_bounds dep la c hk (estimate dep la c hk) j L n e).2.trans
    (add_le_add ?_ le_rfl)
  exact iSup_mono fun τ => iSup_mono fun _ => iInf_mono fun π => iInf_mono fun _ =>
    (replay_bounds dep la c hk j L n e π τ).1

/-- Restore the predicted credit inside the menu cost, before settling
with the receiver. No conditioning remains in the replay payments. -/
theorem parts_mem :
    let t := replayTail dep la c hk j L n e
    let d := residualBetween dep la c L n hk j
    parts dep la c hk j L n (t + (P)) ∈ Set.Icc d (d + (P)) := by
  have h := loss_mem dep la c hk j L n e
  rw [← parts_loss]
  exact parts_ineq ⟨h.2, add_le_add h.1 le_rfl⟩ _ _ _ _

end Replay

section Horizon
variable (L : ℝ≥0) (n : ℕ) (α : ℝ≥0)
local notation "B" => handoversThrough (cfg) n
local notation "e" => exposure dep kn (B) α
local notation "quote" => estimate dep la c hk

/-- Replace only the timer menu by its signed replay bound. All other
decisions and the joint settlement with the receiver are unchanged. -/
def reviewBound : ℝ≥0∞ :=
  initialLoss dep la c L n hk + ∑ j ∈ range (B),
    (senderLoss dep la c L n hk j + parts dep la c hk j L n
      (replayTail dep la c hk j L n (e) + Refill.predicted dep la c hk (quote) j (e)))

theorem reviewBound_mem :
    let d := residualDecisions dep la c L n hk
    reviewBound dep la c hk L n α ∈ Set.Icc d (d + ENNReal.ofReal ((α : ℝ) * (M))) := by
  dsimp only [reviewBound,residualDecisions]
  constructor
  · exact add_le_add le_rfl (sum_le_sum fun j _ => add_le_add le_rfl
      (parts_mem dep la c hk j L n (e)).1)
  refine le_trans ?_ (add_le_add le_rfl (Refill.predicted_uniform dep la c hk (quote) (B) α))
  rw [add_assoc, ← sum_add_distrib]
  refine add_le_add le_rfl (sum_le_sum fun j _ => ?_)
  rw [add_assoc]
  exact add_le_add le_rfl (parts_mem dep la c hk j L n (e)).2

/-- The actual comparator uses the same full prior and arbitrary
admissible continuations. The forecast only changes how the timer
term is priced. No smallness of its posterior error is assumed. -/
theorem excess_le_review {Msg : Type} {τ : CodedSolution H R Msg}
    (hτ : UnifiedCompared dep la c kn.speedBound Msg τ) (a : ℝ≥0) :
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun l => limsup (fun i => reviewBound dep la c hk l i a) atTop +
      (c.roughness * ENNReal.ofReal (tightSmoothRoughRate dep la c kn) +
        Decision.rate dep la c hk)) atTop := by
  refine (excess_le_receiver_decisions dep la c hk hτ).trans ?_
  exact liminf_le_liminf (Eventually.of_forall fun l => add_le_add
    (limsup_le_limsup (Eventually.of_forall fun i => (reviewBound_mem dep la c hk l i a).1)) le_rfl)

end Horizon

end Unisono.Solutions.Tight.Bellman.Timer.Review
