-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Kernel
public import Unisono.Bellman.Savings
public import Unisono.Solutions.Adaptive.UnifiedTightBlockLoss
import Unisono.Solutions.Adaptive.UnifiedTightDecomp

/-!
# Playback availability and exactly priced missed samples

Relax the receiver to a binary choice at each output. A closed slot forces
silence. Compare the common callback constraints with the tighter mask of
the implemented receiver. Only the former is a relaxation for every policy.
The latter is a decomposition of this particular playback, not an assumption
that opportunities would stay fixed after changing a receiver decision.
-/

@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel

namespace Gap
variable (m : ℝ) (closed : ℕ → Bool) (N : ℕ)

def previous (p : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | k+1 => p k

def occurrences (N : ℕ) (p : ℕ → Bool) : ℝ :=
  ∑ k ∈ range N, if p k then (1 : ℝ) else 0

def withoutDelivery (closed missing : ℕ → Bool) (k : ℕ) : Bool :=
  closed k && !missing k

/-- The binary relaxation prices only the slots that must be silent. -/
def optimum : ℝ := m * occurrences N closed

/-- x (k+1) indicates playing at slot k. -/
def feasible (x : ℕ → Bool) : Prop :=
  x 0 = false ∧ ∀ k < N, closed k → x (k+1) = false

def charge (y : Bool) : ℝ := if y then 0 else m

def paid (x : ℕ → Bool) : ℝ := ∑ k ∈ range N, charge m (x (k+1))

variable {m}

theorem optimum_nonneg (hm : 0 ≤ m) : 0 ≤ optimum m closed N :=
  mul_nonneg hm (sum_nonneg fun _ _ => by split <;> norm_num)

theorem optimum_le (hm : 0 ≤ m) {x : ℕ → Bool} (hx : feasible closed N x) :
    optimum m closed N ≤ paid m N x := by
  rw [optimum,occurrences,mul_sum]
  refine sum_le_sum fun k hk => ?_
  by_cases hc : closed k
  · rw [ite_eq_left hc,mul_one,charge,hx.2 _ (mem_range.mp hk) hc,ite_eq_right Bool.false_ne_true]
  · rw [ite_eq_right hc,mul_zero,charge]
    split <;> first | exact le_rfl | exact hm

/-- Playing every open slot attains the relaxation for every nonnegative
miss price. The number of runs in the window has no effect. -/
theorem isLeast (hm : 0 ≤ m) :
    IsLeast (paid m N '' {x | feasible closed N x}) (optimum m closed N) := by
  let x := previous fun k => !closed k
  refine ⟨⟨x,⟨rfl,fun k _ h => by simp only [x,previous,h,Bool.not_true]⟩,?_⟩,?_⟩
  · rw [optimum,occurrences,mul_sum]
    refine sum_congr rfl fun k _ => ?_
    cases h : closed k <;> simp [charge,x,previous,h]
  · rintro _ ⟨x,hx,rfl⟩
    exact optimum_le closed N hm hx

theorem optimum_mono (hm : 0 ≤ m) {a b : ℕ → Bool} (h : ∀ k, a k → b k) :
    optimum m a N ≤ optimum m b N := by
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_) hm
  by_cases ha : a k
  · rw [ite_eq_left ha,ite_eq_left (h k ha)]
  · rw [ite_eq_right ha]
    split <;> norm_num

/-- Removing a known subset of closures saves the price of that subset
exactly. Intersecting causes must be combined before counting slots. -/
theorem delivery_eq (missing : ℕ → Bool) (sub : ∀ k, missing k → closed k) :
    optimum m closed N - optimum m (withoutDelivery closed missing) N =
      m * occurrences N missing := by
  rw [optimum,optimum,← mul_sub]
  unfold occurrences
  rw [← sum_sub_distrib]
  refine congrArg (m * ·) (sum_congr rfl fun k _ => ?_)
  by_cases h : missing k
  · simp [withoutDelivery,h,sub k h]
  · simp [withoutDelivery,h]

def state (f : ℕ → Option ℝ) : ℕ → Bool
  | 0 => false
  | k+1 => (f k).isSome

def bill (m : ℝ) (f : ℕ → Option ℝ) : ℝ := m * ∑ k ∈ range N, (missedAt f k : ℝ)

theorem bill_eq (m : ℝ) (f : ℕ → Option ℝ) :
    bill N m f = paid m N (state f) + m * skips N f := by
  rw [bill,missed_eq,mul_add,paid,mutes,mul_sum]
  refine congrArg (· + m * skips N f) (sum_congr rfl fun k _ => ?_)
  cases h : f k <;> simp [charge,state,mute,h]

theorem optimum_le_bill (hm : 0 ≤ m) {f : ℕ → Option ℝ}
    (hf : ∀ k, closed k → f k = none) :
    optimum m closed N ≤ bill N m f := by
  have hx : feasible closed N (state f) :=
    ⟨rfl,fun k _ h => by rw [state,hf k h]; rfl⟩
  rw [bill_eq]
  exact (optimum_le closed N hm hx).trans (le_add_of_nonneg_right
    (mul_nonneg hm (sum_nonneg fun _ _ => by split <;> positivity)))

end Gap

set_option linter.concreteInstances false
variable {H : Type} {R : ℕ} [pop : WorldPrior ℝ] [TimingSupport pop] [DecidableEq H]
  (dep : Deployment H R) (la : ℕ+) (c : Weights)
  {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)

local notation "W" => unifiedWorld dep
local notation "S" => unifiedTightSolution dep la c kn

/-- A compulsory mute includes equality at the device callback. -/
def callbackClosed (d : PlaybackDevice) (k : ℕ) : Bool :=
  decide (d.out k ≤ d.asked (d.blockOf k))

omit pop in
theorem callbackClosed_none {M : Type} (τ : CodedSolution H R M)
    (w : World H R) (r : Fin R) (k : ℕ) (h : callbackClosed (w.speaker r) k) :
    τ.plays w la r k = none :=
  τ.plays_eq_none_of_out_le w la ((w.speaker r).mem_blockOf k) (of_decide_eq_true h)

def callbackValue (T : Time) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  (R : ℝ≥0∞)⁻¹ * ∑ r, ENNReal.ofReal
    (Gap.optimum c.missed (callbackClosed ((W p).speaker r))
      (speakerSampleCount dep p r T))

def serviceCost (w : World H R) (f : Fin R → ℕ → Option ℝ) (T : Time) : ℝ≥0∞ :=
  c.missed * w.accruedOutputs (fun r k => (missedAt (f r) k : ℝ≥0∞)) T

theorem serviceCost_eq (T : Time) (p : UnifiedSpace H R) (f : Fin R → ℕ → Option ℝ) :
    serviceCost c (W p) f T = (R : ℝ≥0∞)⁻¹ * ∑ r, ENNReal.ofReal
      (Gap.bill (speakerSampleCount dep p r T) c.missed (f r)) := by
  have ho := unifiedWorld_output_exists dep p T
  rw [serviceCost,World.accruedOutputs_eq_sum _ _ ho,mul_left_comm,mul_sum]
  congr 1
  refine sum_congr rfl fun r _ => ?_
  rw [Gap.bill,ENNReal.ofReal_mul c.missed.coe_nonneg]
  simp only [ENNReal.ofReal_coe_nnreal,← Nat.cast_sum, ENNReal.ofReal_natCast]
  rfl

/-- This part is common to all network policies. It does not require
a speed constraint or any success assumption on the live receiver. -/
theorem callbackValue_le {M : Type} (τ : CodedSolution H R M) (T : Time) (p : UnifiedSpace H R) :
    callbackValue dep c T p ≤ serviceCost c (W p) (τ.plays (W p) la) T := by
  rw [serviceCost_eq]
  exact mul_le_mul_right (sum_le_sum fun r _ => ENNReal.ofReal_le_ofReal
    (Gap.optimum_le_bill _ _ c.missed.coe_nonneg
      (callbackClosed_none la τ (W p) r))) _

variable [Fintype H]

def receiverClosed (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) : Bool :=
  decide ((outputCheck dep la c hk p r k).minimum = 1)

theorem receiverClosed_iff (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) :
    receiverClosed dep la c hk p r k ↔ (S).plays (W p) la r k = none := by
  simp only [receiverClosed,InputCheck.mute_eq (outputCheck_agrees dep la c hk p r k),
    decide_eq_true_eq]
  split <;> simp_all only [Nat.zero_ne_one]

/-- Value lost by imposing the implemented receiver's actual rejections
on top of compulsory callback silence. Includes unreceived audio, clock
admission, feedback and timing guards. It is not all recoverable. -/
def opportunityLoss (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) : ℝ :=
  Gap.optimum c.missed (receiverClosed dep la c hk p r) K -
  Gap.optimum c.missed (callbackClosed ((W p).speaker r)) K

theorem opportunityLoss_nonneg (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) :
    0 ≤ opportunityLoss dep la c hk p r K :=
  sub_nonneg.mpr (Gap.optimum_mono K c.missed.coe_nonneg
    (fun k h => (receiverClosed_iff dep la c hk p r k).mpr
      (callbackClosed_none la (S) (W p) r k h)))

/-- The exact miss bill separates deadline failures, other mutes and
frames skipped or repeated beyond those already missed in gaps. -/
theorem receiver_service_eq (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) :
    let f := (S).plays (W p) la r
    Gap.bill K c.missed f =
      Gap.optimum c.missed (callbackClosed ((W p).speaker r)) K +
      opportunityLoss dep la c hk p r K + c.missed * Gap.skips K f := by
  intro f
  rw [Gap.bill_eq,opportunityLoss,add_sub_cancel]
  refine congrArg (· + _) ?_
  rw [Gap.optimum,Gap.occurrences,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have he : receiverClosed dep la c hk p r k ↔ f k = none := receiverClosed_iff dep la c hk p r k
  simp only [he,Gap.charge,Gap.state]
  by_cases hz : f k = none <;> simp [hz,Option.isSome_iff_ne_none]

/-- The rate keeps the actual missed samples, including skipped
frames at restarts. Subtract only the compulsory binary cost. -/
def serviceExcess (T : Time) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  serviceCost c (W p) ((S).plays (W p) la) T - callbackValue dep c T p

def serviceExcessRate : ℝ≥0∞ :=
  longRun fun T => ∫⁻ p, serviceExcess dep la c (kn := kn) T p ∂unifiedMeasure

omit [Fintype H] in
theorem callbackClosed_set (r : Fin R) (k : ℕ) :
    MeasurableSet {p : UnifiedSpace H R | callbackClosed ((W p).speaker r) k} := by
    have hw := Adaptive.Unified.unifiedWorld_measurableWorld dep
    have ha : Measurable fun p : UnifiedSpace H R =>
        ((W p).speaker r).asked (((W p).speaker r).blockOf k) := by
      refine Measurable.find (f := fun b p => ((W p).speaker r).asked b)
        (p := fun b p => k ∈ ((W p).speaker r).block b) (hw.asked r) ?_
        (fun p => ((W p).speaker r).exists_block k)
      intro b
      let B := dep.devBlockSize (some (dep.device r))
      exact MeasurableSet.const (k ∈ List.range' (b*B) ((b+1)*B-b*B))
    simp only [callbackClosed,decide_eq_true_eq]
    exact measurableSet_le (hw.out r k) ha

omit pop [DecidableEq H] [Fintype H] in
theorem Gap.optimum_measurable {z : UnifiedSpace H R → ℕ → Bool}
    (hz : ∀ i, MeasurableSet {p | z p i}) (n : ℕ) :
    Measurable (fun p => Gap.optimum c.missed (z p) n) :=
  measurable_const.mul (Finset.measurable_sum _ fun k _ =>
    Measurable.ite (hz k) measurable_const measurable_const)

omit [Fintype H] in
theorem measurable_callbackValue (T : Time) :
    Measurable (callbackValue dep c T) := by
  have hw := Adaptive.Unified.unifiedWorld_measurableWorld dep
  refine measurable_const.mul (Finset.measurable_sum _ fun r _ => Measurable.ennreal_ofReal ?_)
  let gate := fun p : UnifiedSpace H R => callbackClosed ((W p).speaker r)
  exact Measurable.find (f := fun n p => Gap.optimum c.missed (gate p) n)
    (p := fun n p => T ≤ ((W p).speaker r).out n) (fun n =>
      Gap.optimum_measurable c (z := gate) (callbackClosed_set dep r) n)
    (fun n => measurableSet_le measurable_const (hw.out r n)) (fun p => exists_out_ge dep p r T)

theorem serviceExcess_measurable (T : Time) :
    Measurable (serviceExcess dep la c (kn := kn) T) := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  have h := Adaptive.Unified.measurable_accruedCost_of_world
    (Adaptive.Unified.unifiedWorld_measurableWorld dep)
    (unifiedTightSolution_codedMeasurable dep la c kn) la
    { c with sync := 0, latency := 0, tracking := 0, roughness := 0 } T
  simp only [World.accruedCost,ENNReal.coe_zero,zero_mul,zero_add] at h
  exact h.sub (measurable_callbackValue dep c T)

/-- Unforced mutes and extra skipped or repeated frames. -/
def receiverLossAt (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) : ℝ :=
  let f := (S).plays (W p) la r
  opportunityLoss dep la c hk p r K +
    c.missed * Gap.skips K f

def receiverLossPrefix (T : Time) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  (R : ℝ≥0∞)⁻¹ * ∑ r, ENNReal.ofReal
    (receiverLossAt dep la c hk p r (speakerSampleCount dep p r T))

theorem receiverLossAt_nonneg (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) :
    0 ≤ receiverLossAt dep la c hk p r K :=
  add_nonneg (opportunityLoss_nonneg dep la c hk p r K)
    (mul_nonneg c.missed.coe_nonneg (sum_nonneg fun _ _ => by split <;> positivity))

/-- No terminal correction is needed, even on a single finite prefix. -/
theorem serviceExcess_eq (T : Time) (p : UnifiedSpace H R) :
    serviceExcess dep la c (kn := kn) T p = receiverLossPrefix dep la c hk T p := by
  have hf : callbackValue dep c T p ≠ ⊤ := by
    by_cases hr : R = 0
    · subst R
      simp [callbackValue]
    · exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by exact_mod_cast hr))
        (ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top)
  have hb : serviceCost c (W p) ((S).plays (W p) la) T =
      receiverLossPrefix dep la c hk T p + callbackValue dep c T p := by
    rw [serviceCost_eq]
    unfold receiverLossPrefix callbackValue
    rw [← mul_add,← sum_add_distrib]
    refine congrArg _ (sum_congr rfl fun r _ => ?_)
    rw [← ENNReal.ofReal_add (receiverLossAt_nonneg dep la c hk p r _)
      (Gap.optimum_nonneg _ _ c.missed.coe_nonneg), receiver_service_eq dep la c hk]
    congr 1
    unfold receiverLossAt
    ring
  rw [serviceExcess,hb,ENNReal.add_sub_cancel_right hf]

omit [Fintype H] [DecidableEq H] pop in
/-- A finite one-off cost is free in the full-prior long-run rate. -/
theorem rate_le_of_prefix {f g : Time → UnifiedSpace H R → ℝ≥0∞}
    {e : ℝ≥0∞} (he : e ≠ ⊤) (h : ∀ t p, f t p ≤ g t p + e) :
    (longRun fun t => ∫⁻ p, f t p ∂unifiedMeasure) ≤
    (longRun fun t => ∫⁻ p, g t p ∂unifiedMeasure) := by
  have hz : longRun (fun _ => e) = 0 := by
    unfold longRun
    simpa only [ENNReal.div_top] using (ENNReal.Tendsto.const_div
      ENNReal.tendsto_ofReal_atTop (Or.inr he)).limsup_eq
  refine le_trans ?_ ((Adaptive.Unified.longRun_add_le
    (fun t => ∫⁻ p, g t p ∂unifiedMeasure) (fun _ => e)).trans_eq (by rw [hz,add_zero]))
  refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
  exact (lintegral_mono (h t)).trans_eq (by
    rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one])

theorem serviceExcessRate_eq :
    serviceExcessRate dep la c (kn := kn) =
      longRun fun T => ∫⁻ p, receiverLossPrefix dep la c hk T p ∂unifiedMeasure := by
  simp_rw [serviceExcessRate,serviceExcess_eq dep la c hk]

/-- The loss on a slot above the compulsory callback floor.
Silence costs exactly one miss on any timely slot. -/
def slotLoss (T : Time) (r : Fin R) (k : ℕ) (p : UnifiedSpace H R) : ℝ :=
  if k < speakerSampleCount dep p r T then
    if callbackClosed ((W p).speaker r) k then 0
    else Gap.charge c.missed (Gap.state ((S).plays (W p) la r) (k+1))
  else 0

omit [Fintype H] in
theorem slotLoss_eq (T : Time) (r : Fin R) (k : ℕ) (p : UnifiedSpace H R) :
    slotLoss dep la c (kn := kn) T r k p =
      if k < speakerSampleCount dep p r T ∧ callbackClosed ((W p).speaker r) k = false then
        if Gap.state ((S).plays (W p) la r) (k+1) then 0 else (c.missed : ℝ)
      else 0 := by
  simp only [slotLoss,Gap.charge,ite_and,Bool.eq_false_iff,ite_not]

omit [Fintype H] in
theorem slotLoss_mem (T : Time) (r : Fin R) (k : ℕ) (p : UnifiedSpace H R) :
    slotLoss dep la c (kn := kn) T r k p ∈ Set.Icc 0 (c.missed : ℝ) := by
  rw [slotLoss_eq]
  split_ifs <;> constructor <;> first | exact le_rfl | exact c.missed.coe_nonneg

open scoped Unisono.Spec.Streaming.RunMeasurable Unisono.Solutions.Adaptive in
theorem state_true (r : Fin R) (k : ℕ) :
    MeasurableSet {p | Gap.state ((S).plays (W p) la r) k} := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  obtain ⟨a,g,ha,_,h⟩ := Adaptive.Unified.measurable_codedPlays_of_world
    (Adaptive.Unified.unifiedWorld_measurableWorld dep)
    (unifiedTightSolution_codedMeasurable dep la c kn) la
  cases k with
  | zero => simp [Gap.state]
  | succ k =>
    convert ha r k using 1
    ext p
    simp only [Set.mem_ofPred_eq,Gap.state,h,Streaming.playsSG]
    split <;> simp_all

omit [Fintype H] in
theorem slotInputs_measurable (T : Time) (r : Fin R) (k : ℕ) :
    MeasurableSet {p : UnifiedSpace H R | k < speakerSampleCount dep p r T ∧
      callbackClosed ((W p).speaker r) k = false} := by
  let gate := fun p : UnifiedSpace H R => callbackClosed ((W p).speaker r)
  have hw := Adaptive.Unified.unifiedWorld_measurableWorld dep
  have hn : Measurable fun p => speakerSampleCount dep p r T :=
    measurable_find (p := fun p n => T ≤ ((W p).speaker r).out n)
      (fun p => exists_out_ge dep p r T) (fun n => measurableSet_le measurable_const (hw.out r n))
  have hz : MeasurableSet {p : UnifiedSpace H R | gate p k = false} := by
    simpa only [gate,Set.compl_ofPred,Bool.not_eq_true] using (callbackClosed_set dep r k).compl
  exact (measurableSet_lt (measurable_const (a := k)) hn).inter hz

private theorem slotLoss_measurable (T : Time) (r : Fin R) (k : ℕ) :
    Measurable (slotLoss dep la c (kn := kn) T r k) := by
  simp only [show slotLoss dep la c (kn := kn) T r k = _ from
    funext (slotLoss_eq dep la c (kn := kn) T r k)]
  have hs := state_true dep la c (kn := kn) r
  exact Measurable.ite (slotInputs_measurable dep T r k)
    (Measurable.ite (hs (k+1)) measurable_const measurable_const) measurable_const

theorem slotLoss_memLp (T : Time) (r : Fin R) (k : ℕ) :
    MemLp (slotLoss dep la c (kn := kn) T r k) 2 unifiedMeasure := by
  have hm := slotLoss_measurable dep la c (kn := kn) T r k
  exact MemLp.of_bound hm.aestronglyMeasurable (c.missed : ℝ)
    (Eventually.of_forall fun p => by
      have h := slotLoss_mem dep la c (kn := kn) T r k p
      rw [Real.norm_eq_abs,abs_of_nonneg h.1]
      exact h.2)

theorem receiverLossAt_eq_slots (T : Time) (p : UnifiedSpace H R) (r : Fin R) :
    let K := speakerSampleCount dep p r T
    let f := (S).plays (W p) la r
    receiverLossAt dep la c hk p r K =
      (∑ k ∈ range K, slotLoss dep la c (kn := kn) T r k p) + c.missed * Gap.skips K f := by
  intro K f
  refine congrArg (· + (c.missed : ℝ) * Gap.skips K f) ?_
  rw [opportunityLoss, Gap.optimum,Gap.optimum,← mul_sub]
  unfold Gap.occurrences
  rw [← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun k hk' => ?_
  rw [slotLoss,ite_eq_left (mem_range.mp hk')]
  by_cases h : callbackClosed ((W p).speaker r) k
  · rw [ite_eq_left ((receiverClosed_iff dep la c hk p r k).mpr
      (callbackClosed_none la (S) (W p) r k h)),ite_eq_left h,ite_eq_left h,sub_self,mul_zero]
  · simp only [ite_eq_right h,sub_zero,Gap.charge,Gap.state,receiverClosed_iff]
    by_cases hz : (S).plays (W p) la r k = none <;> simp [hz,Option.isSome_iff_ne_none]

/-- Skips beyond the silent slots already paid for. -/
def skipPrefix (T : Time) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  (R : ℝ≥0∞)⁻¹ * ∑ r, ENNReal.ofReal ((c.missed : ℝ) *
    Gap.skips (speakerSampleCount dep p r T) ((S).plays (W p) la r))

/-- Sum signed mean prediction errors only after converting everything
to actual output slots. No deterministic bound on device startup or
interchange of the infinite horizon and an expectation is needed. -/
theorem receiverLossPrefix_integral (T : Time) :
    (∫⁻ p, receiverLossPrefix dep la c hk T p ∂unifiedMeasure) =
      (R : ℝ≥0∞)⁻¹ * (∑ r, ∑' k, ENNReal.ofReal
        (∫ p, slotLoss dep la c (kn := kn) T r k p ∂unifiedMeasure)) +
      ∫⁻ p, skipPrefix dep la c (kn := kn) T p ∂unifiedMeasure := by
  let f := slotLoss dep la c (kn := kn) T
  let q := fun r k p => ENNReal.ofReal (f r k p)
  have hq (r k) : Measurable (q r k) := (slotLoss_measurable dep la c T r k).ennreal_ofReal
  have hs : Measurable fun p => ∑ r, ∑' k, q r k p :=
    Finset.measurable_sum _ fun r _ => Measurable.tsum (L := .unconditional ℕ) (hq r)
  have he (p) : receiverLossPrefix dep la c hk T p =
      (R : ℝ≥0∞)⁻¹ * (∑ r, ∑' k, q r k p) + skipPrefix dep la c (kn := kn) T p := by
    rw [receiverLossPrefix,skipPrefix,← mul_add,← sum_add_distrib]
    refine congrArg _ (sum_congr rfl fun r _ => ?_)
    let K := speakerSampleCount dep p r T
    have h0 (k : ℕ) : 0 ≤ f r k p := (slotLoss_mem dep la c (kn := kn) T r k p).1
    have hx (k : ℕ) (h : k ∉ range K) : q r k p = 0 := by
      unfold q f slotLoss
      rw [ite_eq_right (show ¬ k < K from mt mem_range.mpr h),ENNReal.ofReal_zero]
    rw [receiverLossAt_eq_slots,tsum_eq_sum hx]
    have hn : 0 ≤ Gap.skips K ((S).plays (W p) la r) :=
      sum_nonneg fun _ _ => by split <;> positivity
    rw [ENNReal.ofReal_add (sum_nonneg fun k _ => h0 k)
      (mul_nonneg c.missed.coe_nonneg hn),ENNReal.ofReal_sum_of_nonneg (fun k _ => h0 k)]
  have hs' : Measurable fun p => (R : ℝ≥0∞)⁻¹ * ∑ r, ∑' k, q r k p := measurable_const.mul hs
  rw [lintegral_congr he,lintegral_add_left hs',
    lintegral_const_mul _ hs,lintegral_finsetSum _ (fun r _ => Measurable.tsum (L := .unconditional ℕ) (hq r))]
  refine congrArg (· + _) (congrArg _ (sum_congr rfl fun r _ => ?_))
  rw [lintegral_tsum fun k => (hq r k).aemeasurable]
  exact tsum_congr fun k => (ofReal_integral_eq_lintegral_ofReal
    ((slotLoss_memLp dep la c (kn := kn) T r k).integrable (by norm_num))
    (Eventually.of_forall fun p => (slotLoss_mem dep la c (kn := kn) T r k p).1)).symm

/-! ## Direct price of unavailable audio -/

/-- For a network speaker use the receipt of the requested blocks
at the commanded grid deadline, with the actual early and slack
adjustments. Local and remote equality at the callback differ. -/
def missingWindow (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) : Bool :=
  if dep.host r = dep.sender then decide ((outputCheck dep la c hk p r k).delivery = 1)
  else
    let s := outputService dep la c hk p r k
    decide (s.gridMiss + s.early - s.slack = 1)

theorem missingWindow_iff (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) :
    missingWindow dep la c hk p r k ↔
      outputCheck dep la c hk p r k = .fresh (some .delivery) := by
  have h (a : InputCheck) : a.delivery = 1 ↔ a = .fresh (some .delivery) := by
    cases a with
    | fresh q => simp [InputCheck.delivery]
    | _ => decide
  unfold missingWindow
  split
  · exact decide_eq_true_iff.trans (h _)
  next hr =>
    dsimp only
    rw [← outputService_remote_eq dep la c hk p r k hr]
    exact decide_eq_true_iff.trans (h _)

private theorem missingWindow_closed (p : UnifiedSpace H R) (r : Fin R) (k : ℕ)
    (h : missingWindow dep la c hk p r k) : receiverClosed dep la c hk p r k := by
  rw [receiverClosed, (missingWindow_iff dep la c hk p r k).mp h]
  rfl

omit [Fintype H] pop in
/-- On the old side of the boundary the candidate is too late. At the
boundary and on its new side it is too early. This excludes *every*
position, including retries, regardless of cache and velocity. -/
theorem switchGuardGap_rejects (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (h : H) (st : AlgState H R ℝ) (r : Fin R) (orig : ℝ) (k ref : ℕ) (read targetLatency : ℝ)
    (hr : 0 < cfg.rate) (hc : st.capRef = some (ref,read,targetLatency))
    (hx : switchGuardGap cfg p h st r orig k = true) (x : ℝ) :
    stepAskedGuard cfg p h st r orig ref read k x = false := by
  let old := sMax s0 (sMin (assocGet st.prevLevels r s0) p.knobs.maxLat)
  let next := sMax s0 (sMin (assocGet st.levels r s0) p.knobs.maxLat)
  let gate := p.knobs.lqrGateFrac * p.syncErrGate
  let sp := stepAskedSyncPair cfg h st orig
  let out := sp.1 + sp.2 * (k * (1 / cfg.rate))
  let age := fun y : ℝ => out - (read + (y - ref) * (1 / cfg.rate))
  let sw : ℝ := st.switchFrame
  simp only [switchGuardGap,hc,Bool.and_eq_true] at hx
  have h₁ : old + gate < age sw := of_decide_eq_true hx.1
  have h₂ : age sw < next - gate := of_decide_eq_true hx.2
  have ha : Antitone age := fun _ _ he => sub_le_sub_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (sub_le_sub he le_rfl)
      (one_div_nonneg.mpr hr.le))) _
  apply Bool.eq_false_iff.mpr
  intro hg
  simp only [stepAskedGuard,Bool.and_eq_true] at hg
  have ht : |age x - (if AlgScalar.lt x sw then old else next)| ≤ gate :=
    of_decide_eq_true hg.2.1.1.2
  split at ht
  next hl =>
    have hle := ha (le_of_lt (show x < sw from of_decide_eq_true hl))
    linarith only [hle,h₁,(abs_le.mp ht).2]
  next hl =>
    have hle := ha (le_of_not_gt (of_decide_eq_false (Bool.eq_false_iff.mpr hl) : ¬x < sw))
    linarith only [hle,h₂,(abs_le.mp ht).1]

omit [Fintype H] pop in
private theorem switchGuardGap_mute (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (h : H)
    (st : AlgState H R ℝ) (now : ℝ) (r : Fin R) (orig : ℝ) (k : ℕ)
    (hr : 0 < cfg.rate) (hx : switchGuardGap cfg p h st r orig k = true)
    (delivered : ℝ → Bool) (last : Option (PlayMemory ℝ)) :
    (InputCheck.fresh (freshMuteAt cfg p h st now r orig delivered last k)).minimum = 1 := by
  unfold freshMuteAt
  split
  · cases hc : st.capRef with
    | none => rfl
    | some val =>
      obtain ⟨ref, read, targetLatency⟩ := val
      let guard := stepAskedGuard cfg p h st r orig ref read k
      let target := stepAskedTarget cfg p h st r orig ref read k
      have raw := switchGuardGap_rejects cfg p h st r orig k ref read targetLatency hr hc hx
      have hg (x : ℝ) : guard x = false := by
        exact raw x
      have hn : availablePosition p.knobs.speedBound p.playout target last k guard = none := by
        unfold availablePosition
        cases he : (playSampleStep p.knobs.speedBound p.playout guard target last k).2 with
        | none => rfl
        | some x =>
          have hp := playSampleStep_guard_true guard target last k he
          exact absurd hp (Bool.eq_false_iff.mp (hg x))
      change (InputCheck.fresh (candidateFailure p.knobs.speedBound p.playout target last k
        (candPlayableK p.lookahead st.held) delivered guard)).minimum = 1
      unfold candidateFailure
      split
      · rename_i x _
        rw [hn,show guard x = false from hg x]
        rfl
      · split_ifs <;> rfl
  · rfl

/-- Use the inputs available at the receiver's request. A late callback
or a stale clock is accounted for separately. No delivery event or actual
play is used to predict this rejection. -/
def switchWindow (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) : Bool :=
  let w := W p
  let d := w.speaker r
  let b := d.blockOf k
  let n := Classical.choose (unifiedTightSolution_exists_asked_step dep la c hk p la r b)
  let h := dep.host r
  let cfg := AlgConfig.ofDeployment dep
  let params := tightParamsOfDeployment dep la c kn
  let st := tightHostStateAt dep la c kn w la h n
  let now := (w.clock h).read (d.asked b)
  let orig := stepAskedOrig1 cfg params st now r (d.block b) (d.reported b)
  decide (d.asked b < d.out k) && syncIsFresh cfg params.knobs h st now &&
    switchGuardGap cfg params h st r orig k

theorem switchWindow_closed (p : UnifiedSpace H R) (r : Fin R) (k : ℕ)
    (h : switchWindow dep la c hk p r k) : receiverClosed dep la c hk p r k := by
  simp only [switchWindow,Bool.and_eq_true,decide_eq_true_eq] at h
  unfold receiverClosed outputCheck checkRequested
  dsimp only
  rw [ite_eq_left h.1.1, checkBlock, ite_eq_left h.1.2]
  apply decide_eq_true
  exact switchGuardGap_mute _ _ _ _ _ _ _ _ dep.rate_pos h.2 _ _

omit [Fintype H] [DecidableEq H] pop in
private theorem reachable_start {u x : ℝ} {ctrl : Playout ℝ} {k : ℕ}
    {last : Option (PlayMemory ℝ)} {raw : ℝ → Bool}
    (hn : 0 ≤ x) (hr : ∀ a, last = some a → k ≠ a.1+1 ∧ a.2.1 + (1+u) ≤ x ∧
      x ≤ a.2.1 + ((k-a.1 : ℕ) : ℝ) * (1+u) + jumpRoom ctrl a.2.2.2 (k-a.1))
    (hg : raw x) : (playSampleStep u ctrl raw x last k).2.isSome := by
  cases last with
  | none =>
    have ht : ¬AlgScalar.lt x s0 = true := fun h => (not_lt_of_ge hn) (of_decide_eq_true h)
    simp only [playSampleStep,ite_eq_right ht,ite_eq_left hg,Option.isSome_some]
  | some a =>
    obtain ⟨hgap,hlo,hhi⟩ := hr a rfl
    apply (playSampleStep_resume_iff u ctrl x raw a.1 k a.2.1 a.2.2 hgap).mpr
    let hi := a.2.1 + ((k-a.1 : ℕ) : ℝ) * (1+u)
    rcases le_or_gt x hi with ht | ht
    · left
      rw [min_eq_right ht,max_eq_right hlo]
      exact hg
    · right
      change raw (max (a.2.1 + (1+u)) (max 0 (if AlgScalar.lt hi x then
        min x (hi + jumpRoom ctrl a.2.2.2 (k-a.1)) else x - ctrl.lagFrames))) = true
      rw [ite_eq_left (show AlgScalar.lt hi x = true from decide_eq_true ht),
        min_eq_left hhi,max_eq_right hn,max_eq_right hlo]
      exact hg

omit [Fintype H] [DecidableEq H] pop in
private theorem ready {u target : ℝ} {ctrl : Playout ℝ} {k : ℕ}
    {last : Option (PlayMemory ℝ)} {cache delivered raw : ℝ → Bool}
    (h : (playSampleStep u ctrl raw target last k).2.isSome) (hc : ∀ x, raw x → cache x) :
    candidateFailure u ctrl target last k cache delivered raw = none := by
  have h₁ := (availablePosition_spec u ctrl target last k cache raw hc).1 h
  obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp h₁
  change (availablePosition u ctrl target last k raw).isSome = true at h
  simp only [candidateFailure,hx,h,Bool.or_true,ite_true]

/-- A buffered target after a gap can still be rejected if it
exceeds the available forward advance. Otherwise the timing gate
must reject the change to a larger latency. -/
theorem scheduledEntry_closed (p : UnifiedSpace H R) (r : Fin R) (k ref : ℕ) (read tgt : ℝ) :
    let w := W p
    let d := w.speaker r
    let b := d.blockOf k
    let n := Classical.choose (unifiedTightSolution_exists_asked_step dep la c hk p la r b)
    let cfg := AlgConfig.ofDeployment dep
    let tp := tightParamsOfDeployment dep la c kn
    let h := dep.host r
    let st := tightHostStateAt dep la c kn w la h n
    let now := (w.clock h).read (d.asked b)
    let orig := stepAskedOrig1 cfg tp st now r (d.block b) (d.reported b)
    let last := previousProposal cfg tp h st r orig (d.first b) k
    let sp := stepAskedSyncPair cfg h st orig
    let out := sp.1 + sp.2 * (k * (1 / cfg.rate))
    let old := max 0 (min (assocGet st.prevLevels r 0) kn.maxLat)
    let new := max 0 (min (assocGet st.levels r 0) kn.maxLat)
    let x := stepAskedTarget cfg tp h st r orig ref read k
    let age := out - (read + (st.switchFrame - (ref : ℝ)) * (1 / cfg.rate))
    let gate := kn.lqrGateFrac * tp.syncErrGate
    d.asked b < d.out k → syncIsFresh cfg tp.knobs h st now → stepAskedFenceOk cfg tp h st now →
    st.capRef = some (ref, read, tgt) →
    st.switchFrame ≤ x + (levelSwitchCooldown cfg tp.knobs : ℝ) → candPlayableK tp.lookahead st.held x →
    |(ref : ℝ) - x| ≤ (kn.maxLat + kn.lqrClampDur + cfg.capBufDur) * cfg.rate →
    (∀ a, last = some a → k ≠ a.1+1 ∧ a.2.1 + (1+kn.speedBound) ≤ x) →
    receiverClosed dep la c hk p r k →
    (∃ a, last = some a ∧
      a.2.1 + ((k-a.1 : ℕ) : ℝ) * (1+kn.speedBound) + jumpRoom tp.playout a.2.2.2 (k-a.1) < x) ∨
    gate < new - old ∧ age ∈ Set.Ico old new ∧
      (switchWindow dep la c hk p r k ∨ age ≤ old + gate ∨ new - gate ≤ age) := by
  intro w d b n cfg tp h st now orig last sp out old new x age gate ht hs hf hc hx hw hd hr hclosed
  refine or_iff_not_imp_left.mpr fun affordable => ?_
  have hbad : ¬(age < old ∨ new ≤ age ∨ new - old ≤ gate) := by
    intro hg
    have hraw := (stepAskedGuard_target_iff cfg tp h st r orig ref read k dep.rate_pos
      hk.maxLat_pos.le hk.lqrClampDur_pos.le
      (mul_nonneg hk.lqrGateFrac_pos.le (tightParams_syncErrGate_nonneg dep la c hk))).mpr
        ⟨hw,hg,hd,hx⟩
    have hn : 0 ≤ x := by
      by_contra! hneg
      have hh : AlgScalar.lt x s0 = true := decide_eq_true hneg
      simp only [candPlayableK,hh,ite_true,Bool.false_eq_true] at hw
    have hentry := reachable_start (k := k) (last := last) (u := kn.speedBound)
      (ctrl := tp.playout) hn (fun a ha => ⟨(hr a ha).1,(hr a ha).2,
        le_of_not_gt (fun h => affordable ⟨a,ha,h⟩)⟩) hraw
    have ho : outputCheck dep la c hk p r k = .fresh none := by
      unfold outputCheck checkRequested
      dsimp only
      rw [ite_eq_left ht,checkBlock,ite_eq_left hs]
      dsimp only
      rw [freshMuteAt,ite_eq_left hf,hc]
      simp only [InputCheck.fresh.injEq]
      apply ready hentry
      exact fun _ hguard => (Bool.and_eq_true_iff.mp hguard).1
    rw [receiverClosed,ho] at hclosed
    contradiction
  obtain ⟨ho,hn,hg⟩ := not_or.mp hbad |>.imp_right not_or.mp
  refine ⟨lt_of_not_ge hg,⟨le_of_not_gt ho,lt_of_not_ge hn⟩,?_⟩
  by_cases hlo : age ≤ old + gate
  · exact Or.inr (Or.inl hlo)
  by_cases hhi : new - gate ≤ age
  · exact Or.inr (Or.inr hhi)
  left
  simp only [switchWindow,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨ht,hs⟩,?_⟩
  change switchGuardGap cfg tp h st r orig k = true
  simp only [switchGuardGap,hc,Bool.and_eq_true]
  exact ⟨decide_eq_true (lt_of_not_ge hlo),decide_eq_true (lt_of_not_ge hhi)⟩

/-- The two accounts describe the same trajectory. Including the
switch interval removes more rejections from the unpriced remainder.
The union prevents paying twice for a missing block during a refill. -/
def serviceWindow (withSwitch : Bool) (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) : Bool :=
  missingWindow dep la c hk p r k || (withSwitch && switchWindow dep la c hk p r k)

theorem serviceWindow_closed (withSwitch : Bool) (p : UnifiedSpace H R) (r : Fin R) (k : ℕ)
    (h : serviceWindow dep la c hk withSwitch p r k) : receiverClosed dep la c hk p r k :=
  (Bool.or_eq_true_iff.mp h).elim (missingWindow_closed dep la c hk p r k)
    (fun hx => switchWindow_closed dep la c hk p r k (Bool.and_eq_true_iff.mp hx).2)

section WindowService
variable (withSwitch : Bool)

/-- All other rejections, including every compulsory mute. The value
is computed on this trace only. Changing delivery would generally
change future requests and the other rejections too. -/
def otherOpportunity (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) : ℝ :=
  Gap.optimum c.missed
    (Gap.withoutDelivery (receiverClosed dep la c hk p r) (serviceWindow dep la c hk withSwitch p r)) K -
  Gap.optimum c.missed (callbackClosed ((W p).speaker r)) K

theorem otherOpportunity_nonneg (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) :
    0 ≤ otherOpportunity dep la c hk withSwitch p r K := by
  apply sub_nonneg.mpr
  refine Gap.optimum_mono K c.missed.coe_nonneg ?_
  intro k h
  have hx : outputCheck dep la c hk p r k = .late := by
    unfold outputCheck checkRequested
    dsimp only
    exact ite_eq_right (not_lt.mpr (of_decide_eq_true h))
  have hd : missingWindow dep la c hk p r k = false := by
    rw [Bool.eq_false_iff,ne_eq,missingWindow_iff,hx]
    nofun
  have hs : switchWindow dep la c hk p r k = false := by
    have hn : ¬ ((W p).speaker r).asked (((W p).speaker r).blockOf k) < ((W p).speaker r).out k :=
      not_lt.mpr (of_decide_eq_true h)
    simp only [switchWindow, decide_eq_false hn, Bool.false_and]
  rw [Gap.withoutDelivery,serviceWindow,hd,hs,Bool.and_false,receiverClosed,hx]
  rfl

/-- The union of delivery and switch failures costs exactly its count
in missed slots, with no correction at either boundary. -/
theorem deliveryOpportunity_eq (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) :
    opportunityLoss dep la c hk p r K =
      otherOpportunity dep la c hk withSwitch p r K +
        c.missed * Gap.occurrences K (serviceWindow dep la c hk withSwitch p r) := by
  rw [← Gap.delivery_eq (receiverClosed dep la c hk p r) K _
    (serviceWindow_closed dep la c hk withSwitch p r)]
  unfold otherOpportunity opportunityLoss
  ring

def deliveryService (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) : ℝ :=
  otherOpportunity dep la c hk withSwitch p r K +
    c.missed * Gap.occurrences K (serviceWindow dep la c hk withSwitch p r) +
    c.missed * Gap.skips K ((S).plays (W p) la r)

theorem deliveryService_eq (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) :
    receiverLossAt dep la c hk p r K = deliveryService dep la c hk withSwitch p r K := by
  rw [receiverLossAt,deliveryOpportunity_eq dep la c hk withSwitch]
  rfl

/-- Average over speakers and the full prior, then take the time limit.
The price may use the recorded history for the comparison only. -/
def servicePriceRate (price : UnifiedSpace H R → Fin R → ℕ → ℝ) : ℝ≥0∞ :=
  longRun fun t => ∫⁻ p, (R : ℝ≥0∞)⁻¹ * ∑ r, ENNReal.ofReal
    (price p r (speakerSampleCount dep p r t)) ∂unifiedMeasure

omit [Fintype H] in
theorem servicePriceRate_mono {f g : UnifiedSpace H R → Fin R → ℕ → ℝ}
    (h : ∀ p r k, f p r k ≤ g p r k) : servicePriceRate dep f ≤ servicePriceRate dep g :=
  limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right
    (lintegral_mono fun p => mul_le_mul_right (sum_le_sum fun r _ =>
      ENNReal.ofReal_le_ofReal (h p r _)) _) _)

theorem serviceExcessRate_delivery :
    serviceExcessRate dep la c (kn := kn) =
      servicePriceRate dep (deliveryService dep la c hk withSwitch) := by
  rw [serviceExcessRate_eq dep la c hk]
  simp_rw [receiverLossPrefix,deliveryService_eq dep la c hk withSwitch]
  rfl

end WindowService

/-- Including the gaps never increases the residual opportunity cost.
The removed part is included in the price of the union. -/
theorem otherOpportunity_switch_le (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) :
    otherOpportunity dep la c hk true p r K ≤ otherOpportunity dep la c hk false p r K := by
  refine sub_le_sub (Gap.optimum_mono K c.missed.coe_nonneg ?_) le_rfl
  intro k h
  obtain ⟨hc,he⟩ := Bool.and_eq_true_iff.mp h
  refine Bool.and_eq_true_iff.mpr ⟨hc,?_⟩
  cases hd : missingWindow dep la c hk p r k
  · simp only [serviceWindow,hd,Bool.false_and,Bool.false_or,Bool.not_false]
  · simp only [serviceWindow,hd,Bool.true_or,Bool.not_true,Bool.false_eq_true] at he

/-- Mute indicator on the scored interval, padded by zeros at the end. -/
def scoredMute (T : Time) (r : Fin R) (k : ℕ) (p : UnifiedSpace H R) : ℝ :=
  let i := speakerSampleCount dep p r 0 + k
  if i < speakerSampleCount dep p r T ∧ ¬Gap.state ((S).plays (W p) la r) (i+1) then 1 else 0

theorem measurable_scoredMute (T : Time) (r : Fin R) (k : ℕ) :
    Measurable (scoredMute dep la c (kn := kn) T r k) := by
  have hw := Adaptive.Unified.unifiedWorld_measurableWorld dep
  have hn : Measurable fun p => speakerSampleCount dep p r T :=
    measurable_find (p := fun p n => T ≤ ((W p).speaker r).out n)
      (fun p => exists_out_ge dep p r T) (fun n => measurableSet_le measurable_const (hw.out r n))
  let f (j : ℕ) (p : UnifiedSpace H R) : ℝ :=
    if j+k < speakerSampleCount dep p r T ∧ ¬Gap.state ((S).plays (W p) la r) (j+k+1) then 1 else 0
  have hf (j : ℕ) : Measurable (f j) :=
    Measurable.ite ((measurableSet_lt (measurable_const (a := j+k)) hn).inter
      (state_true dep la c (kn := kn) r (j+k+1)).compl) measurable_const measurable_const
  exact Measurable.find (f := f) (p := fun n p => 0 ≤ ((W p).speaker r).out n) hf
    (fun n => measurableSet_le measurable_const (hw.out r n)) (fun p => exists_out_ge dep p r 0)

omit pop in
private theorem padded_sum (a : ℕ → ℝ) {J K N : ℕ} (hN : K ≤ J+N) :
    (∑ i ∈ range J, if i < K then a i else 0) +
      (∑ k ∈ range N, if J+k < K then a (J+k) else 0) = ∑ i ∈ range K, a i := by
  have hf : (range (J+N)).filter (fun i => i < K) = range K := by
    ext i
    rw [mem_filter,mem_range,mem_range]
    exact and_iff_right_of_imp fun h => h.trans_le hN
  rw [← sum_range_add (f := fun i => if i < K then a i else 0),← sum_filter,hf]

/-- The pre-capture outputs still cost one mute apiece. The remaining
ones fit in the deterministic budget, including for a random offset. -/
theorem scoredMute_sum (T : Time) (p : UnifiedSpace H R) (r : Fin R) {N : ℕ}
    (hN : speakerSampleCount dep p r T ≤ speakerSampleCount dep p r 0 + N) :
    (min (speakerSampleCount dep p r 0) (speakerSampleCount dep p r T) : ℕ) +
      (∑ k ∈ range N, scoredMute dep la c (kn := kn) T r k p) =
      Gap.occurrences (speakerSampleCount dep p r T) (receiverClosed dep la c hk p r) := by
  let J := speakerSampleCount dep p r 0
  let K := speakerSampleCount dep p r T
  let closed := receiverClosed dep la c hk p r
  let a (i : ℕ) : ℝ := if closed i then 1 else 0
  refine Eq.trans ?_ (padded_sum a hN)
  congr 1
  · have hf : (range J).filter (fun i => i < K) = range (min J K) := by
      ext i
      rw [mem_filter,mem_range,mem_range,lt_min_iff]
    rw [← sum_filter,hf]
    have h1 (i : ℕ) (hi : i ∈ range (min J K)) : a i = 1 := by
      have hij : i < J := (lt_min_iff.mp (mem_range.mp hi)).1
      have ht : ((W p).speaker r).out i < 0 :=
        lt_of_not_ge (Nat.find_min (exists_out_ge dep p r 0) hij)
      exact ite_eq_left ((receiverClosed_iff dep la c hk p r i).mpr
        (Arrival.plays_none_before_capture dep p la r (S)
          (unifiedTightSolution_carriesFrames dep la c kn) ht))
    rw [sum_congr rfl h1, sum_const,card_range,nsmul_eq_mul,mul_one]
  · refine sum_congr rfl fun k _ => ?_
    have he : closed (J+k) ↔ (S).plays (W p) la r (J+k) = none :=
      receiverClosed_iff dep la c hk p r (J+k)
    change (if J+k < K ∧ ¬((S).plays (W p) la r (J+k)).isSome then (1 : ℝ) else 0) =
      if J+k < K then a (J+k) else 0
    simp only [a,ite_and,Option.not_isSome_iff_eq_none,he]

end Unisono.Solutions.Tight.Bellman
