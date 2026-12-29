-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Positions
public import Unisono.Bellman.Forecast
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator

/-!
# What a receiver needs to predict

A late callback makes play and silence equivalent for that sample.
On a timely callback the binary relaxation always values play weakly
more. Additional knowledge of the deadline can change this value but
cannot improve the choice. Evaluate the actual command under its local
posterior. Coverage constraints, timing, speed changes and the effects
of a different decision on future histories remain separate.
-/

@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.Decision
open MeasureTheory Filter Finset Selection
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel Unisono.Spec.Streaming.RunMeasurable
open Unisono.Solutions.Adaptive.UnifiedAlgKernel

set_option linter.concreteInstances false

variable {H : Type} {R : ℕ} [pop : WorldPrior ℝ] [TimingSupport pop] [DecidableEq H]
  (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ}
  (hk : TightKnobsValid kn) (T : Time) (r : Fin R) (k : ℕ)

local notation "W" => unifiedWorld dep
local notation "S" => unifiedTightSolution dep la c kn
local notation "M" => (c.missed : ℝ)

/-- Reduction in missed samples if play is issued on this slot. -/
def advantage (p : UnifiedSpace H R) : ℝ :=
  if k < speakerSampleCount dep p r T ∧ callbackClosed ((W p).speaker r) k = false
  then M else 0

local notation "A" => advantage dep c T r k

theorem advantage_nonneg (p : UnifiedSpace H R) : 0 ≤ (A) p := by
  unfold advantage
  split <;> first | exact le_rfl | exact c.missed.coe_nonneg

theorem advantage_memLp : MemLp (A) 2 unifiedMeasure := by
  have hm : Measurable (A) :=
    Measurable.ite (slotInputs_measurable dep T r k) measurable_const measurable_const
  refine MemLp.of_bound hm.aestronglyMeasurable (M) (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (advantage_nonneg dep c T r k p)]
  unfold advantage
  split <;> first | exact le_rfl | exact c.missed.coe_nonneg

variable [Fintype H]

/-- The actual input to stepHost. The current callback is included.
The event index used to reconstruct this list is never observed. -/
@[instance_reducible] def history : MeasurableSpace (UnifiedSpace H R) :=
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  MeasurableSpace.comap (requestView dep la c hk r k) inferInstance

local notation "F" => history dep la c hk r k

theorem history_le : (F) ≤ Prod.instMeasurableSpace := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  exact (measurable_requestView dep la c hk r k).comap_le

/-- Encode only the sign of the issued decision. -/
def issued (p : UnifiedSpace H R) : ℝ :=
  if commandState dep la c hk p r (k+1) then 1 else 0

local notation "Y" => issued dep la c hk r k

private theorem issued_positive (p : UnifiedSpace H R) :
    p ∈ prefer (Y) ↔ commandState dep la c hk p r (k+1) := by
  change (0 : ℝ) < (if commandState dep la c hk p r (k+1) then 1 else 0) ↔ _
  cases commandState dep la c hk p r (k+1) <;> simp

theorem issued_known : StronglyMeasurable[F] (Y) := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  let : MeasurableSpace (UnifiedSpace H R) := F
  have ha := (unifiedTightSolution_codedMeasurable dep la c kn (dep.host r)).comp
    (comap_measurable (requestView dep la c hk r k))
  have hb : Measurable[F] (fun p => commandState dep la c hk p r (k+1)) :=
    measurable_option_isSome ((measurable_pi_apply k).comp (measurable_codedAction_plays.comp ha))
  exact (Measurable.ite (measurableSet_eq_fun hb measurable_const)
    measurable_const measurable_const).stronglyMeasurable

/-- The expected signed service advantage given only local history. -/
def posterior : UnifiedSpace H R → ℝ := unifiedMeasure[(A) | (F)]

local notation "P" => posterior dep la c hk T r k

theorem posterior_mse {f : UnifiedSpace H R → ℝ}
    (ho : StronglyMeasurable[F] f) (hf : MemLp f 2 unifiedMeasure) :
    mse (A) f = mse (A) (P) + mse (P) f :=
  projection_mse (history_le dep la c hk r k) (advantage_memLp dep c T r k) ho hf

/-- The existing debit removed from betweenLoss equals the magnitude
of the signed advantage on a wrong decision. The identity includes
commands that subsequently miss the device deadline. -/
theorem slot_eq (p : UnifiedSpace H R) :
    slotLoss dep la c (kn := kn) T r k p = wrongSign (A) (Y) p := by
  let K := speakerSampleCount dep p r T
  let f := (S).plays (W p) la r
  let x := Gap.state f
  let gate := callbackClosed ((W p).speaker r)
  let y := commandState dep la c hk p r (k+1)
  have he : (prefer (Y)).indicator (A) p = if y then (A) p else 0 := by
    exact if_congr (issued_positive dep la c hk r k p) rfl rfl
  rw [error_eq,he,slotLoss_eq]
  change (if k < K ∧ gate k = false then if x (k+1) then 0 else M else 0) = _
  by_cases ok : k < K ∧ gate k = false
  · have hy : x (k+1) = y := by
      change Gap.state ((S).plays (W p) la r) (k+1) = _
      rw [commandState_played dep la c hk p r]
      change (_ && !gate k) = _
      rw [ok.2,Bool.not_false,Bool.and_true]
    have ha : (A) p = M := ite_eq_left ok
    rw [ite_eq_left ok,hy,ha,max_eq_right c.missed.coe_nonneg]
    cases y <;> simp
  · have ha : (A) p = 0 := ite_eq_right ok
    rw [ite_eq_right ok,ha,max_self,ite_self,sub_zero]

/-- Excess under the local posterior. A positive term may be due to
the absence of a legal position. This comparison allows any bit. -/
def disagreement : ℝ := ∫ p, wrongSign (P) (Y) p ∂unifiedMeasure

/-- The mean optimum over all receiver-observable binary choices
is attained by the sign of the posterior. The equality concerns the
one-slot relaxation, with the actual incoming state held fixed. -/
theorem posterior_choice :
    (∫ p in prefer (P), (A) p ∂unifiedMeasure) = opportunity (P) ∧
      ∀ B, MeasurableSet[F] B → (∫ p in B, (A) p ∂unifiedMeasure) ≤ opportunity (P) :=
  best_selection (history_le dep la c hk r k)
    ((advantage_memLp dep c T r k).integrable (by norm_num))

/-- The unconstrained binary action is already optimal with no extra
information. The remaining miss cost is the value of withheld plays. -/
theorem full_information_eq :
    opportunity (A) = opportunity (P) := by
  have h := advantage_memLp dep c T r k
  refine le_antisymm ?_ (opportunity_le (history_le dep la c hk r k) (h.integrable (by norm_num)))
  have hfull := (posterior_choice dep la c hk T r k).2 Set.univ MeasurableSet.univ
  rw [setIntegral_univ] at hfull
  exact le_trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun p =>
    max_eq_right (advantage_nonneg dep c T r k p)))) hfull

theorem mean_slot :
    (∫ p, slotLoss dep la c (kn := kn) T r k p ∂unifiedMeasure) =
      disagreement dep la c hk T r k := by
  have hi := (advantage_memLp dep c T r k).integrable (by norm_num)
  have hu := history_le dep la c hk r k
  have hy := issued_known dep la c hk r k
  have hm := hu _ (prefer_measurable hy)
  have hslot : slotLoss dep la c (kn := kn) T r k =
      fun p => max 0 ((A) p) - (prefer (Y)).indicator (A) p :=
    funext fun p => (slot_eq dep la c hk T r k p).trans (error_eq p)
  rw [hslot,integral_sub (opportunity_integrable hi) (hi.indicator hm),integral_indicator hm,
    disagreement]
  erw [← selection_error hu hi hy]
  exact congrArg (· - _) (full_information_eq dep la c hk T r k)

/-- An arbitrary causal estimate of the advantage. Its sign mistakes
cost at most its RMS error relative to the posterior, independently of
the posterior variance. This does not charge irreducible noise twice. -/
theorem estimate_price {f : UnifiedSpace H R → ℝ}
    (ho : StronglyMeasurable[F] f) (hf : MemLp f 2 unifiedMeasure) :
    opportunity (P) - (∫ p in prefer f, (A) p ∂unifiedMeasure) ∈
      Set.Icc 0 (Real.sqrt (mse (P) f)) := by
  have h := advantage_memLp dep c T r k
  have hu := history_le dep la c hk r k
  have hp : MemLp (P) 2 unifiedMeasure := h.condExp (by norm_num)
  have hi := hp.integrable (by norm_num)
  have he := hi.sub (hf.integrable (by norm_num))
  have hr := mean_le_rms (fun p => |(P) p - f p|) (hp.sub hf).abs
  simp only [sq_abs] at hr
  have hs := prefer_measurable ho
  refine ⟨sub_nonneg.mpr ((posterior_choice dep la c hk T r k).2 _ hs),?_⟩
  rw [← setIntegral_condExp hu (h.integrable (by norm_num)) hs]
  unfold opportunity
  erw [← integral_indicator (hu _ hs),← integral_sub (opportunity_integrable hi) (hi.indicator (hu _ hs))]
  refine le_trans (integral_mono ((opportunity_integrable hi).sub (hi.indicator (hu _ hs)))
    he.abs ?_) hr
  intro p
  change max 0 ((P) p) - (prefer f).indicator (P) p ≤ |(P) p - f p|
  by_cases hpos : 0 < f p
  · rw [Set.indicator_of_mem (show p ∈ prefer f from hpos),← max_sub_sub_right,sub_self]
    exact max_le (by linarith only [hpos,neg_le_abs ((P) p - f p)]) (abs_nonneg _)
  · rw [Set.indicator_of_notMem (show p ∉ prefer f from hpos),sub_zero]
    exact max_le (abs_nonneg _) (by linarith only [hpos,le_abs_self ((P) p - f p)])

/-- A forecast pays two distinct costs in addition to the
information loss. The receiver can disagree with its estimate, and the
estimate can be wrong. The first cost is paid only on differing signs. -/
theorem disagreement_le {f : UnifiedSpace H R → ℝ} (hf : MemLp f 2 unifiedMeasure) :
    disagreement dep la c hk T r k ≤
      (∫ p, wrongSign f (Y) p ∂unifiedMeasure) + Real.sqrt (mse (P) f) := by
  let y := Y
  let a := P
  have hu := history_le dep la c hk r k
  have hy := issued_known dep la c hk r k
  have h := advantage_memLp dep c T r k
  have hp : MemLp a 2 unifiedMeasure := h.condExp (by norm_num)
  have hi := hp.integrable (by norm_num)
  have hj := hf.integrable (by norm_num)
  have he := hi.sub hj
  have hmy := hu _ (prefer_measurable hy)
  have ha : Integrable (wrongSign a y) unifiedMeasure := by
    simp_rw [show wrongSign a y = _ from funext (error_eq (z := a) (r := y))]
    exact (opportunity_integrable hi).sub (hi.indicator hmy)
  have hb : Integrable (wrongSign f y) unifiedMeasure := by
    simp_rw [show wrongSign f y = _ from funext (error_eq (z := f) (r := y))]
    exact (opportunity_integrable hj).sub (hj.indicator hmy)
  have hr := mean_le_rms (fun p => |a p - f p|) (hp.sub hf).abs
  simp only [sq_abs] at hr
  refine le_trans ?_ (add_le_add le_rfl hr)
  erw [← integral_add hb he.abs]
  refine integral_mono ha (hb.add he.abs) fun p => ?_
  change wrongSign a y p ≤ wrongSign f y p + |a p - f p|
  rw [error_eq,error_eq]
  by_cases hpos : p ∈ prefer y
  · rw [Set.indicator_of_mem hpos,Set.indicator_of_mem hpos,
      ← max_sub_sub_right,← max_sub_sub_right,sub_self,sub_self,← max_add_add_right]
    exact max_le_max (by linarith only [neg_le_abs (a p - f p)]) (le_add_of_nonneg_right (abs_nonneg _))
  · rw [Set.indicator_of_notMem hpos,Set.indicator_of_notMem hpos,sub_zero,sub_zero,
      ← max_add_add_right]
    exact max_le_max (le_add_of_nonneg_right (abs_nonneg _))
      (by linarith only [le_abs_self (a p - f p)])

/-- Average on each physical slot before passing to the time limit. -/
def rate : ℝ≥0∞ :=
  longRun fun t => (R : ℝ≥0∞)⁻¹ * (∑ i, ∑' j, ENNReal.ofReal
    (disagreement dep la c hk t i j)) +
    ∫⁻ p, skipPrefix dep la c (kn := kn) t p ∂unifiedMeasure

theorem serviceExcessRate_eq :
    serviceExcessRate dep la c (kn := kn) = rate dep la c hk := by
  rw [Bellman.serviceExcessRate_eq dep la c hk]
  simp only [receiverLossPrefix_integral,mean_slot dep la c hk,rate]

end Unisono.Solutions.Tight.Bellman.Decision
