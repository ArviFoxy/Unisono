-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Positions
public import Unisono.Bellman.Forecast
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator

/-!
# What a receiver needs to predict

Compare issuing play with issuing silence in the binary service
relaxation. A late callback makes the two commands equivalent. Otherwise
the difference depends on the last *physical* play and on the first
upcoming deadline failure. Neither is given to the receiver.

Integrate this signed difference conditional on the receiver's local
events. Split the exact service excess between the value of additional
information and the cost of the issued bit under that conditional mean.
The latter still includes unavailable actions. Position.receiver_eq
separately prices feasibility on the same receiver trajectory. These
are two decompositions of one cost, never two charges.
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
local notation "D" => (c.discontinuities : ℝ)

/-- Reduction of the one-step service bill plus continuation cost
if the request issues play instead of mute. A positive sign favors
play. At a missed deadline the command cannot affect this output. -/
def advantage (kn : TightKnobs ℝ) (p : UnifiedSpace H R) : ℝ :=
  let K := speakerSampleCount dep p r T
  let gate := callbackClosed ((W p).speaker r)
  let x := Gap.state ((unifiedTightSolution dep la c kn).plays (W p) la r)
  if k < K ∧ gate k = false then
    M + (if x k then D else 0) - Gap.premium M D gate K (k+1)
  else 0

local notation "A" => advantage dep la c T r k kn

/-- The label can be settled with bounded delayed feedback whenever
n miss prices cover one break. This is a statement about feedback,
not a lookahead provided to the running policy. -/
theorem advantage_window (p : UnifiedSpace H R) (n : ℕ) :
    let K := speakerSampleCount dep p r T
    let gate := callbackClosed ((W p).speaker r)
    let x := Gap.state ((S).plays (W p) la r)
    let short := if k < K ∧ gate k = false then
      M + (if x k then D else 0) - Gap.premium M D gate (min K (k+1+n)) (k+1)
      else 0
    |(A) p - short| ≤ max 0 (D - n*M) := by
  dsimp only [advantage]
  split
  · rw [sub_sub_sub_cancel_left,abs_sub_comm]
    exact Position.premium_error c.missed.coe_nonneg c.discontinuities.coe_nonneg _ _ _ _
  · rw [sub_self,abs_zero]
    exact le_max_left ..

variable [Fintype H]

private theorem advantage_measurable : Measurable (A) := by
  obtain ⟨hgate,hnext⟩ := slotInputs_measurable dep c T r k
  exact Measurable.ite hgate
    ((measurable_const.add (Measurable.ite (state_true dep la c (kn := kn) r k)
      measurable_const measurable_const)).sub hnext) measurable_const

theorem advantage_memLp : MemLp (A) 2 unifiedMeasure := by
  refine MemLp.of_bound (advantage_measurable dep la c (kn := kn) T r k).aestronglyMeasurable
    (M+D) (Eventually.of_forall fun p => ?_)
  have hv := Gap.premium_mem (callbackClosed ((W p).speaker r))
    (speakerSampleCount dep p r T) c.missed.coe_nonneg c.discontinuities.coe_nonneg (k+1)
  rw [Real.norm_eq_abs,abs_le]
  unfold advantage
  dsimp only
  split_ifs <;> constructor <;>
    linarith only [hv.1,hv.2,c.missed.coe_nonneg,c.discontinuities.coe_nonneg]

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
  projection_mse (history_le dep la c hk r k) (advantage_memLp dep la c T r k) ho hf

omit [Fintype H] [DecidableEq H] pop in
private theorem binary {m d v : ℝ} (hm : 0 ≤ m) (hv : v ≤ d) (x y : Bool) :
    let a := m + (if x then d else 0) - v
    (if x then (if y then 0 else m+d-v)
     else (if y then max 0 (v-m) else max 0 (m-v))) =
      max 0 a - (if y then a else 0) := by
  have h : 0 ≤ m+d-v := sub_nonneg.mpr (hv.trans (le_add_of_nonneg_left hm))
  cases x <;> cases y <;>
    simp only [Bool.false_eq_true,↓reduceIte,add_zero,sub_zero,max_eq_right h,sub_self]
  rcases le_total m v with hl|hl
  · rw [max_eq_left (sub_nonpos.mpr hl),max_eq_right (sub_nonneg.mpr hl)]; ring
  · rw [max_eq_right (sub_nonneg.mpr hl),max_eq_left (sub_nonpos.mpr hl),sub_self]

/-- The existing debit removed from betweenLoss equals the magnitude
of the signed advantage on a wrong decision. The identity includes
commands that subsequently miss the device deadline. -/
theorem slot_eq (p : UnifiedSpace H R) :
    slotLoss dep la c (kn := kn) T r k p = wrongSign (A) (Y) p := by
  let K := speakerSampleCount dep p r T
  let f := (S).plays (W p) la r
  let x := Gap.state f
  let gate := callbackClosed ((W p).speaker r)
  let v := Gap.premium M D gate K (k+1)
  let y := commandState dep la c hk p r (k+1)
  have he : (prefer (Y)).indicator (A) p = if y then (A) p else 0 := by
    exact if_congr (issued_positive dep la c hk r k p) rfl rfl
  rw [error_eq,he,slotLoss_eq]
  change (if k < K ∧ gate k = false then
    if x k then (if x (k+1) then 0 else M+D-v)
    else (if x (k+1) then max 0 (v-M) else max 0 (M-v))
    else 0) = _
  by_cases ok : k < K ∧ gate k = false
  · have hy : x (k+1) = y := by
      change Gap.state ((S).plays (W p) la r) (k+1) = _
      rw [commandState_played dep la c hk p r]
      change (_ && !gate k) = _
      rw [ok.2,Bool.not_false,Bool.and_true]
    have ha : (A) p = M + (if x k then D else 0) - v := ite_eq_left ok
    rw [ite_eq_left ok,hy,ha]
    exact binary c.missed.coe_nonneg
      (Gap.premium_mem gate K c.missed.coe_nonneg c.discontinuities.coe_nonneg _).2 (x k) y
  · have ha : (A) p = 0 := ite_eq_right ok
    rw [ite_eq_right ok,ha,max_self,ite_self,sub_zero]

/-- Hindsight value unavailable even with the whole local event
history. This includes uncertainty in physical command execution. -/
def hidden : ℝ := opportunity (A) - opportunity (P)

/-- Excess under the local posterior. A positive term may be due to
the absence of a legal position. This comparison allows any bit. -/
def disagreement : ℝ := ∫ p, wrongSign (P) (Y) p ∂unifiedMeasure

theorem hidden_bounds :
    hidden dep la c hk T r k ∈ Set.Icc 0 (Real.sqrt (mse (A) (P)) / 2) := by
  have hi := advantage_memLp dep la c (kn := kn) T r k
  have hm := history_le dep la c hk r k
  exact ⟨sub_nonneg.mpr (opportunity_le hm (hi.integrable (by norm_num))),
    half_rms hi (hi.condExp (by norm_num)) (integral_condExp hm).symm⟩

/-- The mean optimum over all receiver-observable binary choices
is attained by the sign of the posterior. The equality concerns the
one-slot relaxation, with the actual incoming state held fixed. -/
theorem posterior_choice :
    (∫ p in prefer (P), (A) p ∂unifiedMeasure) = opportunity (P) ∧
      ∀ B, MeasurableSet[F] B → (∫ p in B, (A) p ∂unifiedMeasure) ≤ opportunity (P) :=
  best_selection (history_le dep la c hk r k)
    ((advantage_memLp dep la c T r k).integrable (by norm_num))

theorem mean_slot :
    (∫ p, slotLoss dep la c (kn := kn) T r k p ∂unifiedMeasure) =
      hidden dep la c hk T r k + disagreement dep la c hk T r k := by
  have hi := (advantage_memLp dep la c (kn := kn) T r k).integrable (by norm_num)
  have hu := history_le dep la c hk r k
  have hy := issued_known dep la c hk r k
  have hm := hu _ (prefer_measurable hy)
  have hslot : slotLoss dep la c (kn := kn) T r k =
      fun p => max 0 ((A) p) - (prefer (Y)).indicator (A) p :=
    funext fun p => (slot_eq dep la c hk T r k p).trans (error_eq p)
  rw [hslot,integral_sub (opportunity_integrable hi) (hi.indicator hm),integral_indicator hm,
    hidden,disagreement]
  erw [← selection_error hu hi hy]
  exact (sub_add_sub_cancel (opportunity (A)) (opportunity (P)) _).symm

/-- An arbitrary causal estimate of the advantage. Its sign mistakes
cost at most its RMS error relative to the posterior, independently of
the posterior variance. This does not charge irreducible noise twice. -/
theorem estimate_price {f : UnifiedSpace H R → ℝ}
    (ho : StronglyMeasurable[F] f) (hf : MemLp f 2 unifiedMeasure) :
    opportunity (P) - (∫ p in prefer f, (A) p ∂unifiedMeasure) ∈
      Set.Icc 0 (Real.sqrt (mse (P) f)) := by
  have h := advantage_memLp dep la c (kn := kn) T r k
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
  have h := advantage_memLp dep la c (kn := kn) T r k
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

/-- The value of withholding a play that the receiver really issued.
A cancellation on a mute is a no-op. This comparison cannot turn a
missing position into an available one. -/
def cancelGain := (prefer (Y)).indicator (-(A))

local notation "gain" => cancelGain dep la c hk T r k

theorem cancelGain_measurable : Measurable (gain) :=
  (advantage_measurable dep la c T r k).neg.indicator
    (history_le dep la c hk r k _ (prefer_measurable (issued_known dep la c hk r k)))

theorem cancelGain_memLp : MemLp (gain) 2 unifiedMeasure :=
  (advantage_memLp dep la c T r k).neg.indicator
    (history_le dep la c hk r k _ (prefer_measurable (issued_known dep la c hk r k))).nullMeasurableSet

/-- This is the play branch of the same loss entering mean_slot.
It is zero on late requests even if the receiver issued play. -/
theorem cancelGain_price (p : UnifiedSpace H R) :
    max 0 ((gain) p) = if commandState dep la c hk p r (k+1) then
      slotLoss dep la c (kn := kn) T r k p else 0 := by
  have hs := issued_positive dep la c hk r k p
  rw [slot_eq dep la c hk T r k,error_eq,cancelGain]
  split
  next h =>
    rw [Set.indicator_of_mem (hs.mpr h),Set.indicator_of_mem (hs.mpr h),
      ← max_sub_sub_right,sub_self,zero_sub,Pi.neg_apply,max_comm]
  next h =>
    rw [Set.indicator_of_notMem (mt hs.mp h),max_self]

/-- Bayes value of the option to cancel, given the actual local
request history. This fixes the incoming state at the decision. -/
def cancelPosterior : UnifiedSpace H R → ℝ := unifiedMeasure[(gain) | (F)]

local notation "Z" => cancelPosterior dep la c hk T r k

theorem cancelPosterior_eq :
    (Z) =ᵐ[unifiedMeasure] (prefer (Y)).indicator (-(P)) := by
  have hi := (advantage_memLp dep la c (kn := kn) T r k).integrable (by norm_num)
  have hs := prefer_measurable (issued_known dep la c hk r k)
  refine (condExp_indicator hi.neg hs).trans ?_
  filter_upwards [condExp_neg (μ := unifiedMeasure) (A) (F)] with p h
  by_cases hp : p ∈ prefer (Y)
  · rw [Set.indicator_of_mem hp,Set.indicator_of_mem hp]
    exact h
  · rw [Set.indicator_of_notMem hp,Set.indicator_of_notMem hp]

/-- The posterior sign attains the best saving from deleting a
command. In particular no randomized arrival model or delivery
hypothesis is required of the receiver. -/
theorem best_cancellation :
    MeasurableSet[F] (prefer (Z)) ∧
    (∫ p in prefer (Z), (gain) p ∂unifiedMeasure) = opportunity (Z) ∧
      ∀ B, MeasurableSet[F] B →
        (∫ p in B, (gain) p ∂unifiedMeasure) ≤ opportunity (Z) :=
  ⟨prefer_measurable stronglyMeasurable_condExp,
    best_selection (history_le dep la c hk r k)
      ((cancelGain_memLp dep la c hk T r k).integrable (by norm_num))⟩

theorem cancellation_le :
    opportunity (Z) ≤ opportunity (gain) :=
  opportunity_le (history_le dep la c hk r k)
    ((cancelGain_memLp dep la c hk T r k).integrable (by norm_num))

/-- Average the two nonnegative prices at the same output before
passing to the time limit. Slot count, arrival failures and command
history can all be dependent. No independence correction is needed. -/
def rate : ℝ≥0∞ :=
  longRun fun t => (R : ℝ≥0∞)⁻¹ * (∑ i, ∑' j, ENNReal.ofReal
    (hidden dep la c hk t i j + disagreement dep la c hk t i j)) +
    ∫⁻ p, skipPrefix dep la c (kn := kn) t p ∂unifiedMeasure

theorem serviceExcessRate_eq :
    serviceExcessRate dep la c (kn := kn) = rate dep la c hk := by
  rw [Bellman.serviceExcessRate_eq dep la c hk]
  simp only [receiverLossPrefix_integral,mean_slot dep la c hk,rate]

end Unisono.Solutions.Tight.Bellman.Decision
