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

/-- The horizon used for the continuation can be shortened without
changing the slots scored or the information at the request. -/
def advantageThrough (kn : TightKnobs ℝ) (stop : ℕ → ℕ) (p : UnifiedSpace H R) : ℝ :=
  let K := speakerSampleCount dep p r T
  let gate := callbackClosed ((W p).speaker r)
  let x := Gap.state ((unifiedTightSolution dep la c kn).plays (W p) la r)
  if k < K ∧ gate k = false then
    M + (if x k then D else 0) - Gap.premium M D gate (stop K) (k+1)
  else 0

/-- Reduction of the one-step service bill plus continuation cost
if the request issues play instead of mute. A positive sign favors
play. At a missed deadline the command cannot affect this output. -/
def advantage (kn : TightKnobs ℝ) : UnifiedSpace H R → ℝ :=
  advantageThrough dep la c T r k kn id

local notation "A" => advantage dep la c T r k kn
local notation "Aₙ" n:max => advantageThrough dep la c T r k kn (fun K => min K (k+1+n))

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
  dsimp only [advantage,advantageThrough,id]
  split
  · rw [sub_sub_sub_cancel_left,abs_sub_comm]
    exact Position.premium_error c.missed.coe_nonneg c.discontinuities.coe_nonneg _ _ _ _
  · rw [sub_self,abs_zero]
    exact le_max_left ..

variable [Fintype H]

private theorem advantage_measurable (stop : ℕ → ℕ) :
    Measurable (advantageThrough dep la c T r k kn stop) := by
  obtain ⟨hgate,hnext⟩ := slotFeedback_measurable dep c T r k stop
  exact Measurable.ite hgate
    ((measurable_const.add (Measurable.ite (state_true dep la c (kn := kn) r k)
      measurable_const measurable_const)).sub hnext) measurable_const

theorem advantageThrough_memLp (stop : ℕ → ℕ) :
    MemLp (advantageThrough dep la c T r k kn stop) 2 unifiedMeasure := by
  refine MemLp.of_bound (advantage_measurable dep la c (kn := kn) T r k stop).aestronglyMeasurable
    (M+D) (Eventually.of_forall fun p => ?_)
  have hv := Gap.premium_mem (callbackClosed ((W p).speaker r))
    (stop (speakerSampleCount dep p r T)) c.missed.coe_nonneg c.discontinuities.coe_nonneg (k+1)
  rw [Real.norm_eq_abs,abs_le]
  unfold advantageThrough
  dsimp only
  split_ifs <;> constructor <;>
    linarith only [hv.1,hv.2,c.missed.coe_nonneg,c.discontinuities.coe_nonneg]

theorem advantage_memLp : MemLp (A) 2 unifiedMeasure :=
  advantageThrough_memLp dep la c T r k id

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

/-- A label obtained from n subsequent physical outputs. Only the
receiver's local request history conditions the forecast. -/
def feedbackPosterior (n : ℕ) : UnifiedSpace H R → ℝ := unifiedMeasure[Aₙ n | (F)]

omit [Fintype H] in
/-- Censoring a future break can only make issuing play look better.
There is no approximation charge on a late or unscored output. -/
theorem advantage_feedback (n : ℕ) (p : UnifiedSpace H R) :
    (Aₙ n) p - (A) p ∈ Set.Icc 0
      (if k < speakerSampleCount dep p r T ∧ callbackClosed ((W p).speaker r) k = false
       then max 0 (D - n*M) else 0) := by
  dsimp only [advantage,advantageThrough,id]
  split
  · rw [sub_sub_sub_cancel_left]
    rcases Position.premium_cut c.missed.coe_nonneg c.discontinuities.coe_nonneg
      (callbackClosed ((W p).speaker r)) (speakerSampleCount dep p r T) (k+1) n with he | ⟨hz,hb⟩
    · rw [he,sub_self]
      exact ⟨le_rfl,le_max_left ..⟩
    · rw [hz,sub_zero]
      exact ⟨(Gap.premium_mem _ _ c.missed.coe_nonneg c.discontinuities.coe_nonneg _).1,
        hb.trans (le_max_right ..)⟩
  · exact ⟨(sub_self _).ge,(sub_self _).le⟩

theorem feedbackPosterior_eq (n : ℕ) (hn : D ≤ n*M) :
    feedbackPosterior dep la c hk T r k n = (P) := by
  have he : (Aₙ n) = (A) := by
    funext p
    have h := advantage_feedback dep la c (kn := kn) T r k n p
    rw [max_eq_left (sub_nonpos.mpr hn),ite_self] at h
    exact sub_eq_zero.mp (le_antisymm h.2 h.1)
  rw [feedbackPosterior,he,posterior]

/-- A squared-error fit to the delayed labels targets the conditional
advantage, with an additive irreducible noise term. -/
theorem feedback_mse (n : ℕ) {f : UnifiedSpace H R → ℝ}
    (ho : StronglyMeasurable[F] f) (hf : MemLp f 2 unifiedMeasure) :
    let q := feedbackPosterior dep la c hk T r k n
    mse (Aₙ n) f = mse (Aₙ n) q + mse q f :=
  projection_mse (history_le dep la c hk r k) (advantageThrough_memLp dep la c T r k _) ho hf

/-- Price any observable choice, including the actual command, using
the delayed-label posterior. Unseen breaks can increase the bound only
on issued plays. The integral is over the same prior as mean_slot. -/
theorem feedback_choice_le (n : ℕ) {f : UnifiedSpace H R → ℝ}
    (hf : StronglyMeasurable[F] f) :
    opportunity (P) - (∫ p in prefer f, (A) p ∂unifiedMeasure) ≤
      (∫ p, wrongSign (feedbackPosterior dep la c hk T r k n) f p ∂unifiedMeasure) +
      (∫ p in prefer f, (Aₙ n) p - (A) p ∂unifiedMeasure) := by
  have hu := history_le dep la c hk r k
  have hi := (advantage_memLp dep la c (kn := kn) T r k).integrable (by norm_num)
  have hj : Integrable (Aₙ n) unifiedMeasure :=
    (advantageThrough_memLp dep la c (kn := kn) T r k _).integrable (by norm_num)
  have hb : (P) ≤ᵐ[unifiedMeasure] feedbackPosterior dep la c hk T r k n :=
    condExp_mono hi hj (Eventually.of_forall fun p =>
      sub_nonneg.mp (advantage_feedback dep la c (kn := kn) T r k n p).1)
  have h : opportunity (P) ≤ opportunity (feedbackPosterior dep la c hk T r k n) :=
    integral_mono_ae (opportunity_integrable (show Integrable (P) unifiedMeasure from
      integrable_condExp)) (opportunity_integrable integrable_condExp)
      (hb.mono fun _ h => max_le_max le_rfl h)
  rw [feedbackPosterior,← selection_error hu hj hf,
    integral_sub hj.integrableOn hi.integrableOn,sub_add_sub_cancel]
  exact sub_le_sub_right h _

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

def feedbackAllowance (n : ℕ) (p : UnifiedSpace H R) : ℝ :=
  if ((W p).speaker r).out k < T then max 0 (D - n*M) else 0

omit [Fintype H] in
private theorem allowance_integrable (n : ℕ) :
    Integrable (feedbackAllowance dep c T r k n) unifiedMeasure :=
  (integrable_const _).indicator (measurableSet_lt
    ((Adaptive.Unified.unifiedWorld_measurableWorld dep).out r k) measurable_const)

/-- Score the actual issued bit using only n subsequent slots. The
first difference is the loss of information, the integral prices
disagreement with the delayed-label posterior, and only an issued
play needs insurance against a break beyond the feedback window. -/
def feedbackScore (n : ℕ) : ℝ :=
  let q := feedbackPosterior dep la c hk T r k n
  opportunity (Aₙ n) - opportunity q + (∫ p, wrongSign q (Y) p ∂unifiedMeasure) +
    ∫ p in prefer (Y), feedbackAllowance dep c T r k n p ∂unifiedMeasure

omit [Fintype H] [DecidableEq H] pop in
private theorem sign_bound {a b e : ℝ} (h : b-a ∈ Set.Icc 0 e) (s : Prop) [Decidable s] :
    max 0 b - (if s then b else 0) + (if s then e else 0) -
      (max 0 a - (if s then a else 0)) ∈ Set.Icc 0 e := by
  have hm : max 0 a ≤ max 0 b := max_le_max le_rfl (sub_nonneg.mp h.1)
  have hx : max 0 b ≤ max 0 a + (b-a) :=
    max_le (add_nonneg (le_max_left ..) h.1) (by linarith only [le_max_right (0 : ℝ) a])
  split <;> constructor <;> linarith only [hm,hx,h.2]

theorem mean_slot_le_feedback (n : ℕ) :
    let full := ∫ p, slotLoss dep la c (kn := kn) T r k p ∂unifiedMeasure
    feedbackScore dep la c hk T r k n ∈ Set.Icc full
      (full + ∫ p, feedbackAllowance dep c T r k n p ∂unifiedMeasure) := by
  have hu := history_le dep la c hk r k
  have hy := issued_known dep la c hk r k
  have hs := hu _ (prefer_measurable hy)
  have hi : Integrable (Aₙ n) unifiedMeasure :=
    (advantageThrough_memLp dep la c (kn := kn) T r k _).integrable (by norm_num)
  have ha := allowance_integrable dep c T r k n
  have hl := (slotLoss_memLp dep la c (kn := kn) T r k).integrable (by norm_num)
  let f (p : UnifiedSpace H R) := max 0 ((Aₙ n) p) - (prefer (Y)).indicator (Aₙ n) p +
    (prefer (Y)).indicator (feedbackAllowance dep c T r k n) p
  have hf : Integrable f unifiedMeasure :=
    ((opportunity_integrable hi).sub (hi.indicator hs)).add (ha.indicator hs)
  have he : feedbackScore dep la c hk T r k n = ∫ p, f p ∂unifiedMeasure := by
    simp only [feedbackScore,feedbackPosterior,f]
    erw [← selection_error hu hi hy,sub_add_sub_cancel,
      integral_add ((opportunity_integrable hi).sub (hi.indicator hs)) (ha.indicator hs),
      integral_sub (opportunity_integrable hi) (hi.indicator hs),
      integral_indicator hs,integral_indicator hs]
    rfl
  have hb (p : UnifiedSpace H R) :
      f p - slotLoss dep la c (kn := kn) T r k p ∈ Set.Icc 0 (feedbackAllowance dep c T r k n p) := by
    rw [slot_eq dep la c hk,error_eq]
    apply sign_bound
    have hh := advantage_feedback dep la c (kn := kn) T r k n p
    refine ⟨hh.1,hh.2.trans ?_⟩
    unfold feedbackAllowance
    split
    · rename_i h
      rw [ite_eq_left (not_le.mp (Nat.find_min (exists_out_ge dep p r T) h.1))]
    · split
      · exact le_max_left ..
      · exact le_rfl
  dsimp only
  rw [he,← integral_add hl ha]
  exact ⟨integral_mono hl hf (fun p => sub_nonneg.mp (hb p).1),
    integral_mono hf (hl.add ha) (fun p => sub_le_iff_le_add'.mp (hb p).2)⟩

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
  (advantage_measurable dep la c (kn := kn) T r k id).neg.indicator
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

/-- The other branch of the binary comparison. A positive value
may require audio that was unavailable at the receiver. -/
def withheldGain := (prefer (Y))ᶜ.indicator (A)

local notation "G" => withheldGain dep la c hk T r k

theorem withheld_memLp : MemLp (G) 2 unifiedMeasure :=
  (advantage_memLp dep la c T r k).indicator
    (history_le dep la c hk r k _ (prefer_measurable (issued_known dep la c hk r k)).compl).nullMeasurableSet

/-- Predict the benefit of playing only on slots where the receiver
issued no play. No future observation is added to the information. -/
def withheldPosterior := unifiedMeasure[(G) | (F)]

local notation "Q" => withheldPosterior dep la c hk T r k

theorem withheldPosterior_eq :
    (Q) =ᵐ[unifiedMeasure] (prefer (Y))ᶜ.indicator (P) :=
  condExp_indicator ((advantage_memLp dep la c (kn := kn) T r k).integrable (by norm_num))
    (prefer_measurable (issued_known dep la c hk r k)).compl

/-- The extra value of knowing the hidden outcomes is bounded solely
on unissued slots. This does not assume a small posterior variance. -/
theorem withheld_bounds :
    opportunity (G) ∈ Set.Icc (opportunity (Q))
      (opportunity (Q) + Real.sqrt (mse (G) (Q)) / 2) := by
  have hi := withheld_memLp dep la c hk T r k
  have hm := history_le dep la c hk r k
  exact ⟨opportunity_le hm (hi.integrable (by norm_num)),
    sub_le_iff_le_add'.mp (half_rms hi (hi.condExp (by norm_num)) (integral_condExp hm).symm)⟩

/-- Only one of the two opportunities can be nonzero on a given
slot. Splitting before integration avoids paying the interruption
twice when the device erases a command. -/
theorem mean_slot_branches :
    (∫ p, slotLoss dep la c (kn := kn) T r k p ∂unifiedMeasure) =
      opportunity (G) + opportunity (gain) := by
  have he : slotLoss dep la c (kn := kn) T r k =
      fun p => max 0 ((G) p) + max 0 ((gain) p) := by
    funext p
    rw [cancelGain_price,withheldGain]
    have hs := issued_positive dep la c hk r k p
    split
    next h =>
      rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (hs.mpr h)),max_self,zero_add]
    next h =>
      rw [Set.indicator_of_mem (Set.mem_compl (mt hs.mp h)),
        slot_eq dep la c hk T r k p,error_eq,Set.indicator_of_notMem (mt hs.mp h),sub_zero,add_zero]
  rw [he,integral_add
    (opportunity_integrable ((withheld_memLp dep la c hk T r k).integrable (by norm_num)))
    (opportunity_integrable ((cancelGain_memLp dep la c hk T r k).integrable (by norm_num)))]
  rfl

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

/-- The charge uses the posterior of the truncated advantage and
keeps the implemented receiver's skips at their actual price. -/
def feedbackRate (n : ℕ) : ℝ≥0∞ :=
  longRun fun t => (R : ℝ≥0∞)⁻¹ *
    (∑ i, ∑' j, ENNReal.ofReal (feedbackScore dep la c hk t i j n)) +
      ∫⁻ p, skipPrefix dep la c (kn := kn) t p ∂unifiedMeasure

omit [Fintype H] in
private theorem allowance_sum (n : ℕ) :
    let u : ℝ≥0 := ⟨max 0 (D - n*M),le_max_left ..⟩
    let z : CodedSolution H R Unit := CodedSolution.silence
    (R : ℝ≥0∞)⁻¹ * (∑ i, ∑' j, ENNReal.ofReal
      (∫ p, feedbackAllowance dep c T i j n p ∂unifiedMeasure)) =
      ∫⁻ p, (W p).accruedCost (z.plays (W p) la) {c with missed := u} T ∂unifiedMeasure := by
  intro u z
  let a i j p := ENNReal.ofReal (feedbackAllowance dep c T i j n p)
  have hm (i j) : Measurable (a i j) :=
    (Measurable.ite (measurableSet_lt ((Adaptive.Unified.unifiedWorld_measurableWorld dep).out i j)
      measurable_const) measurable_const measurable_const).ennreal_ofReal
  have hs i := Measurable.tsum (L := .unconditional ℕ) (hm i)
  have he (p) : (W p).accruedCost (z.plays (W p) la) {c with missed := u} T =
      (R : ℝ≥0∞)⁻¹ * ∑ i, ∑' j, a i j p := by
    have hz : z.plays (W p) la = fun _ _ => none :=
      funext fun i => funext fun j => CodedSolution.silence_plays_eq_none _ _ i j
    rw [hz,world_accruedCost_none_eq,World.accruedOutputs,mul_left_comm (u : ℝ≥0∞),mul_sum]
    refine congrArg _ (sum_congr rfl fun i _ => ?_)
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun j => ?_
    unfold a feedbackAllowance
    split
    · exact (mul_one _).trans ENNReal.ofReal_coe_nnreal.symm
    · rw [mul_zero,ENNReal.ofReal_zero]
  rw [lintegral_congr he,lintegral_const_mul _ (Finset.measurable_sum univ fun i _ => hs i),
    lintegral_finsetSum _ fun i _ => hs i]
  refine congrArg _ (sum_congr rfl fun i _ => ?_)
  rw [lintegral_tsum fun j => (hm i j).aemeasurable]
  refine tsum_congr fun j => ofReal_integral_eq_lintegral_ofReal
    (allowance_integrable dep c T i j n) (Eventually.of_forall fun p => ?_)
  unfold feedbackAllowance
  split
  · exact le_max_left ..
  · exact le_rfl

/-- Sum only over real output slots before taking the infinite-time
limit. A finite feedback horizon costs at most its residual break fee
times the physical output rate, irrespective of clock or network law. -/
theorem feedbackRate_bounds (n : ℕ) :
    let full := serviceExcessRate dep la c (kn := kn)
    feedbackRate dep la c hk n ∈ Set.Icc full
      (full + ENNReal.ofReal (positionTailRate dep.rate M D n)) := by
  let u : ℝ≥0 := ⟨max 0 (D - n*M),le_max_left ..⟩
  let z : CodedSolution H R Unit := CodedSolution.silence
  let count (t : Time) := ∫⁻ p, (W p).accruedCost (z.plays (W p) la)
    {c with missed := u} t ∂unifiedMeasure
  have hc : longRun count ≤ ENNReal.ofReal (positionTailRate dep.rate M D n) := by
    change _ ≤ ENNReal.ofReal ((u : ℝ) * dep.rate * Real.exp maxClockLogRateK)
    rw [maxClockLogRateK_eq]
    exact unified_silence_avgExpectedCost_le dep la {c with missed := u}
  dsimp only
  rw [Bellman.serviceExcessRate_eq dep la c hk]
  constructor
  · refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
    dsimp only
    rw [receiverLossPrefix_integral]
    exact add_le_add (mul_le_mul_right (sum_le_sum fun i _ => tsum_le_tsum fun j =>
      ENNReal.ofReal_le_ofReal (mean_slot_le_feedback dep la c hk t i j n).1) _) le_rfl
  refine le_trans ?_ ((Adaptive.Unified.longRun_add_le
    (fun t => ∫⁻ p, receiverLossPrefix dep la c hk t p ∂unifiedMeasure) count).trans
      (add_le_add le_rfl hc))
  refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
  dsimp only [count]
  rw [receiverLossPrefix_integral,← allowance_sum dep la c t n,add_right_comm,
    ← mul_add,← sum_add_distrib]
  refine add_le_add (mul_le_mul_right (sum_le_sum fun i _ => ?_) _) le_rfl
  rw [← tsum_add]
  exact tsum_le_tsum fun j => (ENNReal.ofReal_le_ofReal
    (mean_slot_le_feedback dep la c hk t i j n).2).trans (ENNReal.ofReal_add_le ..)

end Unisono.Solutions.Tight.Bellman.Decision
