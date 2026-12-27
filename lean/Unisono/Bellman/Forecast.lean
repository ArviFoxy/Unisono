-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Policy
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Local prediction of paired continuation costs

Use the sender's actual information at the decision. The comparator
includes changes to future observations and all six playback costs.
-/
@[expose] public noncomputable section

namespace Unisono.Solutions.Tight.Bellman
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel

set_option linter.concreteInstances false
variable [pop : WorldPrior ℝ] [TimingSupport pop]
variable {H : Type} {R : ℕ} {M : Type} [DecidableEq H]
  (dep : Deployment H R) (la : ℕ+) (c : Weights) (L : ℝ≥0) (n : ℕ)

variable [Fintype H] {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)

open Unisono.Spec.Streaming.RunMeasurable

variable (b : ℕ)

/-- Only the sender's observed events. In particular, neither the global
event ordinal nor the time in the simulator is exposed by this map. -/
@[instance_reducible] def information : MeasurableSpace (UnifiedSpace H R) :=
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  MeasurableSpace.comap (handoverView dep la c hk b) inferInstance

theorem information_le :
    information dep la c hk b ≤ inferInstanceAs (MeasurableSpace (UnifiedSpace H R)) := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  exact (measurable_handoverView dep la c hk b).comap_le

/-- The same information is available under every candidate before
this decision, including those that change the sender's next action. -/
theorem information_eq {τ : Policy dep la c kn} (h : before dep la c hk b τ) :
    let : MeasurableSpace H := ⊤
    let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
    information dep la c hk b = MeasurableSpace.comap
      (fun p => (τ.val.states (unifiedWorld dep p) la
        (handoverStep dep la c hk p b + 1)).views dep.sender) inferInstance := by
  dsimp only
  rw [funext (common_view dep la c hk b h)]
  rfl

/-- Compare the two entire rollouts on the same draw. A positive value
means the first continuation costs more. Take real values *after*
clipping so that even infinite accrued costs are charged at the cap. -/
def difference (π τ : Policy dep la c kn) (p : UnifiedSpace H R) : ℝ :=
  (clipped dep la c L n π.val p).toReal - (clipped dep la c L n τ.val p).toReal

omit [Fintype H] in
/-- For finite rollouts this is the native score comparison. -/
theorem difference_eq (π τ : Policy dep la c kn) (p : UnifiedSpace H R)
    (hπ : rate dep la c n π.val p ≠ ⊤) (hτ : rate dep la c n τ.val p ≠ ⊤) :
    difference dep la c L n π τ p = clippedDifference (cap dep c L).toReal
      (rate dep la c n π.val p).toReal (rate dep la c n τ.val p).toReal := by
  unfold difference clipped
  rw [ENNReal.toReal_min (cap_ne_top dep c L) hπ,ENNReal.toReal_min (cap_ne_top dep c L) hτ]
  rfl

omit [Fintype H] in
private theorem clipped_memLp (τ : Policy dep la c kn) :
    MemLp (fun p => (clipped dep la c L n τ.val p).toReal) 2 unifiedMeasure := by
  have hm := (measurable_clipped dep la c _ L n τ.property).ennreal_toReal
  refine MemLp.of_bound hm.aestronglyMeasurable (cap dep c L).toReal
    (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_mono (cap_ne_top dep c L) (min_le_left ..)

omit [Fintype H] in
theorem difference_memLp (π τ : Policy dep la c kn) :
    MemLp (difference dep la c L n π τ) 2 unifiedMeasure :=
  (clipped_memLp dep la c L n π).sub (clipped_memLp dep la c L n τ)

omit [Fintype H] in
theorem price_sub (π τ : Policy dep la c kn) :
    price dep la c L n π.val - price dep la c L n τ.val =
      ENNReal.ofReal (∫ p, difference dep la c L n π τ p ∂unifiedMeasure) := by
  have h (θ : Policy dep la c kn) :
      (∫ p, (clipped dep la c L n θ.val p).toReal ∂unifiedMeasure) =
        (price dep la c L n θ.val).toReal :=
    integral_toReal (measurable_clipped dep la c _ L n θ.property).aemeasurable
      (Eventually.of_forall fun _ => lt_of_le_of_lt (min_le_left ..) (lt_top_iff_ne_top.mpr
        (cap_ne_top dep c L)))
  have fin (θ : Policy dep la c kn) : price dep la c L n θ.val ≠ ⊤ :=
    ne_top_of_le_ne_top (cap_ne_top dep c L) (price_le_cap ..)
  have hi (θ : Policy dep la c kn) := (clipped_memLp dep la c L n θ).integrable (by norm_num)
  unfold difference
  rw [integral_sub (hi π) (hi τ),h,h,ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (fin π),ENNReal.ofReal_toReal (fin τ)]

/-- Any square-integrable local prediction of a *difference*. An
action-independent offset in predicted values cancels before scoring. -/
structure Prediction where
  readout : UnifiedSpace H R → ℝ
  observable : StronglyMeasurable[information dep la c hk b] readout
  square : MemLp readout 2 unifiedMeasure

/-- Posterior prediction for the control-relevant observable. It is a
benchmark under the complete prior. Evaluating it requires inference. -/
def bayes (π τ : Policy dep la c kn) : Prediction dep la c hk b where
  readout := unifiedMeasure[difference dep la c L n π τ | information dep la c hk b]
  observable := stronglyMeasurable_condExp
  square := (difference_memLp dep la c L n π τ).condExp (by norm_num)

/-- Expected squared prediction error under the complete world law. -/
def mse (x y : UnifiedSpace H R → ℝ) : ℝ :=
  ∫ p, (x p - y p)^2 ∂unifiedMeasure

section Projection
omit [DecidableEq H] [Fintype H] pop
variable {m : MeasurableSpace (UnifiedSpace H R)}
  (hm₀ : m ≤ Prod.instMeasurableSpace)
  {d y : UnifiedSpace H R → ℝ} (hd : MemLp d 2 unifiedMeasure)
  (hobs : StronglyMeasurable[m] y) (hy : MemLp y 2 unifiedMeasure)

include hm₀ hd hobs hy in
private theorem projection :
    let z := unifiedMeasure[d | m]
    let g := z - y
    (∫ p, g p * d p ∂unifiedMeasure) = ∫ p, g p * z p ∂unifiedMeasure := by
  intro z g
  have hg : StronglyMeasurable[m] g := stronglyMeasurable_condExp.sub hobs
  have h₂ : MemLp g 2 unifiedMeasure := (hd.condExp (by norm_num)).sub hy
  have he := condExp_mul_of_stronglyMeasurable_left hg (h₂.integrable_mul hd)
    (hd.integrable (by norm_num))
  exact (integral_condExp hm₀ (f := g * d) (μ := unifiedMeasure)).symm.trans (integral_congr_ae he)

include hm₀ hd hobs hy in
private theorem projection_mse :
    let z := unifiedMeasure[d | m]
    mse d y = mse d z + mse z y := by
  intro z
  let g := z - y
  have hz : MemLp z 2 unifiedMeasure := hd.condExp (by norm_num)
  have hg := hz.sub hy
  have hm := hg.integrable_mul hd
  have hm' := hg.integrable_mul hz
  have e (p) : (d p - y p)^2 =
      ((d p - z p)^2 + (z p - y p)^2) +
        2 * ((g*d) p - (g*z) p) := by
    simp only [g,Pi.mul_apply,Pi.sub_apply]
    ring
  have cross : (∫ p, (g*d) p ∂unifiedMeasure) = ∫ p, (g*z) p ∂unifiedMeasure :=
    projection hm₀ hd hobs hy
  unfold mse
  simp_rw [e]
  have h₁ : Integrable (fun p => (d p - z p)^2 + (z p - y p)^2) unifiedMeasure :=
    (hd.sub hz).integrable_sq.add hg.integrable_sq
  have h₂ : Integrable (fun p => 2 * ((g*d) p - (g*z) p)) unifiedMeasure :=
    (hm.sub hm').const_mul 2
  rw [integral_add h₁ h₂,
    integral_add (f := fun p => (d p - z p)^2) (g := fun p => (z p - y p)^2)
      (hd.sub hz).integrable_sq hg.integrable_sq,integral_const_mul,
    integral_sub hm hm',cross,sub_self,mul_zero,add_zero]

end Projection

/-- Only the excess squared loss over the Bayes risk is estimation
error. The remaining conditional variance can be large even for an
exact filter. This identity uses the actual sender observation field. -/
theorem bayes_mse (π τ : Policy dep la c kn) (f : Prediction dep la c hk b) :
    let d := difference dep la c L n π τ
    let z := (bayes dep la c L n hk b π τ).readout
    mse d f.readout = mse d z + mse z f.readout :=
  projection_mse (information_le dep la c hk b) (difference_memLp dep la c L n π τ)
    f.observable f.square

/-- The state retained by the live controller after ingesting the
handover. This is one specific compression of its local history. -/
@[instance_reducible] def memory : MeasurableSpace (UnifiedSpace H R) :=
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  MeasurableSpace.comap (fun p => runTightHost (AlgConfig.ofDeployment dep)
    (tightParamsOfDeployment dep la c kn) dep.sender
    ((handoverView dep la c hk b p).map toAlgEvent)) inferInstance

theorem memory_le : memory dep la c hk b ≤ information dep la c hk b := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  have e := (measurable_tightState (AlgConfig.ofDeployment dep)
    (tightParamsOfDeployment dep la c kn) dep.sender).comap_le
  have h := MeasurableSpace.comap_mono (g := handoverView dep la c hk b) e
  rw [MeasurableSpace.comap_comp] at h
  exact h

/-- A readout restricted to the controller state pays two separate
squared errors. The first measures information discarded by the state,
the second measures how well the readout uses what remains. -/
theorem readout_mse {d : UnifiedSpace H R → ℝ} (hd : MemLp d 2 unifiedMeasure)
    (f : Prediction dep la c hk b) (hf : StronglyMeasurable[memory dep la c hk b] f.readout) :
    let z := unifiedMeasure[d | information dep la c hk b]
    let r := unifiedMeasure[d | memory dep la c hk b]
    mse d f.readout - mse d z = mse z r + mse r f.readout := by
  intro z r
  have hm := memory_le dep la c hk b
  have hr : StronglyMeasurable[memory dep la c hk b] r := stronglyMeasurable_condExp
  have hp : mse d f.readout = mse d r + mse r f.readout :=
    projection_mse (hm.trans (information_le dep la c hk b)) hd hf f.square
  have he : mse d r = mse d z + mse z r := projection_mse
    (information_le dep la c hk b) hd (hr.mono hm) (hd.condExp (by norm_num))
  rw [hp,he,add_assoc,add_sub_cancel_left]

theorem memory_mse (π τ : Policy dep la c kn) (f : Prediction dep la c hk b)
    (hf : StronglyMeasurable[memory dep la c hk b] f.readout) :
    let d := difference dep la c L n π τ
    let z := (bayes dep la c L n hk b π τ).readout
    let r := unifiedMeasure[d | memory dep la c hk b]
    mse d f.readout - mse d z = mse z r + mse r f.readout :=
  readout_mse dep la c hk b (difference_memLp dep la c L n π τ) f hf

omit [DecidableEq H] [Fintype H] pop in
private theorem mean_le_rms (x : UnifiedSpace H R → ℝ) (h : MemLp x 2 unifiedMeasure) :
    (∫ p, x p ∂unifiedMeasure) ≤ Real.sqrt (∫ p, x p ^ 2 ∂unifiedMeasure) := by
  let a := ∫ p, x p ∂unifiedMeasure
  have hx := h.integrable (by norm_num)
  have h0 : 0 ≤ ∫ p, (x p ^ 2 - (2*a) * x p) + a^2 ∂unifiedMeasure :=
    integral_nonneg fun p => by
      change 0 ≤ x p ^ 2 - 2*a*x p + a^2
      linarith only [sq_nonneg (x p - a)]
  have hi : Integrable (fun p => x p^2 - (2*a) * x p) unifiedMeasure :=
    h.integrable_sq.sub (hx.const_mul (2*a))
  rw [integral_add hi (integrable_const (a^2)),
    integral_sub h.integrable_sq (hx.const_mul _),integral_const_mul,integral_const,
    probReal_univ,one_smul] at h0
  apply Real.le_sqrt_of_sq_le
  unfold a at h0
  linarith only [h0]

/-- Posterior of the same paired price given only the state retained
by the actual sender. This benchmark needs no state from a competing
deployment and does not give the controller access to future draws. -/
def stateBayes (π τ : Policy dep la c kn) : Prediction dep la c hk b where
  readout := unifiedMeasure[difference dep la c L n π τ | memory dep la c hk b]
  observable := (show StronglyMeasurable[memory dep la c hk b] _ from
    stronglyMeasurable_condExp).mono (memory_le dep la c hk b)
  square := (difference_memLp dep la c L n π τ).condExp (by norm_num)

/-- For a signed comparison of two fixed policies, both posterior
means integrate to the same price difference. The smaller RMS error
therefore suffices. This does not equate the policies available with
and without the discarded history. -/
def forecastError (π τ : Policy dep la c kn) (f : Prediction dep la c hk b) : ℝ :=
  Real.sqrt (min (mse (bayes dep la c L n hk b π τ).readout f.readout)
    (mse (stateBayes dep la c L n hk b π τ).readout f.readout))

/-- For a predictor computed from the retained state, the discarded
history is already reflected in the policies' costs. It is not
charged again as estimation error. -/
theorem forecastError_state (π τ : Policy dep la c kn) (f : Prediction dep la c hk b)
    (hf : StronglyMeasurable[memory dep la c hk b] f.readout) :
    forecastError dep la c L n hk b π τ f =
      Real.sqrt (mse (stateBayes dep la c L n hk b π τ).readout f.readout) := by
  have h := memory_mse dep la c L n hk b π τ f hf
  dsimp only at h
  rw [bayes_mse dep la c L n hk b π τ f,add_sub_cancel_left] at h
  unfold forecastError
  apply congrArg Real.sqrt
  apply min_eq_right
  rw [h]
  exact le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)

/-- A squared-error estimate for any observable price. Matching the
target in mean suffices for the reference predictor z. -/
theorem prediction_mean_error (d : UnifiedSpace H R → ℝ)
    (f z : Prediction dep la c hk b)
    (hz : (∫ p, z.readout p ∂unifiedMeasure) = ∫ p, d p ∂unifiedMeasure) :
    |(∫ p, d p ∂unifiedMeasure) - ∫ p, f.readout p ∂unifiedMeasure| ≤
      Real.sqrt (mse z.readout f.readout) := by
  have h := mean_le_rms (z.readout - f.readout) (z.square.sub f.square)
  have h' := mean_le_rms (f.readout - z.readout) (f.square.sub z.square)
  simp only [Pi.sub_apply] at h h'
  rw [integral_sub (z.square.integrable (by norm_num)) (f.square.integrable (by norm_num)),hz] at h
  rw [integral_sub (f.square.integrable (by norm_num)) (z.square.integrable (by norm_num)),hz] at h'
  simp_rw [sub_sq_comm (f.readout _) (z.readout _)] at h'
  exact abs_sub_le_iff.mpr ⟨h,h'⟩

theorem forecast_mean_error (π τ : Policy dep la c kn) (f : Prediction dep la c hk b) :
    |(∫ p, difference dep la c L n π τ p ∂unifiedMeasure) -
      ∫ p, f.readout p ∂unifiedMeasure| ≤ forecastError dep la c L n hk b π τ f := by
  let d := difference dep la c L n π τ
  have bound := prediction_mean_error dep la c hk b d f
  unfold forecastError
  rw [min_def]
  split
  · exact bound (bayes dep la c L n hk b π τ) (integral_condExp (information_le dep la c hk b))
  · exact bound (stateBayes dep la c L n hk b π τ) (integral_condExp
      ((memory_le dep la c hk b).trans (information_le dep la c hk b)))

/-- Retain the sign until after the expectation to credit decisions
predicted to be better. All prices are already divided by the horizon. -/
def forecastCharge (π τ : Policy dep la c kn) (f : Prediction dep la c hk b) : ℝ≥0∞ :=
  ENNReal.ofReal ((∫ p, f.readout p ∂unifiedMeasure) + forecastError dep la c L n hk b π τ f)

theorem price_sub_le_forecast (π τ : Policy dep la c kn) (f : Prediction dep la c hk b) :
    price dep la c L n π.val - price dep la c L n τ.val ≤
      forecastCharge dep la c L n hk b π τ f := by
  rw [price_sub]
  exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mp
    (abs_sub_le_iff.mp (forecast_mean_error dep la c L n hk b π τ f)).1)

/-- The excess charged for estimating a pair is at most twice its
posterior RMS error. This controls the bound's approximation error,
not the actual cost of committing to the chosen action. -/
theorem forecastCharge_le (π τ : Policy dep la c kn) (f : Prediction dep la c hk b) :
    forecastCharge dep la c L n hk b π τ f ≤
      price dep la c L n π.val - price dep la c L n τ.val +
        ENNReal.ofReal (2 * forecastError dep la c L n hk b π τ f) := by
  rw [price_sub]
  refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
  linarith only [(abs_sub_le_iff.mp (forecast_mean_error dep la c L n hk b π τ f)).2]

theorem forecastCharge_bayes (π τ : Policy dep la c kn) :
    forecastCharge dep la c L n hk b π τ (bayes dep la c L n hk b π τ) =
      price dep la c L n π.val - price dep la c L n τ.val := by
  refine le_antisymm ((forecastCharge_le dep la c L n hk b π τ _).trans ?_)
    (price_sub_le_forecast ..)
  have h : forecastError dep la c L n hk b π τ (bayes dep la c L n hk b π τ) = 0 := by
    unfold forecastError
    apply Real.sqrt_eq_zero_of_nonpos
    exact (min_le_left ..).trans (by simp [mse])
  rw [h,mul_zero,ENNReal.ofReal_zero,add_zero]

theorem forecastCharge_stateBayes (π τ : Policy dep la c kn) :
    forecastCharge dep la c L n hk b π τ (stateBayes dep la c L n hk b π τ) =
      price dep la c L n π.val - price dep la c L n τ.val := by
  refine le_antisymm ((forecastCharge_le dep la c L n hk b π τ _).trans ?_)
    (price_sub_le_forecast ..)
  rw [forecastError_state _ _ _ _ _ _ _ _ _ _ stronglyMeasurable_condExp]
  simp [mse]

/-- For each possible alternative, compare against the best continuation
with our prescription fixed. There is no requirement that a best
continuation exist. Both optimizations are outside the expectation. -/
def senderCharge (f : Policy dep la c kn → Policy dep la c kn → Prediction dep la c hk b) :
    ℝ≥0∞ :=
  ⨆ τ, ⨆ _ : before dep la c hk b τ,
    ⨅ π, ⨅ _ : afterAction dep la c hk b (live dep la c hk) π,
      forecastCharge dep la c L n hk b π τ (f π τ)

theorem senderLoss_le_charge
    (f : Policy dep la c kn → Policy dep la c kn → Prediction dep la c hk b) :
    senderLoss dep la c L n hk b ≤ senderCharge dep la c L n hk b f := by
  unfold senderLoss value senderCharge
  simp only [ENNReal.sub_iInf]
  refine iSup_mono fun τ => iSup_mono fun _ => le_iInf fun π => le_iInf fun hπ => ?_
  have hc : chosenValue dep la c L n hk b ≤ price dep la c L n π.val :=
    iInf_le_of_le π (iInf_le_of_le hπ le_rfl)
  exact (tsub_le_tsub hc le_rfl).trans (price_sub_le_forecast dep la c L n hk b π τ (f π τ))

omit pop in
private theorem iInf_sub_finite {ι : Sort*} (f : ι → ℝ≥0∞) {a : ℝ≥0∞} (ha : a ≠ ⊤) :
    (⨅ i, f i - a) = (⨅ i, f i) - a := by
  refine le_antisymm ?_ (le_iInf fun i => tsub_le_tsub (iInf_le _ i) le_rfl)
  by_cases h : a ≤ ⨅ i, f i
  · apply ENNReal.le_of_add_le_add_right ha
    rw [ENNReal.iInf_add,tsub_add_cancel_of_le h]
    exact le_iInf fun i => iInf_le_of_le i (tsub_add_cancel_of_le (h.trans (iInf_le f i))).le
  · rw [le_iInf_iff, not_forall] at h
    obtain ⟨i,hi⟩ := h
    exact iInf_le_of_le i ((tsub_eq_zero_of_le (le_of_not_ge hi)).trans_le bot_le)

/-- With exact conditional predictions, no relaxation is introduced
by this estimation and control split, even without attained infima. -/
theorem senderCharge_bayes :
    senderCharge dep la c L n hk b (bayes dep la c L n hk b) = senderLoss dep la c L n hk b := by
  unfold senderCharge senderLoss value
  simp only [forecastCharge_bayes,ENNReal.sub_iInf]
  refine iSup_congr fun τ => iSup_congr fun _ => ?_
  have ht : price dep la c L n τ.val ≠ ⊤ :=
    ne_top_of_le_ne_top (cap_ne_top dep c L) (price_le_cap ..)
  simp_rw [iInf_sub_finite _ ht]
  rfl

/-- The smaller information set suffices for this *pricing* identity.
The chosen action itself need not be optimal under either information set. -/
theorem senderCharge_stateBayes :
    senderCharge dep la c L n hk b (stateBayes dep la c L n hk b) =
      senderLoss dep la c L n hk b := by
  rw [← senderCharge_bayes dep la c L n hk b]
  unfold senderCharge
  simp only [forecastCharge_bayes,forecastCharge_stateBayes]

/-- Uniform error for the comparisons that enter this sender decision.
Only admissible continuations with the required prefix participate. -/
def pricedWithin (f : Policy dep la c kn → Policy dep la c kn → Prediction dep la c hk b)
    (ε : ℝ≥0∞) : Prop :=
  ∀ τ, before dep la c hk b τ →
    ∀ π, afterAction dep la c hk b (live dep la c hk) π →
      ENNReal.ofReal (2 * forecastError dep la c L n hk b π τ (f π τ)) ≤ ε

theorem senderCharge_le_loss
    (f : Policy dep la c kn → Policy dep la c kn → Prediction dep la c hk b)
    {ε : ℝ≥0∞} (hf : pricedWithin dep la c L n hk b f ε) :
    senderCharge dep la c L n hk b f ≤ senderLoss dep la c L n hk b + ε := by
  rw [← senderCharge_bayes dep la c L n hk b]
  unfold senderCharge
  refine iSup_le fun τ => iSup_le fun ht => ?_
  have h := le_iSup_of_le τ (f := fun τ => ⨆ _ : before dep la c hk b τ,
    ⨅ π, ⨅ _ : afterAction dep la c hk b (live dep la c hk) π,
      forecastCharge dep la c L n hk b π τ (bayes dep la c L n hk b π τ))
    (le_iSup_of_le ht le_rfl)
  refine le_trans ?_ (add_le_add h le_rfl)
  simp only [ENNReal.iInf_add,forecastCharge_bayes]
  exact iInf_mono fun π => iInf_mono fun hp =>
    (forecastCharge_le dep la c L n hk b π τ (f π τ)).trans
      (add_le_add le_rfl (hf τ ht π hp))

/-- An unconditional end-to-end inequality for any family of local
predictions. Each label concerns a pair of closed loops, including all
six costs. The controller and forecasts receive no prior draw. Computing
or bounding the continuation searches and Bayes risks remains open. -/
theorem excess_le_forecasts (B : ℕ → ℕ)
    (f : ℕ → (j : ℕ) → Policy dep la c kn → Policy dep la c kn → Prediction dep la c hk j)
    {τ : CodedSolution H R M} (hτ : UnifiedCompared dep la c kn.speedBound M τ) :
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    limsup (fun k => losses dep la c L k hk (B k)
      (fun j => senderCharge dep la c L k hk j (f k j))) atTop := by
  refine (excess_le_losses dep la c L hk B hτ).trans (limsup_le_limsup ?_)
  filter_upwards with k
  exact add_le_add (add_le_add (add_le_add le_rfl (sum_le_sum fun j _ =>
    add_le_add (senderLoss_le_charge dep la c L k hk j (f k j)) le_rfl)) le_rfl) le_rfl

end Unisono.Solutions.Tight.Bellman
