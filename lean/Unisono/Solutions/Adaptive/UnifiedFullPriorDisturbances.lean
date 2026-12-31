-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Solutions.Adaptive.UnifiedQueueModulation
public import Unisono.Solutions.Adaptive.UnifiedTransportLaws
public import Unisono.Spec.Models.UnifiedWorldKernelBridge
public import Unisono.Solutions.Adaptive.UnifiedBoundKernel

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.Processes (Cells cellsLaw pausedPath pausedPath_zero pausedPath_monotone pausedPath_rightContinuous measurable_pausedPath)
open Unisono.Spec.Streaming (continuous_tanh)
open Unisono.Solutions.Adaptive

variable {H : Type} {R : ℕ}

open Unisono.Solutions.Adaptive.UnifiedBoundKernel
  (queueMoments networkVariance mixedQueueTerm hostMixTerm hostPauseMoments)

section ConstantsAndHelpers

set_option linter.concreteInstances false

/-- Both rate and work use the same latent score. In the rate integral
the duration slope subtracts from the load slope before squaring. -/
theorem queueMoments_real (c k v : ℝ) (l : Logit ℝ) (d : Durations ℝ) :
    queueMoments c k v l d =
      (c * k * Real.exp (l.intercept + 1 + (l.slope^2 * v + l.sd^2) / 2),
       c * k * (1 / d.first + 1 / d.second) *
         Real.exp (l.intercept + 1 + ((l.slope - d.slope)^2 * v + l.sd^2 + d.logSd^2) / 2)) := by
  have two : (UnifiedWorldKernel.sQ 2 1 : ℝ) = 2 := by
    change ((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 2
    norm_num
  unfold queueMoments
  simp only [two, sq]
  rfl

private theorem queueMoments_pos {c k : ℝ} (v : ℝ) (l : Logit ℝ) {d : Durations ℝ}
    (hc : 0 < c) (hk : 0 < k) (hd₁ : 0 < d.first) (hd₂ : 0 < d.second) :
    0 < (queueMoments c k v l d).1 ∧ 0 < (queueMoments c k v l d).2 := by
  rw [queueMoments_real]
  exact ⟨mul_pos (mul_pos hc hk) (Real.exp_pos _), mul_pos (mul_pos (mul_pos hc hk)
    (add_pos (one_div_pos.mpr hd₁) (one_div_pos.mpr hd₂))) (Real.exp_pos _)⟩

section PopulationQueues
variable [p : WorldPrior ℝ]

open Unisono.Spec.UnifiedWorldKernel in
theorem mixedQueueTerm_real (cap b a : ℝ) (l : Logit ℝ) (d : Durations ℝ) :
    mixedQueueTerm cap b a l d = cap * b * Real.exp (l.intercept + 1 + a * p.mixtureCenter -
      (Real.log d.first + Real.log d.second)/2 +
      (l.sd^2 + (a * p.mixtureWidth)^2 + d.logSd^2/2)/2) := by
  rw [mixedQueueTerm,show (sAdd s1 s1 : ℝ) = 2 from one_add_one_eq_two,sq,sq,sq]
  rfl

open Unisono.Spec.UnifiedWorldKernel in
private theorem hostMixTerm_real (a : ℝ) :
    hostMixTerm a = mixedQueueTerm p.hostLoadCap
      (Real.exp ((p.osLoad.slope - p.osPause.slope)^2/2)) a p.osLoad p.osPause := by
  rw [hostMixTerm,show (sAdd s1 s1 : ℝ) = 2 from one_add_one_eq_two,sq]
  rfl

def fpHostPausedLoad : ℝ := (hostPauseMoments : ℝ × ℝ).1
def fpHostPausedRate : ℝ := (hostPauseMoments : ℝ × ℝ).2

open Unisono.Spec.UnifiedWorldKernel in
theorem fpHostPausedRate_eq : fpHostPausedRate =
    min (queueMoments p.hostLoadCap 1 1 p.osLoad p.osPause).2
      ((hostMixTerm (1/2 : ℝ) + hostMixTerm (-(1/2) : ℝ))/2) := by
  rw [fpHostPausedRate,hostPauseMoments,show (sAdd s1 s1 : ℝ) = 2 from one_add_one_eq_two]
  rfl

variable [hs : TimingSupport p]

theorem fpHostPaused_pos : 0 < fpHostPausedLoad ∧ 0 < fpHostPausedRate := by
  have hc := (hs.fractions p.hostLoadCap (by simp [WorldPrior.fractions])).1
  have h := queueMoments_pos (d := p.osPause) 1 p.osLoad hc (k := 1) (by norm_num)
    (hs.positive _ (by simp [WorldPrior.positiveInputs]))
    (hs.positive _ (by simp [WorldPrior.positiveInputs]))
  have hp (a : ℝ) : 0 < hostMixTerm a := by
    rw [hostMixTerm_real,mixedQueueTerm_real]
    exact mul_pos (mul_pos hc (Real.exp_pos _)) (Real.exp_pos _)
  rw [fpHostPausedRate_eq]
  exact ⟨h.1,lt_min h.2 (div_pos (add_pos (hp _) (hp _)) (by norm_num))⟩

theorem fpHostPausedLoad_nonneg : 0 ≤ fpHostPausedLoad := fpHostPaused_pos.1.le
theorem fpHostPausedRate_nonneg : 0 ≤ fpHostPausedRate := fpHostPaused_pos.2.le

def fpMediumStormLoad : ℝ := (queueMoments p.hostLoadCap 1 networkVariance p.mediumLoad p.mediumStorm).1
def fpMediumStormRate : ℝ := (queueMoments p.hostLoadCap 1 networkVariance p.mediumLoad p.mediumStorm).2

theorem fpMediumStorm_pos : 0 < fpMediumStormLoad ∧ 0 < fpMediumStormRate :=
  queueMoments_pos (d := p.mediumStorm) networkVariance p.mediumLoad
    (hs.fractions p.hostLoadCap (by simp [WorldPrior.fractions])).1 (k := 1) (by norm_num)
    (hs.positive _ (by simp [WorldPrior.positiveInputs]))
    (hs.positive _ (by simp [WorldPrior.positiveInputs]))

theorem fpMediumStormLoad_nonneg : 0 ≤ fpMediumStormLoad := fpMediumStorm_pos.1.le
theorem fpMediumStormRate_nonneg : 0 ≤ fpMediumStormRate := fpMediumStorm_pos.2.le

def fpLinkPausedLoad : ℝ := (queueMoments p.linkLoadCap 2 networkVariance p.linkLoad p.linkPause).1
def fpLinkPausedRate : ℝ := (queueMoments p.linkLoadCap 2 networkVariance p.linkLoad p.linkPause).2

theorem fpLinkPaused_pos : 0 < fpLinkPausedLoad ∧ 0 < fpLinkPausedRate :=
  queueMoments_pos (d := p.linkPause) networkVariance p.linkLoad
    (hs.fractions p.linkLoadCap (by simp [WorldPrior.fractions])).1 (k := 2) (by norm_num)
    (hs.positive _ (by simp [WorldPrior.positiveInputs]))
    (hs.positive _ (by simp [WorldPrior.positiveInputs]))

theorem fpLinkPausedLoad_nonneg : 0 ≤ fpLinkPausedLoad := fpLinkPaused_pos.1.le
theorem fpLinkPausedRate_nonneg : 0 ≤ fpLinkPausedRate := fpLinkPaused_pos.2.le

def fpOutageLoad : ℝ := (queueMoments p.linkLoadCap 2 networkVariance p.outageLoad p.outage).1
def fpOutageRate : ℝ := (queueMoments p.linkLoadCap 2 networkVariance p.outageLoad p.outage).2

theorem fpOutage_pos : 0 < fpOutageLoad ∧ 0 < fpOutageRate :=
  queueMoments_pos (d := p.outage) networkVariance p.outageLoad
    (hs.fractions p.linkLoadCap (by simp [WorldPrior.fractions])).1 (k := 2) (by norm_num)
    (hs.positive _ (by simp [WorldPrior.positiveInputs]))
    (hs.positive _ (by simp [WorldPrior.positiveInputs]))

theorem fpOutageLoad_nonneg : 0 ≤ fpOutageLoad := fpOutage_pos.1.le
theorem fpOutageRate_nonneg : 0 ≤ fpOutageRate := fpOutage_pos.2.le

def fpChannelStormLoad : ℝ := (queueMoments p.channelLoadCap 1 1 p.channelLoad p.channelStorm).1
def fpChannelStormRate : ℝ := (queueMoments p.channelLoadCap 1 1 p.channelLoad p.channelStorm).2

theorem fpChannelStorm_pos : 0 < fpChannelStormLoad ∧ 0 < fpChannelStormRate :=
  queueMoments_pos (d := p.channelStorm) 1 p.channelLoad
    (hs.fractions p.channelLoadCap (by simp [WorldPrior.fractions])).1 (k := 1) (by norm_num)
    (hs.positive _ (by simp [WorldPrior.positiveInputs]))
    (hs.positive _ (by simp [WorldPrior.positiveInputs]))

theorem fpChannelStormLoad_nonneg : 0 ≤ fpChannelStormLoad := fpChannelStorm_pos.1.le
theorem fpChannelStormRate_nonneg : 0 ≤ fpChannelStormRate := fpChannelStorm_pos.2.le

end PopulationQueues

section BiasMoments

variable [p : WorldPrior ℝ]

/-- Replacing the load sigmoid by its exponential envelope bounds episode work per second. -/
def fpDevBiasLoad : ℝ :=
  p.biasCap * Real.exp (p.biasLoad.intercept + p.biasLoad.slope^2 / 2 + p.biasLoad.sd^2 / 2)

/-- Episode intensity uses the expectation of the reciprocal duration. -/
def fpDevBiasRate : ℝ :=
  p.biasCap * (1 / p.biasDuration.median) * Real.exp (p.biasLoad.intercept +
    p.biasLoad.slope^2 / 2 + p.biasLoad.sd^2 / 2 + p.biasDuration.logSd^2 / 2)

/-- The second-moment estimate for queue work uses duration itself. -/
def biasLoadDuration : ℝ :=
  p.biasCap * p.biasDuration.median * Real.exp (p.biasLoad.intercept +
    p.biasLoad.slope^2 / 2 + p.biasLoad.sd^2 / 2 + p.biasDuration.logSd^2 / 2)

def biasAmplitudeSq : ℝ := p.biasSize.median^2 * Real.exp (2 * p.biasSize.logSd^2)

theorem biasMoments_real : (UnifiedBoundKernel.biasMoments : ℝ × ℝ × ℝ × ℝ) =
    (fpDevBiasLoad, fpDevBiasRate, biasLoadDuration, biasAmplitudeSq) := by
  have two : (UnifiedWorldKernel.sQ 2 1 : ℝ) = 2 := by
    change ((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 2
    norm_num
  unfold UnifiedBoundKernel.biasMoments fpDevBiasLoad fpDevBiasRate biasLoadDuration biasAmplitudeSq
  simp only [two, sq]
  rfl

variable [hs : TimingSupport p]

theorem fpDevBias_pos :
    0 < fpDevBiasLoad ∧ 0 < fpDevBiasRate ∧ 0 < biasLoadDuration ∧ 0 < biasAmplitudeSq := by
  have hc := (hs.fractions p.biasCap (by simp [WorldPrior.fractions])).1
  have hd : 0 < p.biasDuration.median := hs.positive _ (by simp [WorldPrior.positiveInputs])
  have ha : 0 < p.biasSize.median := hs.positive _ (by simp [WorldPrior.positiveInputs])
  unfold fpDevBiasLoad fpDevBiasRate biasLoadDuration biasAmplitudeSq
  exact ⟨by positivity, by positivity, by positivity, by positivity⟩

theorem fpDevBiasLoad_nonneg : 0 ≤ fpDevBiasLoad := fpDevBias_pos.1.le
theorem fpDevBiasRate_nonneg : 0 ≤ fpDevBiasRate := fpDevBias_pos.2.1.le

/-- The magnitude draw in one regime has this second moment, regardless of its sign. -/
theorem biasMagnitude_sq (x : Option (Fin R)) (m : ℤ) :
    ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (PathSample.logNorm (Real.log p.biasSize.median)
      p.biasSize.logSd (θ (.devBiasParam x BiasDraw.magnitude m)) ^ 2) ∂hyperMeasure =
      ENNReal.ofReal biasAmplitudeSq := by
  have ha : 0 < p.biasSize.median := hs.positive _ (by simp [WorldPrior.positiveInputs])
  let f := fun z : ℝ => ENNReal.ofReal (Real.exp (Real.log p.biasSize.median + p.biasSize.logSd * z) ^ 2)
  have hm : Measurable f := by unfold f; fun_prop
  have hz := hasLaw_hyperCoord_fp (HyperCoord.devBiasParam x BiasDraw.magnitude m : HyperCoord H R)
  refine (hz.lintegral_comp hm.aemeasurable).trans ?_
  refine (logNorm_lintegral_pow_eq _ _ 2).trans ?_
  unfold biasAmplitudeSq
  rw [Real.exp_add, Real.exp_natCast_mul, Real.exp_log ha]
  push_cast
  congr 3
  ring

end BiasMoments

set_option linter.concreteInstances false in
/-- Population mean of the independent target-switch intensity, per second. -/
def fpTargetSwRateMean [population : WorldPrior ℝ] : ℝ :=
  Real.exp (Real.log population.targetSwitchRate.median + population.targetSwitchRate.logSd ^ 2 / 2)

/-- Helper: `∫⁻ θ, ofReal (c * exp (μ + a * X θ + b * Z θ))` when `X` and `Z` are independent,
`Z ~ N(0, 1)`, and `∫⁻ θ, ofReal (exp (a * X θ)) ≤ ofReal M_X`. -/
private theorem fp_lintegral_const_exp_add {X Z : HyperSpace H R → ℝ}
    (hXm : Measurable X) (hZm : Measurable Z)
    (hind : IndepFun X Z hyperMeasure)
    (hZlaw : HasLaw Z (gaussianReal 0 1) hyperMeasure)
    {c μ a b M_X : ℝ} (hc : 0 ≤ c) (hMX : 0 ≤ M_X)
    (hXint : ∫⁻ θ, ENNReal.ofReal (Real.exp (a * X θ)) ∂hyperMeasure ≤ ENNReal.ofReal M_X) :
    ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (c * Real.exp (μ + a * X θ + b * Z θ)) ∂hyperMeasure
      ≤ ENNReal.ofReal (c * M_X * Real.exp (μ + b ^ 2 / 2)) := by
  have hrew : ∀ θ : HyperSpace H R,
      ENNReal.ofReal (c * Real.exp (μ + a * X θ + b * Z θ))
        = ENNReal.ofReal (c * Real.exp μ)
          * (ENNReal.ofReal (Real.exp (a * X θ))
            * ENNReal.ofReal (Real.exp (b * Z θ))) := fun θ => by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
      ← Real.exp_add, mul_assoc, ← Real.exp_add]
    congr 2; congr 1; ring
  simp_rw [hrew]
  have h1m : Measurable fun θ => ENNReal.ofReal (Real.exp (a * X θ)) := by fun_prop
  have h2m : Measurable fun θ => ENNReal.ofReal (Real.exp (b * Z θ)) := by fun_prop
  have hind' : IndepFun (fun θ => ENNReal.ofReal (Real.exp (a * X θ)))
      (fun θ => ENNReal.ofReal (Real.exp (b * Z θ))) hyperMeasure :=
    hind.comp (by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (a * x)))
      (by fun_prop : Measurable fun z : ℝ => ENNReal.ofReal (Real.exp (b * z)))
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_mul_of_indepFun h1m h2m hind',
    lintegral_exp_of_hasLaw_gaussian hZlaw b]
  calc ENNReal.ofReal (c * Real.exp μ) *
          ((∫⁻ θ, ENNReal.ofReal (Real.exp (a * X θ)) ∂hyperMeasure)
            * ENNReal.ofReal (Real.exp (b ^ 2 / 2)))
      ≤ ENNReal.ofReal (c * Real.exp μ)
          * (ENNReal.ofReal M_X * ENNReal.ofReal (Real.exp (b ^ 2 / 2))) := by gcongr
    _ = ENNReal.ofReal (c * M_X * Real.exp (μ + b ^ 2 / 2)) := by
        rw [← ENNReal.ofReal_mul hMX, ← ENNReal.ofReal_mul (by positivity), Real.exp_add]
        congr 1; ring

/-- Helper: `∫⁻ θ, ofReal (c * exp (μ + a * X θ + b₁ * Z₁ θ + b₂ * Z₂ θ))` when `(X, Z₁)` is
independent of `Z₂`, `X` is independent of `Z₁`, `Z₁, Z₂ ~ N(0, 1)`. -/
private theorem fp_lintegral_const_exp_add2 {X Z₁ Z₂ : HyperSpace H R → ℝ}
    (hXm : Measurable X) (hZ₁m : Measurable Z₁) (hZ₂m : Measurable Z₂)
    (hind1 : IndepFun X Z₁ hyperMeasure)
    (hind2 : IndepFun (fun θ => (X θ, Z₁ θ)) Z₂ hyperMeasure)
    (hZ₁law : HasLaw Z₁ (gaussianReal 0 1) hyperMeasure)
    (hZ₂law : HasLaw Z₂ (gaussianReal 0 1) hyperMeasure)
    {c μ a b₁ b₂ M_X : ℝ} (hc : 0 ≤ c) (hMX : 0 ≤ M_X)
    (hXint : ∫⁻ θ, ENNReal.ofReal (Real.exp (a * X θ)) ∂hyperMeasure ≤ ENNReal.ofReal M_X) :
    ∫⁻ θ : HyperSpace H R,
        ENNReal.ofReal (c * Real.exp (μ + a * X θ + b₁ * Z₁ θ + b₂ * Z₂ θ)) ∂hyperMeasure
      ≤ ENNReal.ofReal (c * M_X * Real.exp (μ + b₁ ^ 2 / 2 + b₂ ^ 2 / 2)) := by
  have hrew : ∀ θ : HyperSpace H R,
      ENNReal.ofReal (c * Real.exp (μ + a * X θ + b₁ * Z₁ θ + b₂ * Z₂ θ))
        = ENNReal.ofReal (c * Real.exp (μ + a * X θ + b₁ * Z₁ θ))
          * ENNReal.ofReal (Real.exp (b₂ * Z₂ θ)) := fun θ => by
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
  simp_rw [hrew]
  have h1m : Measurable fun θ => ENNReal.ofReal (c * Real.exp (μ + a * X θ + b₁ * Z₁ θ)) := by
    fun_prop
  have h2m : Measurable fun θ => ENNReal.ofReal (Real.exp (b₂ * Z₂ θ)) := by fun_prop
  have hind' : IndepFun (fun θ => ENNReal.ofReal (c * Real.exp (μ + a * X θ + b₁ * Z₁ θ)))
      (fun θ => ENNReal.ofReal (Real.exp (b₂ * Z₂ θ))) hyperMeasure :=
    hind2.comp
      (by fun_prop : Measurable fun q : ℝ × ℝ =>
        ENNReal.ofReal (c * Real.exp (μ + a * q.1 + b₁ * q.2)))
      (by fun_prop : Measurable fun z : ℝ => ENNReal.ofReal (Real.exp (b₂ * z)))
  rw [lintegral_mul_of_indepFun h1m h2m hind', lintegral_exp_of_hasLaw_gaussian hZ₂law b₂]
  have h1 := fp_lintegral_const_exp_add hXm hZ₁m hind1 hZ₁law hc hMX hXint (μ := μ) (b := b₁)
  calc _ ≤ ENNReal.ofReal (c * M_X * Real.exp (μ + b₁ ^ 2 / 2))
            * ENNReal.ofReal (Real.exp (b₂ ^ 2 / 2)) := by gcongr
    _ = ENNReal.ofReal (c * M_X * Real.exp (μ + b₁ ^ 2 / 2 + b₂ ^ 2 / 2)) := by
        rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]

end ConstantsAndHelpers

section FullPriorSevenCox

/-- A fallback bound on the start intensity, independent of the mixing weight. -/
private theorem separate_intensity {load J w a b : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) 1)
    (ha : 0 < a) (hb : 0 < b) (h : load ≤ J) (hn : 0 ≤ J) :
    load / (w * a + (1 - w) * b) ≤ J * (a⁻¹ + b⁻¹) := by
  have hd := add_pos (mul_pos hw.1 ha) (mul_pos (sub_pos.mpr hw.2) hb)
  rw [div_eq_mul_inv]
  exact mul_le_mul h (inv_convex_comb_le hw.1 hw.2 ha hb) (inv_nonneg.mpr hd.le) hn

/-- Helper: algebraic simplification of
`c * exp (μ₁ + a₁*X + b₁*g₁) / logNorm (log d + a₂*X) b₂ g₂`. -/
private theorem fp_exp_mul_logNorm_inv {c d μ₁ a₁ a₂ b₁ b₂ X g₁ g₂ : ℝ} (hd : 0 < d) :
    c * Real.exp (μ₁ + a₁ * X + b₁ * g₁) * (PathSample.logNorm (Real.log d + a₂ * X) b₂ g₂)⁻¹
      = c * d⁻¹ * Real.exp (μ₁ + (a₁ - a₂) * X + b₁ * g₁ + (-b₂) * g₂) := by
  unfold PathSample.logNorm
  rw [← Real.exp_neg, mul_assoc, ← Real.exp_add,
    show μ₁ + a₁ * X + b₁ * g₁ + -(Real.log d + a₂ * X + b₂ * g₂)
      = -Real.log d + (μ₁ + (a₁ - a₂) * X + b₁ * g₁ + (-b₂) * g₂) by ring,
    Real.exp_add, Real.exp_neg, Real.exp_log hd]
  ring

section TwoPhase
open QueueModulation (ratio ratio_mem factor factorAt Envelope Reads Driver modulated)

set_option linter.concreteInstances false
variable [p : WorldPrior ℝ]

/-- Separate pointwise envelopes for work and starts. The combined
start intensity uses the actual mixture mean in each regime. -/
private def Covers (T : Set (HyperCoord H R))
    (load : HyperSpace H R → Time → ℝ) (m₁ m₂ w : HyperSpace H R → ℝ)
    (bound : ℝ × ℝ) : Prop :=
  (∃ C : HyperSpace H R → Time → ℝ, (∀ θ u, load θ u ≤ C θ u) ∧
    Envelope T C (ratio * bound.1)) ∧
  (∃ J : HyperSpace H R → Time → ℝ,
    (∀ θ u, load θ u / (w θ * m₁ θ + (1 - w θ) * m₂ θ) ≤ J θ u) ∧
    Envelope T J (ratio * bound.2))

private structure Score (S : Set (HyperCoord H R)) (X : HyperSpace H R → ℝ) (k v : ℝ)
    : Prop extends Reads S X where
  positive : 0 < k
  moment : ∀ a, ∫⁻ θ, ENNReal.ofReal (Real.exp (a * X θ)) ∂hyperMeasure ≤
    ENNReal.ofReal (k * Real.exp (a^2 * v / 2))

private structure Mark (S : Set (HyperCoord H R)) (X : HyperSpace H R → ℝ)
    : Prop extends Reads S X where
  law : HasLaw X (gaussianReal 0 1) hyperMeasure

variable {S T U V A B D : Set (HyperCoord H R)}
  {X Z Z₁ Z₂ Y : HyperSpace H R → ℝ} {c k v : ℝ}

omit p in
private theorem Mark.score (hx : Mark S X) : Score S X 1 1 :=
  ⟨hx.toReads, zero_lt_one, fun a => by
    rw [lintegral_exp_of_hasLaw_gaussian hx.law, mul_one, one_mul]⟩

theorem networkVariance_real : (networkVariance : ℝ) = scoreVariance := by
  unfold scoreVariance
  simp only [sq]
  rfl

private theorem net_score (h : H) :
    Score {.xiGlobalNet, .xiHostNet h} (fun θ : HyperSpace H R => PathSample.xiNet (extractHyper θ) h)
      1 networkVariance where
  meas := by unfold PathSample.xiNet extractHyper extractHyperCoord; dsimp only; fun_prop
  agree θ θ' eq := by
    unfold PathSample.xiNet extractHyper extractHyperCoord
    dsimp only
    rw [eq .xiGlobalNet (by simp), eq (.xiHostNet h) (by simp)]
  positive := zero_lt_one
  moment a := by rw [lintegral_exp_network, networkVariance_real, one_mul]

private theorem pair_score (i j : H) :
    Score {.xiGlobalNet, .xiHostNet i, .xiHostNet j}
      (fun θ : HyperSpace H R => PathSample.xiPairNet (extractHyper θ) i j) 2 networkVariance where
  meas := (net_score i).meas.max (net_score j).meas
  agree θ θ' eq := by
    unfold PathSample.xiPairNet PathSample.xiNet extractHyper extractHyperCoord
    dsimp only
    rw [eq .xiGlobalNet (by simp), eq (.xiHostNet i) (by simp), eq (.xiHostNet j) (by simp)]
  positive := by norm_num
  moment a := by rw [networkVariance_real]; exact lintegral_exp_network_max_le i j a

private def peakWork (c : ℝ) (l : Logit ℝ) (x z : ℝ) : ℝ :=
  c * Real.exp (l.intercept + 1 + l.slope * x + l.sd * z)

private def duration (d : Durations ℝ) (a x z : ℝ) : ℝ :=
  PathSample.logNorm (Real.log a + d.slope * x) d.logSd z

omit p in
private theorem work_mean (l : Logit ℝ) (d : Durations ℝ) (hc : 0 ≤ c)
    (hx : Score S X k v) (hz : Mark U Z) (h : Disjoint S U) :
    ∫⁻ θ, ENNReal.ofReal (peakWork c l (X θ) (Z θ)) ∂hyperMeasure ≤
      ENNReal.ofReal (queueMoments c k v l d).1 := by
  rw [queueMoments_real]
  refine (fp_lintegral_const_exp_add hx.meas hz.meas (hx.indep hz.toReads h) hz.law
    (μ := l.intercept + 1) (b := l.sd) hc (mul_pos hx.positive (Real.exp_pos _)).le
    (hx.moment l.slope)).trans_eq ?_
  simp only [mul_assoc, ← Real.exp_add]
  congr 3
  ring_nf

omit p in
private theorem rate_term (l : Logit ℝ) (d : Durations ℝ) (hc : 0 ≤ c)
    (hx : Score S X k v) (hz : Mark U Z) (hy : Mark A Y)
    (hi : Disjoint S U) (hj : Disjoint (S ∪ U) A) {a : ℝ} (ha : 0 < a) :
    ∫⁻ θ, ENNReal.ofReal (peakWork c l (X θ) (Z θ) * (duration d a (X θ) (Y θ))⁻¹)
      ∂hyperMeasure ≤ ENNReal.ofReal (c * k * (1/a) * Real.exp (l.intercept + 1 +
        ((l.slope - d.slope)^2 * v + l.sd^2 + d.logSd^2) / 2)) := by
  unfold peakWork duration
  simp_rw [fp_exp_mul_logNorm_inv ha]
  refine (fp_lintegral_const_exp_add2 hx.meas hz.meas hy.meas (hx.indep hz.toReads hi)
    ((hx.pair hz.toReads).indep hy.toReads hj) hz.law hy.law (μ := l.intercept + 1)
    (b₁ := l.sd) (b₂ := -d.logSd) (mul_nonneg hc (inv_nonneg.mpr ha.le))
    (mul_pos hx.positive (Real.exp_pos _)).le (hx.moment (l.slope - d.slope))).trans_eq ?_
  rw [mul_assoc (c * a⁻¹), mul_assoc k, ← Real.exp_add, one_div]
  congr 1
  rw [show (l.slope - d.slope)^2 * v / 2 + (l.intercept + 1 + l.sd^2/2 + (-d.logSd)^2/2)
    = l.intercept + 1 + ((l.slope - d.slope)^2 * v + l.sd^2 + d.logSd^2) / 2 by ring]
  ring_nf

omit p in
private theorem rate_mean (l : Logit ℝ) (d : Durations ℝ) (hc : 0 ≤ c)
    (hd₁ : 0 < d.first) (hd₂ : 0 < d.second)
    (hx : Score S X k v) (hz : Mark U Z) (h₁ : Mark A Z₁) (h₂ : Mark B Z₂)
    (hi : Disjoint S U) (hj : Disjoint (S ∪ U) (A ∪ B)) :
    ∫⁻ θ, ENNReal.ofReal (peakWork c l (X θ) (Z θ) *
      ((duration d d.first (X θ) (Z₁ θ))⁻¹ + (duration d d.second (X θ) (Z₂ θ))⁻¹))
      ∂hyperMeasure ≤ ENNReal.ofReal (queueMoments c k v l d).2 := by
  have nn (x z a y) : 0 ≤ peakWork c l x z * (duration d a x y)⁻¹ :=
    mul_nonneg (mul_nonneg hc (Real.exp_pos _).le) (inv_nonneg.mpr (PathSample.logNorm_pos _ _ _).le)
  have hm : Measurable fun θ => peakWork c l (X θ) (Z θ) *
      (duration d d.first (X θ) (Z₁ θ))⁻¹ := by
    have := hx.meas
    have := hz.meas
    have := h₁.meas
    unfold peakWork duration PathSample.logNorm
    fun_prop
  rw [Set.disjoint_union_right] at hj
  simp_rw [mul_add (peakWork _ _ _ _), ENNReal.ofReal_add (nn _ _ _ _) (nn _ _ _ _)]
  rw [lintegral_add_left hm.ennreal_ofReal]
  refine (add_le_add (rate_term l d hc hx hz h₁ hi hj.1 hd₁)
    (rate_term l d hc hx hz h₂ hi hj.2 hd₂)).trans_eq ?_
  have hk := hx.positive
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), queueMoments_real]
  simp only [mul_add (c * k), add_mul (c * k * _)]

/-- The mixture weight can depend on the network score. The sum of
inverse durations dominates the reciprocal mixture mean pointwise. -/
private theorem covers_queue (l : Logit ℝ) (d : Durations ℝ) (hc : 0 ≤ c)
    (hd₁ : 0 < d.first) (hd₂ : 0 < d.second)
    (hx : Score S X k v) (hz : Mark U Z) (h₁ : Mark A Z₁) (h₂ : Mark B Z₂)
    (hy : Mark V Y) {G : HyperSpace H R → Time → ℝ} (hg : Driver D G)
    (hi : Disjoint S U) (hj : Disjoint (S ∪ U) (A ∪ B))
    (ha : Disjoint V D) (hb : Disjoint (V ∪ D) ((S ∪ U) ∪ (A ∪ B)))
    (ht : Disjoint ((V ∪ D) ∪ ((S ∪ U) ∪ (A ∪ B))) T)
    {w : HyperSpace H R → ℝ} (hw : ∀ θ, w θ ∈ Set.Ioo (0 : ℝ) 1)
    {load : HyperSpace H R → Time → ℝ}
    (hld : ∀ θ u, load θ u ≤ c * Real.exp ((l.intercept + l.slope * X θ + l.sd * Z θ)
      + sigmoid (p.loadModulationWidth * Y θ) * Real.tanh (G θ u))) :
    Covers T load (fun θ => duration d d.first (X θ) (Z₁ θ))
      (fun θ => duration d d.second (X θ) (Z₂ θ)) w (queueMoments c k v l d) := by
  let L θ := peakWork c l (X θ) (Z θ)
  let J θ := (duration d d.first (X θ) (Z₁ θ))⁻¹ + (duration d d.second (X θ) (Z₂ θ))⁻¹
  have hL : Reads (S ∪ U) L :=
    (hx.pair hz.toReads).comp (v := fun q => peakWork c l q.1 q.2)
      (by unfold peakWork; fun_prop)
  have hJ : Reads ((S ∪ U) ∪ (A ∪ B)) (fun θ => L θ * J θ) :=
    ((hx.pair hz.toReads).pair (h₁.pair h₂.toReads)).comp
      (v := fun q => peakWork c l q.1.1 q.1.2 * ((duration d d.first q.1.1 q.2.1)⁻¹ +
        (duration d d.second q.1.1 q.2.2)⁻¹)) (by unfold peakWork duration PathSample.logNorm; fun_prop)
  let C θ u := factor (Y θ) (G θ u) * L θ
  have cap (θ) (u) : load θ u ≤ C θ u := by
    unfold C
    refine (hld θ u).trans_eq ?_
    dsimp only [factor, factorAt, L, peakWork]
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  refine ⟨⟨C, cap, ?_⟩, ⟨fun θ u => C θ u * J θ, ?_, ?_⟩⟩
  · exact modulated hy.toReads hy.law hg hL ha (Set.disjoint_union_right.mp hb).1
      (ht.mono_left (Set.union_subset_union_right _ Set.subset_union_left))
      (work_mean l d hc hx hz hi)
  · exact fun θ u => separate_intensity (hw θ) (PathSample.logNorm_pos _ _ _)
      (PathSample.logNorm_pos _ _ _) (cap θ u)
      (mul_nonneg (QueueModulation.factor_pos _ _).le (mul_nonneg hc (Real.exp_pos _).le))
  · change Envelope T (fun θ u => factor (Y θ) (G θ u) * L θ * J θ) _
    simp_rw [mul_assoc]
    exact modulated hy.toReads hy.law hg hJ ha hb ht
      (rate_mean l d hc hd₁ hd₂ hx hz h₁ h₂ hi hj)

/-- Restrict the two intensities to the same static event before
averaging. On the event the switched processes agree at every time,
including switches inside the observation window. -/
private theorem fp_twoPhase_inc_and_jump_le
    (A : Set (HyperSpace H R)) (hA : MeasurableSet A)
    {Ssw : Set (HyperCoord H R)}
    {sw : HyperSpace H R → Time → ℝ} {lamSw : HyperSpace H R → ℝ}
    {sw' : ((k : Ssw) → k.1.Val) → Time → ℝ} {lamSw' : ((k : Ssw) → k.1.Val) → ℝ}
    (hsw_eq : ∀ θ, sw θ = sw' fun k => θ k.1) (hlam_eq : ∀ θ, lamSw θ = lamSw' fun k => θ k.1)
    (hsw_0 : ∀ θ, sw θ 0 = 0) (hsw_m : ∀ u, Measurable fun v => sw' v u)
    (hsw_rc : ∀ v u, ContinuousWithinAt (sw' v) (Set.Ici u) u) (hsw_mono : ∀ θ, Monotone (sw θ))
    (hlam_m : Measurable lamSw') (hlam_nn : ∀ θ, 0 ≤ lamSw θ)
    {load : HyperSpace H R → ℤ → Time → ℝ} {w mean₁ mean₂ : HyperSpace H R → ℤ → ℝ}
    (hld_cont : ∀ θ m, Continuous (load θ m))
    (hld_m : ∀ m, Measurable fun p : HyperSpace H R × Time => load p.1 m p.2)
    (hld_nn : ∀ θ m u, 0 ≤ load θ m u) (hld_le1 : ∀ θ m u, load θ m u ≤ 1)
    (hw_m : ∀ m, Measurable fun θ => w θ m)
    (hw_0 : ∀ θ m, 0 < w θ m) (hw_1 : ∀ θ m, w θ m < 1)
    (hm₁_m : ∀ m, Measurable fun θ => mean₁ θ m) (hm₂_m : ∀ m, Measurable fun θ => mean₂ θ m)
    (hm₁_pos : ∀ θ m, 0 < mean₁ θ m) (hm₂_pos : ∀ θ m, 0 < mean₂ θ m)
    {cell₁ cell₂ : DynSpace H R → ℤ → Cells}
    (hcell₁_m : ∀ m, Measurable fun ω => cell₁ ω m) (hcell₂_m : ∀ m, Measurable fun ω => cell₂ ω m)
    (hlaw₁ : ∀ m, HasLaw (fun ω => cell₁ ω m) (cellsLaw 1 unitExp) dynMeasure)
    (hlaw₂ : ∀ m, HasLaw (fun ω => cell₂ ω m) (cellsLaw 1 unitExp) dynMeasure)
    {E_load E_rate : ℝ} (hEl : 0 ≤ E_load) (hEr : 0 ≤ E_rate)
    (caps : ∀ m, Covers Ssw (fun θ u => A.indicator (fun v => load v m u) θ)
      (fun θ => mean₁ θ m)
      (fun θ => mean₂ θ m) (fun θ => w θ m) (E_load, E_rate))
    {s t : Time} (hst : s ≤ t) :
    let r₁ : HyperSpace H R → ℤ → Time → ℝ := fun θ m u =>
      let μ := w θ m * mean₁ θ m + (1 - w θ m) * mean₂ θ m
      w θ m * load θ m u / μ
    let r₂ : HyperSpace H R → ℤ → Time → ℝ := fun θ m u =>
      let μ := w θ m * mean₁ θ m + (1 - w θ m) * mean₂ θ m
      (1 - w θ m) * load θ m u / μ
    let X : UnifiedSpace H R → Time → ℝ := fun p =>
      switchedCox (sw p.1) (lamSw p.1) (r₁ p.1) (r₂ p.1) (mean₁ p.1) (mean₂ p.1)
        (fun m => pausedPath (cell₁ p.2 m)) (fun m => pausedPath (cell₂ p.2 m))
    (∫⁻ p : UnifiedSpace H R, (Prod.fst ⁻¹' A).indicator
        (fun q => ENNReal.ofReal (X q t - X q s)) p ∂unifiedMeasure
        ≤ ENNReal.ofReal (ratio * E_load * (t - s)))
      ∧ (unifiedMeasure {p : UnifiedSpace H R | p.1 ∈ A ∧ X p s < X p t}
          ≤ ENNReal.ofReal (ratio * E_rate * (t - s))) := by
  intro r₁ r₂ X
  let selected (θ : HyperSpace H R) m u := A.indicator (fun v => load v m u) θ
  have cont (θ m) : Continuous (selected θ m) := by
    by_cases h : θ ∈ A
    · simp only [selected,Set.indicator_of_mem h]
      exact hld_cont θ m
    simp only [selected,Set.indicator_of_notMem h]
    exact continuous_const
  have meas (m) : Measurable fun v : HyperSpace H R × Time => selected v.1 m v.2 :=
    (hld_m m).indicator (measurable_fst hA)
  have nn (θ m u) : 0 ≤ selected θ m u :=
    Set.indicator_nonneg (fun v _ => hld_nn v m u) _
  have le (θ m u) : selected θ m u ≤ 1 :=
    (Set.indicator_le_self' (fun v _ => hld_nn v m u) θ).trans (hld_le1 θ m u)
  let rate₁ (θ : HyperSpace H R) m u :=
    w θ m * selected θ m u / (w θ m * mean₁ θ m + (1 - w θ m) * mean₂ θ m)
  let rate₂ (θ : HyperSpace H R) m u :=
    (1 - w θ m) * selected θ m u / (w θ m * mean₁ θ m + (1 - w θ m) * mean₂ θ m)
  choose C hc hw using fun m => (caps m).1
  choose J hj hr using fun m => (caps m).2
  have hμ_pos : ∀ θ m, 0 < w θ m * mean₁ θ m + (1 - w θ m) * mean₂ θ m := fun θ m =>
    add_pos (mul_pos (hw_0 θ m) (hm₁_pos θ m)) (mul_pos (sub_pos.mpr (hw_1 θ m)) (hm₂_pos θ m))
  have h := switchedCox_unified_inc_and_jump_le hsw_eq hlam_eq hsw_0 hsw_m hsw_rc hsw_mono hlam_m
    hlam_nn (rate₁ := rate₁) (rate₂ := rate₂) (mean₁ := mean₁) (mean₂ := mean₂)
    (M₁ := fun θ m => w θ m / (w θ m * mean₁ θ m + (1 - w θ m) * mean₂ θ m))
    (M₂ := fun θ m => (1 - w θ m) / (w θ m * mean₁ θ m + (1 - w θ m) * mean₂ θ m))
    (fun θ m => (continuous_const.mul (cont θ m)).div_const _)
    (fun θ m => (continuous_const.mul (cont θ m)).div_const _)
    (fun θ m u => div_nonneg (mul_nonneg (hw_0 θ m).le (nn θ m u)) (hμ_pos θ m).le)
    (fun θ m u => div_nonneg (mul_nonneg (sub_nonneg.mpr (hw_1 θ m).le) (nn θ m u))
      (hμ_pos θ m).le)
    (fun θ m u => div_le_div_of_nonneg_right
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (le θ m u) (hw_0 θ m).le)
      (hμ_pos θ m).le)
    (fun θ m u => div_le_div_of_nonneg_right
      (by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (le θ m u) (sub_nonneg.mpr (hw_1 θ m).le))
      (hμ_pos θ m).le)
    (fun θ m => (hm₁_pos θ m).le) (fun θ m => (hm₂_pos θ m).le)
    (fun m => (((hw_m m).comp measurable_fst).mul (meas m)).div
      ((((hw_m m).comp measurable_fst).mul ((hm₁_m m).comp measurable_fst)).add
        ((measurable_const.sub ((hw_m m).comp measurable_fst)).mul
          ((hm₂_m m).comp measurable_fst))))
    (fun m => ((measurable_const.sub ((hw_m m).comp measurable_fst)).mul (meas m)).div
      ((((hw_m m).comp measurable_fst).mul ((hm₁_m m).comp measurable_fst)).add
        ((measurable_const.sub ((hw_m m).comp measurable_fst)).mul
          ((hm₂_m m).comp measurable_fst))))
    hm₁_m hm₂_m hcell₁_m hcell₂_m hlaw₁ hlaw₂
    (L_cap := fun θ m u => C m θ u)
    (R_cap := fun θ m u => J m θ u)
    (mul_nonneg ratio_mem.1.le hEl) (mul_nonneg ratio_mem.1.le hEr)
    (fun θ m u => by
      dsimp only [rate₁, rate₂]
      rw [twoPhase_load_identity (hw_0 θ m) (hw_1 θ m) (hm₁_pos θ m) (hm₂_pos θ m)]
      exact hc m θ u)
    (fun θ m u => by
      dsimp only [rate₁, rate₂]
      rw [← add_div,← add_mul,add_sub_cancel,one_mul]
      exact hj m θ u)
    (fun m => (hw m).joint) (fun m => (hr m).joint)
    (fun m => (hw m).switches) (fun m => (hr m).switches)
    (fun m => (hw m).mean) (fun m => (hr m).mean) hst
  constructor
  · refine (lintegral_mono fun v => ?_).trans h.1
    by_cases hv : v.1 ∈ A
    · rw [Set.indicator_of_mem (show v ∈ Prod.fst ⁻¹' A from hv)]
      simp only [rate₁,rate₂,selected,Set.indicator_of_mem hv]
      exact le_rfl
    rw [Set.indicator_of_notMem (show v ∉ Prod.fst ⁻¹' A from hv)]
    exact zero_le
  refine (measure_mono ?_).trans h.2
  rintro v ⟨hv,hv'⟩
  simp only [Set.mem_ofPred_eq,rate₁,rate₂,selected,Set.indicator_of_mem hv]
  exact hv'

private theorem host_driver (h : H) (i : HostGP) :
    Driver ({.hostModGP h i} ∪ {.hostModTimeG h i})
      (fun θ : HyperSpace H R => PathSample.hostGP (extractHyper θ) h i) :=
  QueueModulation.driver p.hostModulationTime (Reads.coord (.hostModGP h i))
    (Reads.coord (.hostModTimeG h i)) (by simp) (hasLaw_hyperCoord_fp _)

private theorem link_driver (i j : H) (k : LinkGP) :
    Driver ({.linkModGP i j k} ∪ {.linkModTimeG i j k})
      (fun θ : HyperSpace H R => PathSample.linkGP (extractHyper θ) i j k) :=
  QueueModulation.driver p.linkModulationTime (Reads.coord (.linkModGP i j k))
    (Reads.coord (.linkModTimeG i j k)) (by simp) (hasLaw_hyperCoord_fp _)

private theorem channel_driver :
    Driver ({.chModGP} ∪ {.chModTimeG})
      (fun θ : HyperSpace H R => PathSample.chGP (extractHyper θ)) :=
  QueueModulation.driver p.channelModulationTime (Reads.coord .chModGP)
    (Reads.coord .chModTimeG) (by simp) (hasLaw_hyperCoord_fp _)

omit p in
private theorem host_mark (h : H) (m : ℤ) (i : HostDraw) :
    Mark {.hostRegimeParam h i m} (fun θ : HyperSpace H R => θ (.hostRegimeParam h i m)) :=
  ⟨Reads.coord _, hasLaw_hyperCoord_fp _⟩

omit p in
private theorem link_mark (i j : H) (m : ℤ) (d : LinkDraw) :
    Mark {.linkRegimeParam i j d m} (fun θ : HyperSpace H R => θ (.linkRegimeParam i j d m)) :=
  ⟨Reads.coord _, hasLaw_hyperCoord_fp _⟩

omit p in
private theorem channel_mark (m : ℤ) (i : ChannelDraw) :
    Mark {.chRegimeParam i m} (fun θ : HyperSpace H R => θ (.chRegimeParam i m)) :=
  ⟨Reads.coord _, hasLaw_hyperCoord_fp _⟩

variable [hs : TimingSupport p]

omit p in
private theorem os_score (h : H) :
    Score {.xiHostOs h} (fun θ : HyperSpace H R => θ (.xiHostOs h)) 1 1 :=
  (Mark.mk (Reads.coord _) (hasLaw_hyperCoord_fp _)).score

omit p in
private theorem channel_score :
    Score {.xiChannel} (fun θ : HyperSpace H R => θ .xiChannel) 1 1 :=
  (Mark.mk (Reads.coord _) (hasLaw_hyperCoord_fp _)).score

private theorem medium_on (h : H) (A : Set (HyperSpace H R)) (hA : MeasurableSet A)
    {b r : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hcaps : ∀ m, Covers {.swHostCells h, .swHostRateG h}
      (fun θ u => A.indicator (fun v => PathSample.hostBlockLoad (extractHyper v) h m u 1) θ)
      (fun θ => PathSample.hostStormMean₁ (extractHyper θ) h m)
      (fun θ => PathSample.hostStormMean₂ (extractHyper θ) h m)
      (fun θ => PathSample.hostStormWeight (extractHyper θ) h m) (b,r))
    {s t : Time} (hst : s ≤ t) :
    let work (w : UnifiedSpace H R) := PathSample.mediumStorm (extractHyper w.1) (extractDyn w.2) h
    (∫⁻ w, (Prod.fst ⁻¹' A).indicator (fun q => ENNReal.ofReal (work q t - work q s)) w
      ∂unifiedMeasure ≤ ENNReal.ofReal (ratio * b * (t-s))) ∧
    unifiedMeasure {w | w.1 ∈ A ∧ work w s < work w t} ≤
      ENNReal.ofReal (ratio * r * (t-s)) := by
  intro work
  let Ssw : Set (HyperCoord H R) := {.swHostCells h, .swHostRateG h}
  have hc := hs.fractions p.hostLoadCap (by simp [WorldPrior.fractions])
  refine fp_twoPhase_inc_and_jump_le A hA (Ssw := Ssw)
    (sw := fun θ => (extractHyper θ) (.swHostCells h))
    (lamSw := fun θ => PathSample.hostSwRate (extractHyper θ) h)
    (sw' := fun v => pausedPath (v ⟨.swHostCells h, Or.inl rfl⟩))
    (lamSw' := fun v => PathSample.logNorm (Real.log p.hostSwitchRate.median) p.hostSwitchRate.logSd
      (v ⟨.swHostRateG h, Or.inr rfl⟩))
    (fun _ => rfl) (fun _ => rfl) (fun _ => pausedPath_zero _)
    (fun u => (measurable_pausedPath u).comp (measurable_pi_apply _))
    (fun _ _ => pausedPath_rightContinuous _ _) (fun _ => pausedPath_monotone _)
    (by unfold PathSample.logNorm; fun_prop) (fun _ => (PathSample.logNorm_pos _ _ _).le)
    (load := fun θ m u => PathSample.hostBlockLoad (extractHyper θ) h m u 1)
    (w := fun θ m => PathSample.hostStormWeight (extractHyper θ) h m)
    (mean₁ := fun θ m => PathSample.hostStormMean₁ (extractHyper θ) h m)
    (mean₂ := fun θ m => PathSample.hostStormMean₂ (extractHyper θ) h m)
    (fun θ m => UnifiedWorld.continuous_hostBlockLoad h θ m 1)
    (fun m => UnifiedWorld.measurable_hostBlockLoad h m 1)
    (fun _ _ _ => mul_nonneg hc.1.le (softmaxLoad_pos _ 1).le)
    (fun _ _ _ => (mul_le_of_le_one_left (softmaxLoad_pos _ 1).le hc.2.le).trans
      (softmaxLoad_lt_one _ 1).le)
    (fun m => by
      unfold PathSample.hostStormWeight extractHyper extractHyperCoord; dsimp only
      exact measurable_sigmoid.comp ((measurable_const.sub (measurable_const.mul
        (net_score h |>.meas))).add (measurable_const.mul
        (measurable_pi_apply (HyperCoord.hostRegimeParam h HostDraw.stormMix m : HyperCoord H R)))))
    (fun _ _ => sigmoid_pos _) (fun _ _ => sigmoid_lt_one _)
    (fun m => by
      unfold PathSample.hostStormMean₁ PathSample.logNorm extractHyper extractHyperCoord
      have := (net_score (R := R) h).meas; dsimp only; fun_prop)
    (fun m => by
      unfold PathSample.hostStormMean₂ PathSample.logNorm extractHyper extractHyperCoord
      have := (net_score (R := R) h).meas; dsimp only; fun_prop)
    (fun _ _ => PathSample.logNorm_pos _ _ _) (fun _ _ => PathSample.logNorm_pos _ _ _)
    (cell₁ := fun ω m => ω (.hostStormCells h 0 m))
    (cell₂ := fun ω m => ω (.hostStormCells h 1 m))
    (fun m => measurable_pi_apply (DynCoord.hostStormCells h 0 m : DynCoord H R))
    (fun m => measurable_pi_apply (DynCoord.hostStormCells h 1 m : DynCoord H R))
    (fun m => hasLaw_dynCoord_fp (.hostStormCells h 0 m))
    (fun m => hasLaw_dynCoord_fp (.hostStormCells h 1 m))
    hb hr hcaps hst

theorem unified_mediumStorm_inc_and_jump_le_modulated (h : H) {s t : Time} (hst : s ≤ t) :
    (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal
        (PathSample.mediumStorm (extractHyper p.1) (extractDyn p.2) h t
          - PathSample.mediumStorm (extractHyper p.1) (extractDyn p.2) h s) ∂unifiedMeasure
      ≤ ENNReal.ofReal (ratio * fpMediumStormLoad * (t - s)))
    ∧ (unifiedMeasure {p : UnifiedSpace H R |
        PathSample.mediumStorm (extractHyper p.1) (extractDyn p.2) h s
          < PathSample.mediumStorm (extractHyper p.1) (extractDyn p.2) h t}
      ≤ ENNReal.ofReal (ratio * fpMediumStormRate * (t - s))) := by
  have hc := hs.fractions p.hostLoadCap (by simp [WorldPrior.fractions])
  suffices hcaps : ∀ m, Covers {.swHostCells h, .swHostRateG h}
      (fun θ : HyperSpace H R => fun u => PathSample.hostBlockLoad (extractHyper θ) h m u 1)
      (fun θ => PathSample.hostStormMean₁ (extractHyper θ) h m)
      (fun θ => PathSample.hostStormMean₂ (extractHyper θ) h m)
      (fun θ => PathSample.hostStormWeight (extractHyper θ) h m)
      (fpMediumStormLoad,fpMediumStormRate) by
    have h := medium_on h Set.univ MeasurableSet.univ fpMediumStormLoad_nonneg
      fpMediumStormRate_nonneg (fun m => by simpa only [Set.indicator_univ] using! hcaps m) hst
    simpa only [Set.preimage_univ,Set.indicator_univ,Set.mem_univ,true_and] using! h
  intro m
  refine covers_queue p.mediumLoad p.mediumStorm hc.1.le
    (hs.positive _ (by simp [WorldPrior.positiveInputs]))
    (hs.positive _ (by simp [WorldPrior.positiveInputs]))
    (net_score h) (host_mark h m .stormLoad)
    (host_mark h m .stormFirst) (host_mark h m .stormSecond)
    (host_mark h m .stormModulation) (host_driver h .storm)
    (by simp) (by simp; decide)
    (by simp) (by simp; decide)
    (by simp)
    (fun _ => ⟨sigmoid_pos _,sigmoid_lt_one _⟩) ?_
  intro θ u
  exact mul_le_mul_of_nonneg_left (softmaxLoad_le_exp _ 1) hc.1.le

/-- The directed link has two processes driven by the same route and
regime switches. The duration mixture of a FIFO pause depends only
on its regime innovation. The outage mixture also uses the route. -/
inductive LinkQueue where
  | outage
  | fifo

namespace LinkQueue

def load : LinkQueue → Logit ℝ
  | .outage => p.outageLoad
  | .fifo => p.linkLoad

def duration : LinkQueue → Durations ℝ
  | .outage => p.outage
  | .fifo => p.linkPause

def sensitivity : LinkQueue → ℝ
  | .outage => p.stormMixSensitivity
  | .fifo => 0

def work (q : LinkQueue) (i j : H) (w : UnifiedSpace H R) : Time → ℝ :=
  match q with
  | .outage => PathSample.outage (extractHyper w.1) (extractDyn w.2) i j
  | .fifo => PathSample.linkPaused (extractHyper w.1) (extractDyn w.2) i j

private def channel : LinkQueue → Fin 2
  | .outage => 1
  | .fifo => 0

private def driver : LinkQueue → LinkGP
  | .outage => .outage
  | .fifo => .pause

private def loadMark : LinkQueue → LinkDraw
  | .outage => .outageLoad
  | .fifo => .pauseLoad

private def firstMark : LinkQueue → LinkDraw
  | .outage => .outageFirst
  | .fifo => .pauseFirst

private def secondMark : LinkQueue → LinkDraw
  | .outage => .outageSecond
  | .fifo => .pauseSecond

private def mixMark : LinkQueue → LinkDraw
  | .outage => .outageMix
  | .fifo => .pauseMix

private def modMark : LinkQueue → LinkDraw
  | .outage => .outageModulation
  | .fifo => .pauseModulation

private def cells (q : LinkQueue) (i j : H) (k : Fin 2) (m : ℤ) (ω : DynSpace H R) : Cells :=
  match q with
  | .outage => ω (.outageCells i j k m)
  | .fifo => ω (.linkPauseCells i j k m)

private def weight (q : LinkQueue) (i j : H) (θ : HyperSpace H R) (m : ℤ) :=
  match q with
  | .outage => PathSample.outageWeight (extractHyper θ) i j m
  | .fifo => PathSample.linkPauseWeight (extractHyper θ) i j m

private def first (q : LinkQueue) (i j : H) (θ : HyperSpace H R) (m : ℤ) :=
  PathSample.logNorm (Real.log q.duration.first + q.duration.slope * PathSample.xiPairNet (extractHyper θ) i j)
    q.duration.logSd (θ (.linkRegimeParam i j q.firstMark m))

private def second (q : LinkQueue) (i j : H) (θ : HyperSpace H R) (m : ℤ) :=
  PathSample.logNorm (Real.log q.duration.second + q.duration.slope * PathSample.xiPairNet (extractHyper θ) i j)
    q.duration.logSd (θ (.linkRegimeParam i j q.secondMark m))

private def limits (q : LinkQueue) : ℝ × ℝ :=
  queueMoments p.linkLoadCap 2 networkVariance q.load q.duration

private theorem limits_nonneg (q : LinkQueue) : 0 ≤ q.limits.1 ∧ 0 ≤ q.limits.2 := by
  cases q
  · exact ⟨fpOutageLoad_nonneg,fpOutageRate_nonneg⟩
  exact ⟨fpLinkPausedLoad_nonneg,fpLinkPausedRate_nonneg⟩

omit hs in
private theorem weight_mem (q : LinkQueue) (i j : H) (θ : HyperSpace H R) (m : ℤ) :
    q.weight i j θ m ∈ Set.Ioo (0 : ℝ) 1 := by
  cases q <;> exact ⟨sigmoid_pos _,sigmoid_lt_one _⟩

end LinkQueue

private theorem link_caps (q : LinkQueue) (i j : H) (m : ℤ) :
    Covers (R := R) {.swLinkCells i j, .swLinkRateG i j}
      (fun θ u => PathSample.linkBlockLoad (extractHyper θ) i j m u q.channel)
      (fun θ => q.first i j θ m)
      (fun θ => q.second i j θ m)
      (fun θ => q.weight i j θ m)
      q.limits := by
  have hc := hs.fractions p.linkLoadCap (by simp [WorldPrior.fractions])
  refine covers_queue (T := {.swLinkCells i j, .swLinkRateG i j})
    (load := fun θ u => PathSample.linkBlockLoad (extractHyper θ) i j m u q.channel)
    q.load q.duration hc.1.le
    (hs.positive _ (by cases q <;> simp [WorldPrior.positiveInputs,LinkQueue.duration]))
    (hs.positive _ (by cases q <;> simp [WorldPrior.positiveInputs,LinkQueue.duration]))
    (pair_score i j) (link_mark i j m q.loadMark)
    (link_mark i j m q.firstMark) (link_mark i j m q.secondMark)
    (link_mark i j m q.modMark) (link_driver i j q.driver)
    (by simp) (by cases q <;> simp <;> decide)
    (by simp) (by cases q <;> simp <;> decide) (by simp)
    (fun θ => q.weight_mem i j θ m) ?_
  intro θ u
  cases q
  · exact mul_le_mul_of_nonneg_left (softmaxLoad_le_exp _ 1) hc.1.le
  exact mul_le_mul_of_nonneg_left (softmaxLoad_le_exp _ 0) hc.1.le

/-- Work is needed only on a static event. Restrict the intensity in
the integral estimate. On that event both phases of the process agree
with the original ones at every regime and time. Bound service and
starts on the same event, with separate envelopes for their rates. -/
private theorem link_on (q : LinkQueue) (i j : H) (A : Set (HyperSpace H R)) (hA : MeasurableSet A)
    {b r : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hcaps : ∀ m, Covers {.swLinkCells i j, .swLinkRateG i j}
      (fun θ u => A.indicator (fun v => PathSample.linkBlockLoad (extractHyper v) i j m u q.channel) θ)
      (fun θ => q.first i j θ m)
      (fun θ => q.second i j θ m)
      (fun θ => q.weight i j θ m) (b, r))
    {s t : Time} (hst : s ≤ t) :
    let work (w : UnifiedSpace H R) := q.work i j w
    (∫⁻ w, (Prod.fst ⁻¹' A).indicator (fun q => ENNReal.ofReal (work q t - work q s)) w
      ∂unifiedMeasure ≤ ENNReal.ofReal (ratio * b * (t-s))) ∧
    unifiedMeasure {w | w.1 ∈ A ∧ work w s < work w t} ≤
      ENNReal.ofReal (ratio * r * (t-s)) := by
  intro work
  have hc := hs.fractions p.linkLoadCap (by simp [WorldPrior.fractions])
  let Ssw : Set (HyperCoord H R) := {.swLinkCells i j, .swLinkRateG i j}
  have h := fp_twoPhase_inc_and_jump_le A hA (Ssw := Ssw)
    (sw := fun θ => (extractHyper θ) (.swLinkCells i j))
    (lamSw := fun θ => PathSample.linkSwRate (extractHyper θ) i j)
    (sw' := fun v => pausedPath (v ⟨.swLinkCells i j, Or.inl rfl⟩))
    (lamSw' := fun v => PathSample.logNorm (Real.log p.linkSwitchRate.median) p.linkSwitchRate.logSd
      (v ⟨.swLinkRateG i j, Or.inr rfl⟩))
    (fun _ => rfl) (fun _ => rfl) (fun _ => pausedPath_zero _)
    (fun u => (measurable_pausedPath u).comp (measurable_pi_apply _))
    (fun _ _ => pausedPath_rightContinuous _ _) (fun _ => pausedPath_monotone _)
    (by unfold PathSample.logNorm; fun_prop) (fun _ => (PathSample.logNorm_pos _ _ _).le)
    (load := fun θ m u => PathSample.linkBlockLoad (extractHyper θ) i j m u q.channel)
    (w := fun θ m => q.weight i j θ m)
    (mean₁ := fun θ m => q.first i j θ m)
    (mean₂ := fun θ m => q.second i j θ m)
    (fun θ m => UnifiedWorld.continuous_linkBlockLoad i j θ m q.channel)
    (fun m => UnifiedWorld.measurable_linkBlockLoad i j m q.channel)
    (fun _ _ _ => mul_nonneg hc.1.le (softmaxLoad_pos _ q.channel).le)
    (fun _ _ _ => (mul_le_of_le_one_left (softmaxLoad_pos _ q.channel).le hc.2.le).trans
      (softmaxLoad_lt_one _ q.channel).le)
    (fun m => by
      cases q
      · unfold LinkQueue.weight PathSample.outageWeight extractHyper extractHyperCoord
        dsimp only
        exact measurable_sigmoid.comp ((measurable_const.sub (measurable_const.mul
          (pair_score i j |>.meas))).add (measurable_const.mul
          (measurable_pi_apply (HyperCoord.linkRegimeParam i j LinkDraw.outageMix m : HyperCoord H R))))
      unfold LinkQueue.weight PathSample.linkPauseWeight extractHyper extractHyperCoord
      dsimp only
      exact measurable_sigmoid.comp (measurable_const.add (measurable_const.mul
        (measurable_pi_apply (HyperCoord.linkRegimeParam i j LinkDraw.pauseMix m : HyperCoord H R)))))
    (fun θ m => (q.weight_mem i j θ m).1) (fun θ m => (q.weight_mem i j θ m).2)
    (fun m => by
      unfold LinkQueue.first PathSample.logNorm
      have := (pair_score (R := R) i j).meas; fun_prop)
    (fun m => by
      unfold LinkQueue.second PathSample.logNorm
      have := (pair_score (R := R) i j).meas; fun_prop)
    (fun _ _ => PathSample.logNorm_pos _ _ _) (fun _ _ => PathSample.logNorm_pos _ _ _)
    (cell₁ := fun ω m => q.cells i j 0 m ω)
    (cell₂ := fun ω m => q.cells i j 1 m ω)
    (fun m => by cases q <;> exact measurable_pi_apply _)
    (fun m => by cases q <;> exact measurable_pi_apply _)
    (fun m => by cases q <;> exact hasLaw_dynCoord_fp _)
    (fun m => by cases q <;> exact hasLaw_dynCoord_fp _)
    hb hr hcaps hst
  cases q <;> exact h

theorem unified_linkPaused_inc_and_jump_le_modulated (i j : H) {s t : Time} (hst : s ≤ t) :
    (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal
        (PathSample.linkPaused (extractHyper p.1) (extractDyn p.2) i j t
          - PathSample.linkPaused (extractHyper p.1) (extractDyn p.2) i j s) ∂unifiedMeasure
      ≤ ENNReal.ofReal (ratio * fpLinkPausedLoad * (t - s)))
    ∧ (unifiedMeasure {p : UnifiedSpace H R |
        PathSample.linkPaused (extractHyper p.1) (extractDyn p.2) i j s
          < PathSample.linkPaused (extractHyper p.1) (extractDyn p.2) i j t}
      ≤ ENNReal.ofReal (ratio * fpLinkPausedRate * (t - s))) := by
  have h := link_on .fifo i j Set.univ MeasurableSet.univ fpLinkPausedLoad_nonneg
    fpLinkPausedRate_nonneg (fun m => by
      simpa only [Set.indicator_univ] using! link_caps (R := R) .fifo i j m) hst
  simpa only [Set.preimage_univ,Set.indicator_univ,Set.mem_univ,true_and] using! h

theorem unified_outage_inc_and_jump_le_modulated (i j : H) {s t : Time} (hst : s ≤ t) :
    (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal
        (PathSample.outage (extractHyper p.1) (extractDyn p.2) i j t
          - PathSample.outage (extractHyper p.1) (extractDyn p.2) i j s) ∂unifiedMeasure
      ≤ ENNReal.ofReal (ratio * fpOutageLoad * (t - s)))
    ∧ (unifiedMeasure {p : UnifiedSpace H R |
        PathSample.outage (extractHyper p.1) (extractDyn p.2) i j s
          < PathSample.outage (extractHyper p.1) (extractDyn p.2) i j t}
      ≤ ENNReal.ofReal (ratio * fpOutageRate * (t - s))) := by
  have h := link_on .outage i j Set.univ MeasurableSet.univ fpOutageLoad_nonneg
    fpOutageRate_nonneg (fun m => by
      simpa only [Set.indicator_univ] using! link_caps (R := R) .outage i j m) hst
  simpa only [Set.preimage_univ,Set.indicator_univ,Set.mem_univ,true_and] using! h

section SelectedLinks
variable (queue : LinkQueue)

open Unisono.Spec.Processes (pairOf)

variable {i j : H} (hij : i ≠ j) (event : Set (HyperSpace H R))
local notation "keys" => ({HyperCoord.xiGlobalNet, HyperCoord.xiHostNet i, HyperCoord.xiHostNet j, HyperCoord.xiPairRoute (pairOf i j hij),
  HyperCoord.pairBaseRttG (pairOf i j hij)} : Set (HyperCoord H R))
local notation "score" => Set.indicator event (fun θ =>
  Real.exp (queue.load.slope * PathSample.xiPairNet (extractHyper θ) i j))
local notation "linkCost" l:max b:max =>
  p.linkLoadCap * b * Real.exp (Logit.intercept l + 1 + Logit.sd l ^ 2 / 2)

/-- An unnormalized moment on a static route event. Track coordinates so
the next Gaussian factor can only use a fresh innovation. -/
private structure MomentOn (S : Set (HyperCoord H R)) (f : HyperSpace H R → ℝ) (b : ℝ) :
    Prop extends Reads S f where
  nn : ∀ θ, 0 ≤ f θ
  pos : 0 ≤ b
  avg : ∫⁻ θ, ENNReal.ofReal (f θ) ∂hyperMeasure ≤ ENNReal.ofReal b

omit p hs in
private theorem MomentOn.mulMark {b : ℝ} (h : MomentOn S X b) (hz : Mark U Z)
    (hd : Disjoint S U) (hc : 0 ≤ c) (a : ℝ) :
    MomentOn (S ∪ U) (fun θ => X θ * (c * Real.exp (a * Z θ))) (b * (c * Real.exp (a^2/2))) := by
  refine ⟨(h.pair hz.toReads).comp (v := fun q => q.1 * (c * Real.exp (a * q.2))) (by fun_prop),
    fun θ => mul_nonneg (h.nn θ) (mul_nonneg hc (Real.exp_pos _).le),
    mul_nonneg h.pos (mul_nonneg hc (Real.exp_pos _).le),?_⟩
  let g z := ENNReal.ofReal (c * Real.exp (a * z))
  have hg : Measurable g := by unfold g; fun_prop
  have hi := (h.indep hz.toReads hd).comp ENNReal.measurable_ofReal hg
  simp_rw [ENNReal.ofReal_mul (h.nn _)]
  rw [lintegral_mul_of_indepFun (g := fun θ => g (Z θ))
    h.meas.ennreal_ofReal (hg.comp hz.meas) hi]
  unfold g
  simp_rw [ENNReal.ofReal_mul hc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_exp_of_hasLaw_gaussian hz.law a,ENNReal.ofReal_mul h.pos,ENNReal.ofReal_mul hc]
  exact mul_le_mul_left h.avg _

omit p hs in
private theorem MomentOn.halfSum {b b' : ℝ} (h : MomentOn S X b) (g : MomentOn S Y b') :
    MomentOn S (fun θ => (X θ + Y θ)/2) ((b + b')/2) := by
  have hxy : Reads S (fun θ => (X θ + Y θ)/2) := by
    simpa only [Set.union_self] using
      (h.pair g.toReads).comp (v := fun q => (q.1 + q.2)/2) (by fun_prop)
  refine ⟨hxy, fun θ => div_nonneg (add_nonneg (h.nn θ) (g.nn θ)) (by norm_num),
    div_nonneg (add_nonneg h.pos g.pos) (by norm_num),?_⟩
  simp_rw [div_eq_inv_mul, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹),
    ENNReal.ofReal_add (h.nn _) (g.nn _), ENNReal.ofReal_add h.pos g.pos]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left h.meas.ennreal_ofReal]
  exact mul_le_mul_right (add_le_add h.avg g.avg) _

/-- Average the load innovation without discarding the route event.
The event may use both endpoint scores and both route draws. -/
private theorem link_work_mean (m : ℤ) {Y : HyperSpace H R → ℝ} (hsr : Reads keys Y)
    (hscore : ∀ θ, 0 ≤ Y θ)
    {b : ℝ} (hb : 0 ≤ b)
    (hint : ∫⁻ θ, ENNReal.ofReal (Y θ) ∂hyperMeasure ≤ ENNReal.ofReal b) :
    let L := fun θ : HyperSpace H R => p.linkLoadCap * Y θ *
      Real.exp (queue.load.intercept + 1 + queue.load.sd * θ (.linkRegimeParam i j queue.loadMark m))
    Reads (keys ∪ {.linkRegimeParam i j queue.loadMark m}) L ∧
      (∫⁻ θ, ENNReal.ofReal (L θ) ∂hyperMeasure ≤ ENNReal.ofReal (linkCost queue.load b)) := by
  intro L
  have hc := (hs.fractions p.linkLoadCap (by simp [WorldPrior.fractions])).1.le
  have hz := link_mark (R := R) i j m queue.loadMark
  constructor
  · exact (hsr.pair hz.toReads).comp (v := fun q => p.linkLoadCap * q.1 *
      Real.exp (queue.load.intercept + 1 + queue.load.sd * q.2)) (by fun_prop)
  let f z := ENNReal.ofReal (Real.exp (queue.load.sd * z))
  have hf : Measurable f := by unfold f; fun_prop
  have hi := (hsr.indep hz.toReads (by simp)).comp ENNReal.measurable_ofReal hf
  have he (θ : HyperSpace H R) : ENNReal.ofReal (L θ) =
      ENNReal.ofReal (p.linkLoadCap * Real.exp (queue.load.intercept + 1)) *
        (ENNReal.ofReal (Y θ) * f (θ (.linkRegimeParam i j queue.loadMark m))) := by
    unfold L f
    rw [← ENNReal.ofReal_mul (hscore θ),← ENNReal.ofReal_mul (mul_nonneg hc (Real.exp_pos _).le),
      Real.exp_add, mul_mul_mul_comm]
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_mul_of_indepFun (g := fun θ : HyperSpace H R => f (θ (.linkRegimeParam i j queue.loadMark m)))
      hsr.meas.ennreal_ofReal (hf.comp hz.meas) hi]
  unfold f
  rw [lintegral_exp_of_hasLaw_gaussian hz.law queue.load.sd]
  refine (mul_le_mul_right (mul_le_mul_left hint _) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul hb,← ENNReal.ofReal_mul (mul_nonneg hc (Real.exp_pos _).le),
    Real.exp_add (queue.load.intercept + 1), mul_mul_mul_comm]

/-- Bound the expected incoming work on a route event under the joint
prior. The event and network score stay together when estimating b. -/
theorem unified_link_inc_on_le (he : MeasurableSet event) (hsr : Reads keys (score))
    {b : ℝ} (hb : 0 ≤ b)
    (hint : ∫⁻ θ, ENNReal.ofReal (score θ) ∂hyperMeasure ≤ ENNReal.ofReal b)
    {s t : Time} (hst : s ≤ t) :
    (∫⁻ w : UnifiedSpace H R, (Prod.fst ⁻¹' event).indicator (fun q =>
      ENNReal.ofReal (queue.work i j q t - queue.work i j q s)) w ∂unifiedMeasure) ≤
      ENNReal.ofReal (ratio * (linkCost queue.load b) * (t - s)) := by
  have hc := (hs.fractions p.linkLoadCap (by simp [WorldPrior.fractions])).1.le
  have hnn := mul_nonneg (mul_nonneg hc hb) (Real.exp_pos (queue.load.intercept + 1 + queue.load.sd ^ 2 / 2)).le
  refine (link_on queue i j event he hnn queue.limits_nonneg.2 ?_ hst).1
  intro m
  refine ⟨?_,?_⟩
  case refine_2 =>
    obtain ⟨C,hc',he'⟩ := (link_caps (R := R) queue i j m).2
    refine ⟨C, fun θ u => le_trans (div_le_div_of_nonneg_right
      (Set.indicator_le_self' (fun _ _ => mul_nonneg hc (softmaxLoad_pos _ queue.channel).le) θ) ?_)
      (hc' θ u), he'⟩
    exact add_nonneg (mul_nonneg (queue.weight_mem i j θ m).1.le (PathSample.logNorm_pos _ _ _).le)
      (mul_nonneg (sub_nonneg.mpr (queue.weight_mem i j θ m).2.le) (PathSample.logNorm_pos _ _ _).le)
  obtain ⟨hl,hm⟩ := link_work_mean queue hij m hsr
    (fun θ => Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) θ) hb hint
  have hy := link_mark (R := R) i j m queue.modMark
  refine ⟨_,?_,modulated hy.toReads hy.law (link_driver i j queue.driver) hl
    (by simp) (by cases queue <;> simp <;> decide) (by simp) hm⟩
  intro θ u
  by_cases ha : θ ∈ event
  · simp only [Set.indicator_of_mem ha]
    refine (mul_le_mul_of_nonneg_left (softmaxLoad_le_exp _ queue.channel) hc).trans_eq ?_
    cases queue <;>
      simp only [LinkQueue.channel,LinkQueue.load,LinkQueue.driver,LinkQueue.modMark,LinkQueue.loadMark,
        factor,factorAt,show (1 : Fin 2) ≠ 0 by decide,ite_true,ite_false,extractHyper,
        extractHyperCoord,id_eq] <;>
      rw [mul_assoc p.linkLoadCap,← Real.exp_add,mul_left_comm,← Real.exp_add] <;>
      congr 2 <;> ring
  simp only [Set.indicator_of_notMem ha,mul_zero,zero_mul,le_refl]

local notation "tilt" => (p.outageLoad.slope - p.outage.slope)
local notation "rateScore" => Set.indicator event (fun θ =>
  Real.exp (tilt * PathSample.xiPairNet (extractHyper θ) i j))
local notation "power" => Real.exp (p.outageLoad.intercept + 1 +
  (p.outageLoad.sd ^ 2 + p.outage.logSd ^ 2) / 2)
local notation "freq" => (1 / p.outage.first + 1 / p.outage.second)
local notation "rateCost" b:max => (p.linkLoadCap * b * power * freq)

omit hs in
private theorem outage_duration_cancel {a x z : ℝ} (ha : 0 < a) :
    Real.exp (p.outage.slope * x) *
        (PathSample.logNorm (Real.log a + p.outage.slope * x) p.outage.logSd z)⁻¹ =
      1/a * Real.exp (-p.outage.logSd * z) := by
  unfold PathSample.logNorm
  rw [← Real.exp_neg,← Real.exp_add,show p.outage.slope * x +
    -(Real.log a + p.outage.slope * x + p.outage.logSd * z) =
    -Real.log a + -p.outage.logSd * z by ring,Real.exp_add,Real.exp_neg,Real.exp_log ha,one_div]

/-- The duration innovation is independent of the screened, shifted
load. The network contribution to duration is already in the tilt. -/
private theorem outage_inverse_mean (m : ℤ) (k : LinkDraw) (hk : k ≠ .outageLoad)
    {L : HyperSpace H R → ℝ} (hl : Reads (keys ∪ {.linkRegimeParam i j .outageLoad m}) L)
    (hn : ∀ θ, 0 ≤ L θ) {b : ℝ} (hb : 0 ≤ b)
    (hint : ∫⁻ θ, ENNReal.ofReal (L θ) ∂hyperMeasure ≤ ENNReal.ofReal (linkCost p.outageLoad b))
    {a : ℝ} (ha : 0 < a) :
    ∫⁻ θ, ENNReal.ofReal (L θ * (1/a * Real.exp (-p.outage.logSd *
      θ (.linkRegimeParam i j k m)))) ∂hyperMeasure ≤
        ENNReal.ofReal (p.linkLoadCap * b * power * (1/a)) := by
  have hc := (hs.fractions p.linkLoadCap (by simp [WorldPrior.fractions])).1.le
  have hx : MomentOn (keys ∪ {.linkRegimeParam i j .outageLoad m}) L (linkCost p.outageLoad b) :=
    ⟨hl,hn,by positivity,hint⟩
  refine (hx.mulMark (link_mark i j m k) (by simp [hk]) (one_div_pos.mpr ha).le
    (-p.outage.logSd)).avg.trans_eq ?_
  congr 1
  rw [mul_comm (1 / a),← mul_assoc, mul_assoc (p.linkLoadCap * b),← Real.exp_add]
  ring_nf

private theorem outage_start_mean (m : ℤ) (hsr : Reads keys (rateScore))
    {b : ℝ} (hb : 0 ≤ b)
    (hint : ∫⁻ θ, ENNReal.ofReal (rateScore θ) ∂hyperMeasure ≤ ENNReal.ofReal b) :
    let L := fun θ : HyperSpace H R => p.linkLoadCap * rateScore θ *
      Real.exp (p.outageLoad.intercept + 1 + p.outageLoad.sd * θ (.linkRegimeParam i j .outageLoad m))
    let J := fun θ : HyperSpace H R =>
      1/p.outage.first * Real.exp (-p.outage.logSd * θ (.linkRegimeParam i j .outageFirst m)) +
      1/p.outage.second * Real.exp (-p.outage.logSd * θ (.linkRegimeParam i j .outageSecond m))
    Reads ((keys ∪ {.linkRegimeParam i j .outageLoad m}) ∪
      ({.linkRegimeParam i j .outageFirst m} ∪ {.linkRegimeParam i j .outageSecond m}))
      (fun θ => L θ * J θ) ∧
      (∫⁻ θ, ENNReal.ofReal (L θ * J θ) ∂hyperMeasure ≤ ENNReal.ofReal (rateCost b)) := by
  intro L J
  have h₁ : 0 < p.outage.first := hs.positive _ (by simp [WorldPrior.positiveInputs])
  have h₂ : 0 < p.outage.second := hs.positive _ (by simp [WorldPrior.positiveInputs])
  have hc := (hs.fractions p.linkLoadCap (by simp [WorldPrior.fractions])).1.le
  have hpos (θ) : 0 ≤ rateScore θ := Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) θ
  obtain ⟨hl,hm⟩ := link_work_mean .outage hij m hsr hpos hb hint
  have hn (θ) : 0 ≤ L θ := mul_nonneg (mul_nonneg hc (hpos θ)) (Real.exp_pos _).le
  have hA := link_mark (R := R) i j m .outageFirst
  have hB := link_mark (R := R) i j m .outageSecond
  constructor
  · exact (hl.pair (hA.pair hB.toReads)).comp (v := fun q =>
      q.1 * (1/p.outage.first * Real.exp (-p.outage.logSd * q.2.1) +
        1/p.outage.second * Real.exp (-p.outage.logSd * q.2.2))) (by fun_prop)
  have ha : Measurable fun θ : HyperSpace H R => ENNReal.ofReal (L θ *
      (1/p.outage.first * Real.exp (-p.outage.logSd * θ (.linkRegimeParam i j .outageFirst m)))) :=
    (hl.meas.mul ((measurable_const.mul hA.meas).exp.const_mul _)).ennreal_ofReal
  have nn (a : ℝ) (h : 0 < a) (θ : HyperSpace H R) (z : ℝ) :
      0 ≤ L θ * (1/a * Real.exp (-p.outage.logSd * z)) :=
    mul_nonneg (hn θ) (mul_nonneg (one_div_pos.mpr h).le (Real.exp_pos _).le)
  unfold J
  simp_rw [mul_add (L _), ENNReal.ofReal_add (nn _ h₁ _ _) (nn _ h₂ _ _)]
  rw [lintegral_add_left ha,mul_add (p.linkLoadCap * b * power)]
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add
    (outage_inverse_mean hij m .outageFirst (by decide) hl hn hb hm h₁)
    (outage_inverse_mean hij m .outageSecond (by decide) hl hn hb hm h₂)

/-- Over the full prior, retain the route cutoff when counting a
strict increase of incoming work. The tilt is the difference between
load and duration slopes, even when its sign changes. -/
theorem unified_outage_jump_on_le (he : MeasurableSet event) (hsr : Reads keys (rateScore))
    {b : ℝ} (hb : 0 ≤ b)
    (hint : ∫⁻ θ, ENNReal.ofReal (rateScore θ) ∂hyperMeasure ≤ ENNReal.ofReal b)
    {s t : Time} (hst : s ≤ t) :
    unifiedMeasure {w : UnifiedSpace H R | w.1 ∈ event ∧
      PathSample.outage (extractHyper w.1) (extractDyn w.2) i j s <
        PathSample.outage (extractHyper w.1) (extractDyn w.2) i j t} ≤
      ENNReal.ofReal (ratio * rateCost b * (t-s)) := by
  have hc := (hs.fractions p.linkLoadCap (by simp [WorldPrior.fractions])).1.le
  have h₁ : 0 < p.outage.first := hs.positive _ (by simp [WorldPrior.positiveInputs])
  have h₂ : 0 < p.outage.second := hs.positive _ (by simp [WorldPrior.positiveInputs])
  have hnn : 0 ≤ rateCost b := by positivity
  refine (link_on .outage i j event he fpOutageLoad_nonneg hnn ?_ hst).2
  intro m
  obtain ⟨C,hc',he'⟩ := (link_caps (R := R) .outage i j m).1
  refine ⟨⟨C, fun θ u => (Set.indicator_le_self' (fun _ _ =>
    mul_nonneg hc (softmaxLoad_pos _ 1).le) θ).trans (hc' θ u), he'⟩,?_⟩
  let L (θ : HyperSpace H R) := p.linkLoadCap * rateScore θ *
    Real.exp (p.outageLoad.intercept + 1 + p.outageLoad.sd * θ (.linkRegimeParam i j .outageLoad m))
  let D (θ : HyperSpace H R) := Real.exp (p.outage.slope * PathSample.xiPairNet (extractHyper θ) i j)
  let Y (θ : HyperSpace H R) (u : Time) :=
    factor (θ (.linkRegimeParam i j .outageModulation m)) (PathSample.linkGP (extractHyper θ) i j .outage u)
  let J (θ : HyperSpace H R) := (PathSample.outageMean₁ (extractHyper θ) i j m)⁻¹ +
    (PathSample.outageMean₂ (extractHyper θ) i j m)⁻¹
  refine ⟨fun θ u => Y θ u * L θ * D θ * J θ,?_,?_⟩
  · intro θ u
    refine separate_intensity ⟨sigmoid_pos _,sigmoid_lt_one _⟩ (PathSample.logNorm_pos _ _ _)
      (PathSample.logNorm_pos _ _ _) ?_ ?_
    case refine_2 =>
      have hx : 0 ≤ rateScore θ := Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) θ
      exact mul_nonneg (mul_nonneg (QueueModulation.factor_pos _ _).le
        (mul_nonneg (mul_nonneg hc hx) (Real.exp_pos _).le)) (Real.exp_pos _).le
    by_cases ha : θ ∈ event
    · simp only [Set.indicator_of_mem ha,L,D,Y]
      refine (mul_le_mul_of_nonneg_left (softmaxLoad_le_exp _ 1) hc).trans_eq ?_
      simp only [factor,factorAt,ite_eq_right (by decide : (1 : Fin 2) ≠ 0),extractHyper,
        extractHyperCoord,id_eq]
      rw [mul_left_comm,← mul_assoc]
      simp only [mul_assoc,← Real.exp_add]
      congr 2
      ring
    simp only [L,Set.indicator_of_notMem ha,mul_zero,zero_mul,le_refl]
  have hy := link_mark (R := R) i j m .outageModulation
  obtain ⟨hl,hm⟩ := outage_start_mean hij event m hsr hb hint
  simp only [J,mul_assoc (Y _ _),mul_assoc (L _),mul_add (D _)]
  simp only [PathSample.outageMean₁,PathSample.outageMean₂,D,
    outage_duration_cancel h₁,outage_duration_cancel h₂]
  exact modulated (T := {.swLinkCells i j, .swLinkRateG i j}) hy.toReads hy.law
    (link_driver i j .outage) hl
    (by simp) (by simp; decide) (by simp) hm


local notation "mixSlope" a:max => (queue.load.slope - queue.duration.slope - a * queue.sensitivity)
local notation "mixScore" a:max => Set.indicator event (fun θ =>
  Real.exp (mixSlope a * PathSample.xiPairNet (extractHyper θ) i j))
local notation "mixCost" a:max b:max => (p.linkLoadCap * b *
  Real.exp (queue.load.intercept + 1 + a * p.mixtureCenter -
    (Real.log queue.duration.first + Real.log queue.duration.second)/2 +
    (queue.load.sd^2 + (a * p.mixtureWidth)^2 + queue.duration.logSd^2/2)/2))
/-- One sign of the half-logit in the reciprocal duration bound. The
route score includes the dependence of the logit itself on the path. -/
private def mixedPeak (m : ℤ) (a : ℝ) (θ : HyperSpace H R) : ℝ :=
  let c := a * p.mixtureCenter - (Real.log queue.duration.first + Real.log queue.duration.second)/2
  let z := -queue.duration.logSd/2
  p.linkLoadCap * (mixScore a) θ *
    Real.exp (queue.load.intercept + 1 + queue.load.sd * θ (.linkRegimeParam i j queue.loadMark m)) *
    (Real.exp c * Real.exp (a * p.mixtureWidth * θ (.linkRegimeParam i j queue.mixMark m))) *
    Real.exp (z * θ (.linkRegimeParam i j queue.firstMark m)) *
    Real.exp (z * θ (.linkRegimeParam i j queue.secondMark m))

private theorem mixedPeak_mean (m : ℤ) (a : ℝ) (hr : Reads keys (mixScore a))
    {b : ℝ} (hb : 0 ≤ b)
    (hi : ∫⁻ θ, ENNReal.ofReal ((mixScore a) θ) ∂hyperMeasure ≤ ENNReal.ofReal b) :
    MomentOn ((((keys ∪ {.linkRegimeParam i j queue.loadMark m}) ∪
      {.linkRegimeParam i j queue.mixMark m}) ∪ {.linkRegimeParam i j queue.firstMark m}) ∪
      {.linkRegimeParam i j queue.secondMark m})
      (mixedPeak (i := i) (j := j) queue event m a) (mixCost a b) := by
  have hc := (hs.fractions p.linkLoadCap (by simp [WorldPrior.fractions])).1.le
  have hpos (θ) : 0 ≤ (mixScore a) θ := Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) θ
  let L (θ : HyperSpace H R) := p.linkLoadCap * (mixScore a) θ *
    Real.exp (queue.load.intercept + 1 + queue.load.sd * θ (.linkRegimeParam i j queue.loadMark m))
  obtain ⟨hl,hm⟩ := link_work_mean queue hij m hr hpos hb hi
  have hL : MomentOn (keys ∪ {.linkRegimeParam i j queue.loadMark m}) L (linkCost queue.load b) :=
    ⟨hl,fun θ => mul_nonneg (mul_nonneg hc (hpos θ)) (Real.exp_pos _).le,by positivity,hm⟩
  let c := a * p.mixtureCenter - (Real.log queue.duration.first + Real.log queue.duration.second)/2
  have h₁ := hL.mulMark (link_mark i j m queue.mixMark) (by cases queue <;> simp <;> decide)
    (Real.exp_pos c).le (a * p.mixtureWidth)
  have h₂ := h₁.mulMark (link_mark i j m queue.firstMark) (by cases queue <;> simp <;> decide)
    zero_le_one (-queue.duration.logSd/2)
  have h₃ := h₂.mulMark (link_mark i j m queue.secondMark) (by cases queue <;> simp <;> decide)
    zero_le_one (-queue.duration.logSd/2)
  simp only [one_mul] at h₃
  convert h₃ using 1
  · rfl
  simp only [mul_assoc,← Real.exp_add]
  unfold c
  ring_nf


omit p hs in
private theorem exp_mid_le (x y : ℝ) :
    2 * Real.exp ((x + y)/2) ≤ Real.exp x + Real.exp y := by
  have h := sq_nonneg (Real.exp (x/2) - Real.exp (y/2))
  rw [sub_sq, sq, sq, mul_assoc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
    add_halves,add_halves,← add_div] at h
  linarith only [h]

omit p hs in
/-- Replace the arithmetic mean of the two weighted durations by the
geometric mean. Retaining both signs of the logit makes this symmetric
in the labels of the phases. -/
private theorem mixture_inverse (x y u : ℝ) :
    (sigmoid u * Real.exp x + (1 - sigmoid u) * Real.exp y)⁻¹ ≤
      (Real.exp (1/2 * u - (x+y)/2) + Real.exp (-(1/2) * u - (x+y)/2))/2 := by
  have h : 0 < 1 + Real.exp (-u) := by positivity
  have he : sigmoid u * Real.exp x + (1 - sigmoid u) * Real.exp y =
      (Real.exp x + Real.exp (y + -u))/(1 + Real.exp (-u)) := by
    rw [sigmoid,Real.exp_add]
    field_simp
    ring
  rw [he,inv_div]
  refine (div_le_div_of_nonneg_left h.le (by positivity)
    (exp_mid_le x (y + -u))).trans_eq ?_
  rw [div_eq_iff (by positivity : 2 * Real.exp ((x + (y + -u))/2) ≠ 0)]
  rw [div_mul_eq_mul_div, mul_comm (2 : ℝ), ← mul_assoc, mul_div_cancel_right₀ _ (by norm_num),
    add_mul, ← Real.exp_add, ← Real.exp_add]
  ring_nf
  rw [Real.exp_zero,add_comm]


local notation "peak" m:max a:max => mixedPeak (i := i) (j := j) queue event m a
local notation "modulation" m:max θ:max u:max =>
  factor (θ (HyperCoord.linkRegimeParam i j queue.modMark m))
    (PathSample.linkGP (extractHyper θ) i j queue.driver u)

private theorem mixed_intensity_le (m : ℤ) (θ : HyperSpace H R) (t : ℝ) :
    let w := queue.weight i j θ m
    let μ := w * queue.first i j θ m + (1-w) * queue.second i j θ m
    event.indicator (fun v => PathSample.linkBlockLoad (extractHyper v) i j m t queue.channel) θ / μ ≤
      modulation m θ t * (((peak m (1/2)) θ + (peak m (-(1/2))) θ)/2) := by
  intro w μ
  by_cases ha : θ ∈ event
  · rw [Set.indicator_of_mem ha,div_eq_mul_inv]
    have hc := (hs.fractions p.linkLoadCap (by simp [WorldPrior.fractions])).1.le
    let net := PathSample.xiPairNet (extractHyper θ) i j
    let draw := fun k => θ (.linkRegimeParam i j k m)
    let x := Real.log queue.duration.first + queue.duration.slope * net + queue.duration.logSd * draw queue.firstMark
    let y := Real.log queue.duration.second + queue.duration.slope * net + queue.duration.logSd * draw queue.secondMark
    let u := p.mixtureCenter - queue.sensitivity * net + p.mixtureWidth * draw queue.mixMark
    let l := queue.load.intercept + queue.load.slope * net + queue.load.sd * draw queue.loadMark +
      sigmoid (p.loadModulationWidth * draw queue.modMark) *
        Real.tanh (PathSample.linkGP (extractHyper θ) i j queue.driver t)
    have hc' : PathSample.linkBlockLoad (extractHyper θ) i j m t queue.channel ≤ p.linkLoadCap * Real.exp l :=
      by
        cases queue
        · exact mul_le_mul_of_nonneg_left (softmaxLoad_le_exp _ 1) hc
        exact mul_le_mul_of_nonneg_left (softmaxLoad_le_exp _ 0) hc
    have hinv : μ⁻¹ ≤ (Real.exp (1/2 * u - (x+y)/2) + Real.exp (-(1/2) * u - (x+y)/2))/2 :=
      by
        have hw : w = sigmoid u := by
          unfold w u
          cases queue
          · rfl
          rw [show LinkQueue.fifo.sensitivity = 0 by rfl,zero_mul,sub_zero]
          rfl
        unfold μ
        rw [hw]
        exact mixture_inverse x y u
    have hp : 0 ≤ μ := add_nonneg
      (mul_nonneg (queue.weight_mem i j θ m).1.le (PathSample.logNorm_pos _ _ _).le)
      (mul_nonneg (sub_nonneg.mpr (queue.weight_mem i j θ m).2.le) (PathSample.logNorm_pos _ _ _).le)
    have he (a : ℝ) : modulation m θ t * (peak m a) θ =
        p.linkLoadCap * Real.exp l * Real.exp (a*u - (x+y)/2) := by
      simp only [mixedPeak,Set.indicator_of_mem ha,factor,factorAt,draw,l,u,x,y,net]
      rw [mul_left_comm]
      simp only [mul_assoc,← Real.exp_add]
      ring_nf
    refine (mul_le_mul hc' hinv (inv_nonneg.mpr hp) (mul_nonneg hc (Real.exp_pos _).le)).trans_eq ?_
    rw [← mul_div_assoc,← mul_div_assoc,mul_add (modulation m θ t),he,he,mul_add]
  simp only [Set.indicator_of_notMem ha,mixedPeak,mul_zero,zero_mul,zero_div,add_zero,le_refl]

/-- For each sign, retain the joint moment of the route cutoff and
the shifted network score. The mixture uses the same path, even when
the two tilted probabilities differ. -/
theorem unified_link_jump_mix_on_le (he : MeasurableSet event)
    (hr : ∀ a : ℝ, Reads keys (mixScore a)) {b : ℝ → ℝ} (hb : ∀ a, 0 ≤ b a)
    (hi : ∀ a, ∫⁻ θ, ENNReal.ofReal ((mixScore a) θ) ∂hyperMeasure ≤ ENNReal.ofReal (b a))
    {s t : Time} (hst : s ≤ t) :
    let work (w : UnifiedSpace H R) := queue.work i j w
    unifiedMeasure {w | w.1 ∈ event ∧ work w s < work w t} ≤
      ENNReal.ofReal (ratio *
        ((mixCost (1/2) (b (1/2)) + mixCost (-(1/2)) (b (-(1/2))))/2) * (t-s)) := by
  intro work
  have hc := (hs.fractions p.linkLoadCap (by simp [WorldPrior.fractions])).1.le
  have single (m) (a : ℝ) := mixedPeak_mean queue hij event m a (hr a) (hb a) (hi a)
  have both (m : ℤ) := (single m (1/2)).halfSum (single m (-(1/2)))
  refine (link_on queue i j event he queue.limits_nonneg.1 (both 0).pos ?_ hst).2
  intro m
  obtain ⟨C,hc',he'⟩ := (link_caps (R := R) queue i j m).1
  have hz := link_mark (R := R) i j m queue.modMark
  exact ⟨⟨C,fun θ u => (Set.indicator_le_self' (fun _ _ =>
    mul_nonneg hc (softmaxLoad_pos _ queue.channel).le) θ).trans (hc' θ u),he'⟩,
    _,mixed_intensity_le (i := i) (j := j) queue event m,
      modulated hz.toReads hz.law (link_driver i j queue.driver) (both m).toReads
        (by simp) (by cases queue <;> simp <;> decide) (by simp) (both m).avg⟩

end SelectedLinks

/-- Coordinates of the network and base round trip, disjoint from the
OS marks, channel marks and regime switches. -/
def routeInputs : Set (HyperCoord H R) :=
  {k | match k with
    | .xiGlobalNet | .xiHostNet _ | .xiPairRoute _ | .pairBaseRttG _ => True
    | _ => False}

/-- A measurable route selection with an upper bound on its probability.
All costs on the selected paths are still integrated under the full law. -/
structure RouteMass (A : Set (HyperSpace H R)) (mass : ℝ) : Prop where
  measurable : MeasurableSet A
  reads : Reads routeInputs (A.indicator (fun _ => (1 : ℝ≥0∞)))
  bound : hyperMeasure.real A ≤ mass

omit p hs in
theorem RouteMass.nonneg {A : Set (HyperSpace H R)} {mass : ℝ} (g : RouteMass A mass) :
    0 ≤ mass := measureReal_nonneg.trans g.bound

omit p hs in
private theorem RouteMass.all : RouteMass (Set.univ : Set (HyperSpace H R)) 1 := by
  refine ⟨MeasurableSet.univ,?_,probReal_univ.le⟩
  rw [Set.indicator_univ]
  exact ⟨measurable_const, fun _ _ _ => rfl⟩

omit hs in
private theorem Covers.restrict {load : HyperSpace H R → Time → ℝ}
    {m₁ m₂ w : HyperSpace H R → ℝ} {b r mass : ℝ} {A : Set (HyperSpace H R)}
    (h : Covers (T ∪ routeInputs) load m₁ m₂ w (b,r)) (g : RouteMass A mass)
    (hd : Disjoint (routeInputs : Set (HyperCoord H R)) T) :
    Covers T (fun θ u => A.indicator (fun v => load v u) θ) m₁ m₂ w (mass*b,mass*r) := by
  obtain ⟨⟨C,hc,ec⟩,J,hj,ej⟩ := h
  refine ⟨⟨fun θ u => A.indicator (fun v => C v u) θ,?_,?_⟩,
    fun θ u => A.indicator (fun v => J v u) θ,?_,?_⟩
  · intro θ u
    by_cases ha : θ ∈ A
    · simp only [Set.indicator_of_mem ha]
      exact hc θ u
    simp only [Set.indicator_of_notMem ha,le_refl]
  · change Envelope T _ (ratio * (mass*b))
    rw [mul_left_comm]
    exact ec.restrict g.measurable g.reads hd g.bound
  · intro θ u
    by_cases ha : θ ∈ A
    · simp only [Set.indicator_of_mem ha]
      exact hj θ u
    simp only [Set.indicator_of_notMem ha,zero_div,le_refl]
  · change Envelope T _ (ratio * (mass*r))
    rw [mul_left_comm]
    exact ej.restrict g.measurable g.reads hd g.bound

section HostPauses

/-- Tilting the OS load by the common duration slope cancels the host
score in both phases before averaging the independent regime draws. -/
private def hostPeak (h : H) (m : ℤ) (a : ℝ) (θ : HyperSpace H R) : ℝ :=
  let l := {p.osLoad with slope := p.osLoad.slope - p.osPause.slope}
  let c := a * p.mixtureCenter - (Real.log p.osPause.first + Real.log p.osPause.second)/2
  let z := -p.osPause.logSd/2
  let draw := fun k => θ (.hostRegimeParam h k m)
  peakWork p.hostLoadCap l (θ (.xiHostOs h)) (draw .pauseLoad) *
    (Real.exp c * Real.exp (a * p.mixtureWidth * draw .pauseMix)) *
    Real.exp (z * draw .pauseFirst) * Real.exp (z * draw .pauseSecond)

private theorem hostPeak_mean (h : H) (m : ℤ) (a : ℝ) :
    MomentOn (((({.xiHostOs h} ∪ {.hostRegimeParam h .pauseLoad m}) ∪
      {.hostRegimeParam h .pauseMix m}) ∪ {.hostRegimeParam h .pauseFirst m}) ∪
      {.hostRegimeParam h .pauseSecond m}) (hostPeak (R := R) h m a) (hostMixTerm a) := by
  have hc := (hs.fractions p.hostLoadCap (by simp [WorldPrior.fractions])).1.le
  let l := {p.osLoad with slope := p.osLoad.slope - p.osPause.slope}
  let L (θ : HyperSpace H R) := peakWork p.hostLoadCap l (θ (.xiHostOs h))
    (θ (.hostRegimeParam h .pauseLoad m))
  have hx := os_score (R := R) h
  have hz := host_mark (R := R) h m .pauseLoad
  have hL : MomentOn ({.xiHostOs h} ∪ {.hostRegimeParam h .pauseLoad m}) L
      (queueMoments p.hostLoadCap 1 1 l p.osPause).1 :=
    ⟨(hx.pair hz.toReads).comp (v := fun q => peakWork p.hostLoadCap l q.1 q.2)
        (by unfold peakWork; fun_prop),
      fun _ => mul_nonneg hc (Real.exp_pos _).le,
      by rw [queueMoments_real]; exact mul_nonneg (mul_nonneg hc zero_le_one) (Real.exp_pos _).le,
      work_mean l p.osPause hc hx hz (by simp)⟩
  let c := a * p.mixtureCenter - (Real.log p.osPause.first + Real.log p.osPause.second)/2
  have h₁ := hL.mulMark (host_mark h m .pauseMix) (by simp; decide)
    (Real.exp_pos c).le (a * p.mixtureWidth)
  have h₂ := h₁.mulMark (host_mark h m .pauseFirst) (by simp; decide) zero_le_one (-p.osPause.logSd/2)
  have h₃ := h₂.mulMark (host_mark h m .pauseSecond) (by simp; decide) zero_le_one (-p.osPause.logSd/2)
  simp only [queueMoments_real,one_mul,mul_one] at h₃
  rw [hostMixTerm_real,mixedQueueTerm_real]
  convert h₃ using 1
  · rfl
  simp only [l,c,mul_assoc,← Real.exp_add]
  ring_nf

local notation "hostMod" h:max m:max θ:max t:max =>
  factor (θ (HyperCoord.hostRegimeParam h HostDraw.pauseModulation m))
    (PathSample.hostGP (extractHyper θ) h HostGP.pause t)

private theorem host_intensity_le (h : H) (m : ℤ) (θ : HyperSpace H R) (t : ℝ) :
    let w := PathSample.hostPauseWeight (extractHyper θ) h m
    let μ := w * PathSample.hostPauseMean₁ (extractHyper θ) h m +
      (1-w) * PathSample.hostPauseMean₂ (extractHyper θ) h m
    PathSample.hostBlockLoad (extractHyper θ) h m t 0 / μ ≤
      hostMod h m θ t * ((hostPeak h m (1/2) θ + hostPeak h m (-(1/2)) θ)/2) := by
  intro w μ
  have hc := (hs.fractions p.hostLoadCap (by simp [WorldPrior.fractions])).1.le
  let os := θ (.xiHostOs h)
  let draw := fun k => θ (.hostRegimeParam h k m)
  let x := Real.log p.osPause.first + p.osPause.slope * os + p.osPause.logSd * draw .pauseFirst
  let y := Real.log p.osPause.second + p.osPause.slope * os + p.osPause.logSd * draw .pauseSecond
  let u := p.mixtureCenter + p.mixtureWidth * draw .pauseMix
  let l := p.osLoad.intercept + p.osLoad.slope * os + p.osLoad.sd * draw .pauseLoad +
    sigmoid (p.loadModulationWidth * draw .pauseModulation) *
      Real.tanh (PathSample.hostGP (extractHyper θ) h .pause t)
  have hld : PathSample.hostBlockLoad (extractHyper θ) h m t 0 ≤ p.hostLoadCap * Real.exp l :=
    mul_le_mul_of_nonneg_left (softmaxLoad_le_exp _ 0) hc
  have hp : 0 ≤ μ := add_nonneg
    (mul_nonneg (sigmoid_pos u).le (Real.exp_pos x).le)
    (mul_nonneg (sub_nonneg.mpr (sigmoid_lt_one u).le) (Real.exp_pos y).le)
  have he (a : ℝ) : hostMod h m θ t * hostPeak h m a θ =
      p.hostLoadCap * Real.exp l * Real.exp (a*u - (x+y)/2) := by
    simp only [hostPeak,peakWork,factor,factorAt,draw,l,u,x,y,os]
    rw [mul_left_comm]
    simp only [mul_assoc,← Real.exp_add]
    ring_nf
  rw [div_eq_mul_inv]
  refine (mul_le_mul hld (mixture_inverse x y u) (inv_nonneg.mpr hp)
    (mul_nonneg hc (Real.exp_pos _).le)).trans_eq ?_
  rw [← mul_div_assoc,← mul_div_assoc,mul_add (hostMod h m θ t),he,he,mul_add]

private theorem host_caps (h : H) (m : ℤ) :
    Covers ({.swHostCells h, .swHostRateG h} ∪ routeInputs)
      (fun θ : HyperSpace H R => fun u => PathSample.hostBlockLoad (extractHyper θ) h m u 0)
      (fun θ => PathSample.hostPauseMean₁ (extractHyper θ) h m)
      (fun θ => PathSample.hostPauseMean₂ (extractHyper θ) h m)
      (fun θ => PathSample.hostPauseWeight (extractHyper θ) h m)
      (fpHostPausedLoad,fpHostPausedRate) := by
  have hc := hs.fractions p.hostLoadCap (by simp [WorldPrior.fractions])
  have plain : Covers ({.swHostCells h, .swHostRateG h} ∪ routeInputs)
      (fun θ : HyperSpace H R => fun u => PathSample.hostBlockLoad (extractHyper θ) h m u 0)
      (fun θ => PathSample.hostPauseMean₁ (extractHyper θ) h m)
      (fun θ => PathSample.hostPauseMean₂ (extractHyper θ) h m)
      (fun θ => PathSample.hostPauseWeight (extractHyper θ) h m)
      (queueMoments p.hostLoadCap 1 1 p.osLoad p.osPause) := by
    refine covers_queue p.osLoad p.osPause hc.1.le
      (hs.positive _ (by simp [WorldPrior.positiveInputs]))
      (hs.positive _ (by simp [WorldPrior.positiveInputs]))
      (os_score h) (host_mark h m .pauseLoad)
      (host_mark h m .pauseFirst) (host_mark h m .pauseSecond)
      (host_mark h m .pauseModulation) (host_driver h .pause)
      (by simp) (by simp; decide)
      (by simp) (by simp; decide)
      (by simp [routeInputs])
      (fun _ => ⟨sigmoid_pos _,sigmoid_lt_one _⟩) ?_
    intro θ u
    exact mul_le_mul_of_nonneg_left (softmaxLoad_le_exp _ 0) hc.1.le
  rw [fpHostPausedRate_eq,min_def]
  split
  · exact plain
  have hz := host_mark (R := R) h m .pauseModulation
  have both := (hostPeak_mean (R := R) h m (1/2)).halfSum (hostPeak_mean h m (-(1/2)))
  exact ⟨plain.1,_,host_intensity_le h m,
    modulated hz.toReads hz.law (host_driver h .pause) both.toReads
      (by simp) (by simp; decide) (by simp [routeInputs]) both.avg⟩

/-- The host shares its load cap with medium storms. Restrict the
independent OS envelopes for both work and start intensity. -/
theorem unified_hostPaused_on_le (h : H) {A : Set (HyperSpace H R)} {mass : ℝ}
    (g : RouteMass A mass) {s t : Time} (hst : s ≤ t) :
    let work (v : UnifiedSpace H R) := PathSample.hostPaused (extractHyper v.1) (extractDyn v.2) h
    (∫⁻ v, (Prod.fst ⁻¹' A).indicator (fun q => ENNReal.ofReal (work q t - work q s)) v
      ∂unifiedMeasure ≤ ENNReal.ofReal (mass * (ratio * fpHostPausedLoad) * (t-s))) ∧
    unifiedMeasure {v | v.1 ∈ A ∧ work v s < work v t} ≤
      ENNReal.ofReal (mass * (ratio * fpHostPausedRate) * (t-s)) := by
  intro work
  let Ssw : Set (HyperCoord H R) := {.swHostCells h, .swHostRateG h}
  have hc := hs.fractions p.hostLoadCap (by simp [WorldPrior.fractions])
  rw [mul_left_comm mass ratio fpHostPausedLoad,mul_left_comm mass ratio fpHostPausedRate]
  refine fp_twoPhase_inc_and_jump_le A g.measurable (Ssw := Ssw)
    (sw := fun θ => (extractHyper θ) (.swHostCells h))
    (lamSw := fun θ => PathSample.hostSwRate (extractHyper θ) h)
    (sw' := fun v => pausedPath (v ⟨.swHostCells h, Or.inl rfl⟩))
    (lamSw' := fun v => PathSample.logNorm (Real.log p.hostSwitchRate.median) p.hostSwitchRate.logSd
      (v ⟨.swHostRateG h, Or.inr rfl⟩))
    (fun _ => rfl) (fun _ => rfl) (fun _ => pausedPath_zero _)
    (fun u => (measurable_pausedPath u).comp (measurable_pi_apply _))
    (fun _ _ => pausedPath_rightContinuous _ _) (fun _ => pausedPath_monotone _)
    (by unfold PathSample.logNorm; fun_prop) (fun _ => (PathSample.logNorm_pos _ _ _).le)
    (load := fun θ m u => PathSample.hostBlockLoad (extractHyper θ) h m u 0)
    (w := fun θ m => PathSample.hostPauseWeight (extractHyper θ) h m)
    (mean₁ := fun θ m => PathSample.hostPauseMean₁ (extractHyper θ) h m)
    (mean₂ := fun θ m => PathSample.hostPauseMean₂ (extractHyper θ) h m)
    (fun θ m => UnifiedWorld.continuous_hostBlockLoad h θ m 0)
    (fun m => UnifiedWorld.measurable_hostBlockLoad h m 0)
    (fun _ _ _ => mul_nonneg hc.1.le (softmaxLoad_pos _ 0).le)
    (fun _ _ _ => (mul_le_of_le_one_left (softmaxLoad_pos _ 0).le hc.2.le).trans (softmaxLoad_lt_one _ 0).le)
    (fun m => by
      unfold PathSample.hostPauseWeight extractHyper extractHyperCoord; dsimp only
      exact measurable_sigmoid.comp (measurable_const.add (measurable_const.mul
        (measurable_pi_apply (HyperCoord.hostRegimeParam h HostDraw.pauseMix m : HyperCoord H R)))))
    (fun _ _ => sigmoid_pos _) (fun _ _ => sigmoid_lt_one _)
    (fun m => by
      unfold PathSample.hostPauseMean₁ PathSample.logNorm PathSample.xiOs
        extractHyper extractHyperCoord; dsimp only; fun_prop)
    (fun m => by
      unfold PathSample.hostPauseMean₂ PathSample.logNorm PathSample.xiOs
        extractHyper extractHyperCoord; dsimp only; fun_prop)
    (fun _ _ => PathSample.logNorm_pos _ _ _) (fun _ _ => PathSample.logNorm_pos _ _ _)
    (cell₁ := fun ω m => ω (.hostPauseCells h 0 m))
    (cell₂ := fun ω m => ω (.hostPauseCells h 1 m))
    (fun m => measurable_pi_apply (DynCoord.hostPauseCells h 0 m : DynCoord H R))
    (fun m => measurable_pi_apply (DynCoord.hostPauseCells h 1 m : DynCoord H R))
    (fun m => hasLaw_dynCoord_fp (.hostPauseCells h 0 m))
    (fun m => hasLaw_dynCoord_fp (.hostPauseCells h 1 m))
    (mul_nonneg g.nonneg fpHostPausedLoad_nonneg) (mul_nonneg g.nonneg fpHostPausedRate_nonneg)
    (fun m => (host_caps h m).restrict g (by simp [routeInputs])) hst

theorem unified_hostPaused_inc_and_jump_le_modulated (h : H) {s t : Time} (hst : s ≤ t) :
    (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal
        (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h t
          - PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h s) ∂unifiedMeasure
      ≤ ENNReal.ofReal (ratio * fpHostPausedLoad * (t - s)))
    ∧ (unifiedMeasure {p : UnifiedSpace H R |
        PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h s
          < PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h t}
      ≤ ENNReal.ofReal (ratio * fpHostPausedRate * (t - s))) := by
  simpa only [Set.preimage_univ,Set.indicator_univ,Set.mem_univ,true_and,one_mul] using
    unified_hostPaused_on_le (R := R) h RouteMass.all hst

end HostPauses

private theorem channel_bounds {A : Set (HyperSpace H R)} {mass b r : ℝ}
    (g : RouteMass A mass) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hcaps : ∀ m, Covers ({.swChannelCells, .swChannelRateG} ∪ routeInputs)
      (fun θ : HyperSpace H R => PathSample.channelLoadAt (extractHyper θ) m)
      (fun θ => PathSample.channelMean₁ (extractHyper θ) m)
      (fun θ => PathSample.channelMean₂ (extractHyper θ) m)
      (fun θ => PathSample.channelWeight (extractHyper θ) m) (b,r))
    {s t : Time} (hst : s ≤ t) :
    let work (v : UnifiedSpace H R) := PathSample.channelStorm (extractHyper v.1) (extractDyn v.2)
    (∫⁻ v, (Prod.fst ⁻¹' A).indicator (fun q => ENNReal.ofReal (work q t - work q s)) v
      ∂unifiedMeasure ≤ ENNReal.ofReal (mass * (ratio * b) * (t-s))) ∧
    unifiedMeasure {v | v.1 ∈ A ∧ work v s < work v t} ≤
      ENNReal.ofReal (mass * (ratio * r) * (t-s)) := by
  intro work
  let Ssw : Set (HyperCoord H R) := {.swChannelCells, .swChannelRateG}
  have hc := hs.fractions p.channelLoadCap (by simp [WorldPrior.fractions])
  rw [mul_left_comm mass ratio b,mul_left_comm mass ratio r]
  refine fp_twoPhase_inc_and_jump_le A g.measurable (Ssw := Ssw)
    (sw := fun θ => (extractHyper θ) .swChannelCells)
    (lamSw := fun θ => PathSample.chSwRate (extractHyper θ))
    (sw' := fun v => pausedPath (v ⟨.swChannelCells, Or.inl rfl⟩))
    (lamSw' := fun v => PathSample.logNorm (Real.log p.channelSwitchRate.median)
      p.channelSwitchRate.logSd (v ⟨.swChannelRateG, Or.inr rfl⟩))
    (fun _ => rfl) (fun _ => rfl) (fun _ => pausedPath_zero _)
    (fun u => (measurable_pausedPath u).comp (measurable_pi_apply _))
    (fun _ _ => pausedPath_rightContinuous _ _) (fun _ => pausedPath_monotone _)
    (by unfold PathSample.logNorm; fun_prop) (fun _ => (PathSample.logNorm_pos _ _ _).le)
    (load := fun θ => PathSample.channelLoadAt (extractHyper θ))
    (w := fun θ => PathSample.channelWeight (extractHyper θ))
    (mean₁ := fun θ => PathSample.channelMean₁ (extractHyper θ))
    (mean₂ := fun θ => PathSample.channelMean₂ (extractHyper θ))
    UnifiedWorld.continuous_channelLoadAt UnifiedWorld.measurable_channelLoadAt
    (fun θ m t => (channelLoadAt_mem (extractHyper θ) m t).1.le)
    (fun θ m t => (channelLoadAt_mem (extractHyper θ) m t).2.le.trans hc.2.le)
    UnifiedWorld.measurable_channelWeight
    (fun _ _ => sigmoid_pos _) (fun _ _ => sigmoid_lt_one _)
    (fun m => by
      unfold PathSample.channelMean₁ PathSample.logNorm PathSample.xiCh extractHyper extractHyperCoord
      dsimp only
      fun_prop)
    (fun m => by
      unfold PathSample.channelMean₂ PathSample.logNorm PathSample.xiCh extractHyper extractHyperCoord
      dsimp only
      fun_prop)
    (fun _ _ => PathSample.logNorm_pos _ _ _) (fun _ _ => PathSample.logNorm_pos _ _ _)
    (cell₁ := fun ω m => ω (.chStormCells 0 m)) (cell₂ := fun ω m => ω (.chStormCells 1 m))
    (fun m => measurable_pi_apply (DynCoord.chStormCells 0 m : DynCoord H R))
    (fun m => measurable_pi_apply (DynCoord.chStormCells 1 m : DynCoord H R))
    (fun m => hasLaw_dynCoord_fp (.chStormCells 0 m))
    (fun m => hasLaw_dynCoord_fp (.chStormCells 1 m))
    (mul_nonneg g.nonneg hb) (mul_nonneg g.nonneg hr)
    (fun m => (hcaps m).restrict g (by simp [routeInputs])) hst

theorem unified_channelStorm_inc_and_jump_le_modulated {s t : Time} (hst : s ≤ t) :
    (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal
        (PathSample.channelStorm (extractHyper p.1) (extractDyn p.2) t
          - PathSample.channelStorm (extractHyper p.1) (extractDyn p.2) s) ∂unifiedMeasure
      ≤ ENNReal.ofReal (ratio * fpChannelStormLoad * (t - s)))
    ∧ (unifiedMeasure {p : UnifiedSpace H R |
        PathSample.channelStorm (extractHyper p.1) (extractDyn p.2) s
          < PathSample.channelStorm (extractHyper p.1) (extractDyn p.2) t}
      ≤ ENNReal.ofReal (ratio * fpChannelStormRate * (t - s))) := by
  have hc := hs.fractions p.channelLoadCap (by simp [WorldPrior.fractions])
  suffices caps : ∀ m, Covers ({.swChannelCells, .swChannelRateG} ∪ routeInputs)
      (fun θ : HyperSpace H R => PathSample.channelLoadAt (extractHyper θ) m)
      (fun θ => PathSample.channelMean₁ (extractHyper θ) m)
      (fun θ => PathSample.channelMean₂ (extractHyper θ) m)
      (fun θ => PathSample.channelWeight (extractHyper θ) m) (fpChannelStormLoad,fpChannelStormRate) by
    simpa only [Set.preimage_univ,Set.indicator_univ,Set.mem_univ,true_and,one_mul] using
      channel_bounds RouteMass.all fpChannelStormLoad_nonneg fpChannelStormRate_nonneg caps hst
  intro m
  refine covers_queue p.channelLoad p.channelStorm hc.1.le
    (hs.positive _ (by simp [WorldPrior.positiveInputs]))
    (hs.positive _ (by simp [WorldPrior.positiveInputs]))
    channel_score (channel_mark m .load)
    (channel_mark m .firstDuration) (channel_mark m .secondDuration)
    (channel_mark m .modulation) channel_driver
    (by simp) (by simp; decide) (by simp) (by simp; decide) (by simp [routeInputs])
    (fun _ => ⟨sigmoid_pos _,sigmoid_lt_one _⟩) ?_
  intro θ u
  exact mul_le_mul_of_nonneg_left (sigmoid_le_exp _) hc.1.le

section Storms

/-- Unnormalized work and input rates before averaging the independent
modulation. The same latent score affects load, duration and mixture. -/
def stormBounds (c : ℝ) (b : ℝ → ℝ) (l : Logit ℝ) (d : Durations ℝ) : ℝ × ℝ :=
  let term (a : ℝ) := mixedQueueTerm c (b (l.slope - d.slope - a * p.stormMixSensitivity)) a l d
  (c * b l.slope * Real.exp (l.intercept + 1 + l.sd^2/2), (term (1/2) + term (-(1/2)))/2)

omit hs in
theorem stormBounds_nonneg (l : Logit ℝ) (d : Durations ℝ) {b : ℝ → ℝ} (hc : 0 ≤ c)
    (hb : ∀ a, 0 ≤ b a) : 0 ≤ (stormBounds c b l d).1 ∧ 0 ≤ (stormBounds c b l d).2 := by
  have hn (a x : ℝ) : 0 ≤ mixedQueueTerm c (b x) a l d := by
    rw [mixedQueueTerm_real]
    exact mul_nonneg (mul_nonneg hc (hb _)) (Real.exp_pos _).le
  exact ⟨mul_nonneg (mul_nonneg hc (hb _)) (Real.exp_pos _).le,
    div_nonneg (add_nonneg (hn _ _) (hn _ _)) (by norm_num)⟩

variable {M : Set (HyperCoord H R)} {W : HyperSpace H R → ℝ}
  (l : Logit ℝ) (d : Durations ℝ) (event : Set (HyperSpace H R)) {b : ℝ → ℝ}

private def stormPeak (c : ℝ) (X Z : HyperSpace H R → ℝ) (a : ℝ) (θ : HyperSpace H R) :=
  c * event.indicator (fun v => Real.exp (a * X v)) θ *
    Real.exp (l.intercept + 1 + l.sd * Z θ)

private def stormStart (c : ℝ) (X Z Y Z₁ Z₂ : HyperSpace H R → ℝ) (a : ℝ) (θ : HyperSpace H R) :=
  stormPeak l event c X Z (l.slope - d.slope - a * p.stormMixSensitivity) θ *
    (Real.exp (a * p.mixtureCenter - (Real.log d.first + Real.log d.second)/2) *
      Real.exp (a * p.mixtureWidth * Y θ)) *
    Real.exp (-d.logSd/2 * Z₁ θ) * Real.exp (-d.logSd/2 * Z₂ θ)

omit hs in
private theorem storm_start_le (hc : 0 ≤ c) {G : HyperSpace H R → Time → ℝ}
    {load : HyperSpace H R → Time → ℝ}
    (hld : ∀ θ u, load θ u ≤ c * Real.exp ((l.intercept + l.slope * X θ + l.sd * Z θ)
      + sigmoid (p.loadModulationWidth * W θ) * Real.tanh (G θ u))) (θ : HyperSpace H R) (t : Time) :
    let w := sigmoid (p.mixtureCenter - p.stormMixSensitivity * X θ + p.mixtureWidth * Y θ)
    let J := stormStart l d event c X Z Y Z₁ Z₂
    event.indicator (fun v => load v t) θ / (w * duration d d.first (X θ) (Z₁ θ) +
      (1-w) * duration d d.second (X θ) (Z₂ θ)) ≤
        factor (W θ) (G θ t) * ((J (1/2) θ + J (-(1/2)) θ)/2) := by
  intro w J
  by_cases ha : θ ∈ event
  · let u := p.mixtureCenter - p.stormMixSensitivity * X θ + p.mixtureWidth * Y θ
    let x := Real.log d.first + d.slope * X θ + d.logSd * Z₁ θ
    let y := Real.log d.second + d.slope * X θ + d.logSd * Z₂ θ
    let z := l.intercept + l.slope * X θ + l.sd * Z θ +
      sigmoid (p.loadModulationWidth * W θ) * Real.tanh (G θ t)
    have hp : 0 ≤ sigmoid u * Real.exp x + (1 - sigmoid u) * Real.exp y := add_nonneg
      (mul_nonneg (sigmoid_pos u).le (Real.exp_pos _).le)
      (mul_nonneg (sub_nonneg.mpr (sigmoid_lt_one u).le) (Real.exp_pos _).le)
    have he (a : ℝ) : factor (W θ) (G θ t) * J a θ =
        c * Real.exp z * Real.exp (a*u - (x+y)/2) := by
      simp only [J,stormStart,stormPeak,Set.indicator_of_mem ha,factor,factorAt,z,u,x,y,mul_assoc]
      rw [mul_left_comm]
      simp only [← Real.exp_add]
      ring_nf
    rw [Set.indicator_of_mem ha,div_eq_mul_inv]
    refine (mul_le_mul (hld θ t) (mixture_inverse x y u) (inv_nonneg.mpr hp)
      (mul_nonneg hc (Real.exp_pos _).le)).trans_eq ?_
    rw [← mul_div_assoc,← mul_div_assoc,mul_add (factor (W θ) (G θ t)),he,he,mul_add]
  simp [J,stormStart,stormPeak,Set.indicator_of_notMem ha]

omit hs in
private theorem covers_storm (hc : 0 ≤ c)
    (hx : ∀ a, MomentOn S (event.indicator (fun θ => Real.exp (a * X θ))) (b a))
    (hz : Mark U Z) (hy : Mark V Y) (h₁ : Mark A Z₁) (h₂ : Mark B Z₂)
    (hw : Mark M W) {G : HyperSpace H R → Time → ℝ} (hg : Driver D G)
    (hi : Disjoint S U) (hj : Disjoint (S ∪ U) V)
    (hk : Disjoint ((S ∪ U) ∪ V) A) (hm : Disjoint (((S ∪ U) ∪ V) ∪ A) B)
    (ha : Disjoint M D) (hb : Disjoint (M ∪ D) ((((S ∪ U) ∪ V) ∪ A) ∪ B))
    (ht : Disjoint ((M ∪ D) ∪ ((((S ∪ U) ∪ V) ∪ A) ∪ B)) T)
    {load : HyperSpace H R → Time → ℝ}
    (hld : ∀ θ u, load θ u ≤ c * Real.exp ((l.intercept + l.slope * X θ + l.sd * Z θ)
      + sigmoid (p.loadModulationWidth * W θ) * Real.tanh (G θ u))) :
    Covers T (fun θ u => event.indicator (fun v => load v u) θ)
      (fun θ => duration d d.first (X θ) (Z₁ θ)) (fun θ => duration d d.second (X θ) (Z₂ θ))
      (fun θ => sigmoid (p.mixtureCenter - p.stormMixSensitivity * X θ + p.mixtureWidth * Y θ))
      (stormBounds c b l d) := by
  have work (a : ℝ) : MomentOn (S ∪ U) (stormPeak l event c X Z a)
      (c * b a * Real.exp (l.intercept + 1 + l.sd^2/2)) := by
    have h := (hx a).mulMark hz hi (mul_nonneg hc (Real.exp_pos (l.intercept + 1)).le) l.sd
    convert h using 1
    · funext θ
      rw [stormPeak,Real.exp_add (l.intercept + 1)]
      ring
    rw [Real.exp_add (l.intercept + 1)]
    ring
  have phase (a : ℝ) : MomentOn ((((S ∪ U) ∪ V) ∪ A) ∪ B) (stormStart l d event c X Z Y Z₁ Z₂ a)
      (mixedQueueTerm c (b (l.slope - d.slope - a * p.stormMixSensitivity)) a l d) := by
    let v := a * p.mixtureCenter - (Real.log d.first + Real.log d.second)/2
    have loadAvg := work (l.slope - d.slope - a * p.stormMixSensitivity)
    have mix := loadAvg.mulMark hy hj (Real.exp_pos v).le (a * p.mixtureWidth)
    have first := mix.mulMark h₁ hk zero_le_one (-d.logSd/2)
    have second := first.mulMark h₂ hm zero_le_one (-d.logSd/2)
    simp only [one_mul] at second
    rw [mixedQueueTerm_real]
    convert second using 1
    · rfl
    simp only [v,mul_assoc,← Real.exp_add]
    ring_nf
  have both := (phase (1/2)).halfSum (phase (-(1/2)))
  have sub : S ∪ U ⊆ (((S ∪ U) ∪ V) ∪ A) ∪ B :=
    Set.Subset.trans Set.subset_union_left (Set.Subset.trans Set.subset_union_left Set.subset_union_left)
  have hL := work l.slope
  refine ⟨⟨_,?_,modulated hw.toReads hw.law hg hL.toReads ha (hb.mono_right sub)
    (ht.mono_left (Set.union_subset_union_right _ sub)) hL.avg⟩,
    ⟨_,storm_start_le l d event hc hld,
      modulated hw.toReads hw.law hg both.toReads ha hb ht both.avg⟩⟩
  intro θ u
  by_cases h : θ ∈ event
  · simp only [Set.indicator_of_mem h]
    refine (hld θ u).trans_eq ?_
    simp only [stormPeak,Set.indicator_of_mem h,factor,factorAt,mul_assoc]
    rw [mul_left_comm]
    simp only [← Real.exp_add]
    ring_nf
  simp [stormPeak,Set.indicator_of_notMem h]

open Unisono.Spec.Processes (pairOf)

variable {i j : H} (hij : i ≠ j)
local notation "keys" => ({HyperCoord.xiGlobalNet, HyperCoord.xiHostNet i, HyperCoord.xiHostNet j,
  HyperCoord.xiPairRoute (pairOf i j hij), HyperCoord.pairBaseRttG (pairOf i j hij)} : Set (HyperCoord H R))
local notation "score" a:max => event.indicator (fun θ =>
  Real.exp (a * PathSample.xiNet (extractHyper θ) i))

/-- The transmitter's score and the round-trip gate share host draws. -/
theorem unified_mediumStorm_on_le (he : MeasurableSet event) (hr : ∀ a, Reads keys (score a))
    (hb : ∀ a, 0 ≤ b a)
    (hi : ∀ a, ∫⁻ θ, ENNReal.ofReal ((score a) θ) ∂hyperMeasure ≤ ENNReal.ofReal (b a))
    {s t : Time} (hst : s ≤ t) :
    let work (w : UnifiedSpace H R) := PathSample.mediumStorm (extractHyper w.1) (extractDyn w.2) i
    let costs := stormBounds p.hostLoadCap b p.mediumLoad p.mediumStorm
    (∫⁻ w, (Prod.fst ⁻¹' event).indicator (fun q => ENNReal.ofReal (work q t - work q s)) w
      ∂unifiedMeasure ≤ ENNReal.ofReal (ratio * costs.1 * (t-s))) ∧
    unifiedMeasure {w | w.1 ∈ event ∧ work w s < work w t} ≤
      ENNReal.ofReal (ratio * costs.2 * (t-s)) := by
  have hc := (hs.fractions p.hostLoadCap (by simp [WorldPrior.fractions])).1.le
  have hn := stormBounds_nonneg p.mediumLoad p.mediumStorm hc hb
  refine medium_on i event he hn.1 hn.2 ?_ hst
  intro m
  refine covers_storm p.mediumLoad p.mediumStorm event hc (S := keys)
    (X := fun θ => PathSample.xiNet (extractHyper θ) i)
    (load := fun θ u => PathSample.hostBlockLoad (extractHyper θ) i m u 1)
    (fun a => ⟨hr a, fun θ => Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) θ,hb a,hi a⟩)
    (host_mark i m .stormLoad) (host_mark i m .stormMix)
    (host_mark i m .stormFirst) (host_mark i m .stormSecond)
    (host_mark i m .stormModulation) (host_driver i .storm)
    (by simp) (by simp; decide) (by simp; decide) (by simp; decide)
    (by simp) (by simp; decide) (by simp) ?_
  intro θ u
  exact mul_le_mul_of_nonneg_left (softmaxLoad_le_exp _ 1) hc

/-- The shared channel has a single Gaussian score and one duration
mixture for every transmission at the same reference time. -/
theorem unified_channelStorm_mix_le {A : Set (HyperSpace H R)} {mass : ℝ}
    (g : RouteMass A mass) {s t : Time} (hst : s ≤ t) :
    let costs := stormBounds p.channelLoadCap (fun a => Real.exp (a^2/2)) p.channelLoad p.channelStorm
    let work (v : UnifiedSpace H R) := PathSample.channelStorm (extractHyper v.1) (extractDyn v.2)
    (∫⁻ v, (Prod.fst ⁻¹' A).indicator (fun q => ENNReal.ofReal (work q t - work q s)) v
      ∂unifiedMeasure ≤ ENNReal.ofReal (mass * (ratio * costs.1) * (t-s))) ∧
    unifiedMeasure {v | v.1 ∈ A ∧ work v s < work v t} ≤
      ENNReal.ofReal (mass * (ratio * costs.2) * (t-s)) := by
  intro costs work
  have hc := (hs.fractions p.channelLoadCap (by simp [WorldPrior.fractions])).1.le
  have hn := stormBounds_nonneg p.channelLoad p.channelStorm hc
    (fun a => (Real.exp_pos (a^2/2)).le)
  refine channel_bounds g hn.1 hn.2 ?_ hst
  intro m
  have hscore (a : ℝ) : MomentOn {.xiChannel}
      (Set.univ.indicator (fun θ : HyperSpace H R => Real.exp (a * θ .xiChannel)))
      (Real.exp (a^2/2)) := by
    rw [Set.indicator_univ]
    have hz := channel_score (H := H) (R := R)
    exact ⟨hz.toReads.comp (v := fun x => Real.exp (a*x)) (by fun_prop),
      fun _ => (Real.exp_pos _).le, (Real.exp_pos _).le, by simpa only [one_mul,mul_one] using hz.moment a⟩
  have cap := covers_storm p.channelLoad p.channelStorm Set.univ hc
    (T := {.swChannelCells,.swChannelRateG} ∪ routeInputs) (X := fun θ => θ .xiChannel)
    (load := fun θ => PathSample.channelLoadAt (extractHyper θ) m)
    hscore (channel_mark m .load) (channel_mark m .mixture)
    (channel_mark m .firstDuration) (channel_mark m .secondDuration)
    (channel_mark m .modulation) channel_driver
    (by simp) (by simp; decide) (by simp; decide) (by simp; decide)
    (by simp) (by simp; decide) (by simp [routeInputs])
    (fun _ _ => mul_le_mul_of_nonneg_left (sigmoid_le_exp _) hc)
  simpa only [Set.indicator_univ] using! cap

end Storms

end TwoPhase

/-- Generic symmetric two-phase (`rate₁ = rate₂ = load / (2 * mean)`) full-prior wrapper. -/
private theorem fp_symmPhase_inc_and_jump_le
    {Ssw : Set (HyperCoord H R)}
    {sw : HyperSpace H R → Time → ℝ} {lamSw : HyperSpace H R → ℝ}
    {sw' : ((k : Ssw) → k.1.Val) → Time → ℝ} {lamSw' : ((k : Ssw) → k.1.Val) → ℝ}
    (hsw_eq : ∀ θ, sw θ = sw' fun k => θ k.1) (hlam_eq : ∀ θ, lamSw θ = lamSw' fun k => θ k.1)
    (hsw_0 : ∀ θ, sw θ 0 = 0) (hsw_m : ∀ u, Measurable fun v => sw' v u)
    (hsw_rc : ∀ v u, ContinuousWithinAt (sw' v) (Set.Ici u) u) (hsw_mono : ∀ θ, Monotone (sw θ))
    (hlam_m : Measurable lamSw') (hlam_nn : ∀ θ, 0 ≤ lamSw θ)
    {load mean : HyperSpace H R → ℤ → ℝ}
    (hld_m : ∀ m, Measurable fun θ => load θ m) (hld_nn : ∀ θ m, 0 ≤ load θ m)
    (hm_m : ∀ m, Measurable fun θ => mean θ m) (hm_pos : ∀ θ m, 0 < mean θ m)
    {cell₁ cell₂ : DynSpace H R → ℤ → Cells}
    (hcell₁_m : ∀ m, Measurable fun ω => cell₁ ω m) (hcell₂_m : ∀ m, Measurable fun ω => cell₂ ω m)
    (hlaw₁ : ∀ m, HasLaw (fun ω => cell₁ ω m) (cellsLaw 1 unitExp) dynMeasure)
    (hlaw₂ : ∀ m, HasLaw (fun ω => cell₂ ω m) (cellsLaw 1 unitExp) dynMeasure)
    {L_cap R_cap : HyperSpace H R → ℤ → ℝ} {E_load E_rate : ℝ}
    (hEl : 0 ≤ E_load) (hEr : 0 ≤ E_rate)
    (hL_le : ∀ θ m, load θ m ≤ L_cap θ m)
    (hR_le : ∀ θ m, L_cap θ m * (mean θ m)⁻¹ ≤ R_cap θ m)
    (hL_m : ∀ m, Measurable fun θ => L_cap θ m) (hR_m : ∀ m, Measurable fun θ => R_cap θ m)
    (hL_ind : ∀ m, IndepFun (fun θ => ENNReal.ofReal (L_cap θ m))
        (fun θ (k : Ssw) => θ k.1) hyperMeasure)
    (hR_ind : ∀ m, IndepFun (fun θ => ENNReal.ofReal (R_cap θ m))
        (fun θ (k : Ssw) => θ k.1) hyperMeasure)
    (hL_int : ∀ m, ∫⁻ θ, ENNReal.ofReal (L_cap θ m) ∂hyperMeasure ≤ ENNReal.ofReal E_load)
    (hR_int : ∀ m, ∫⁻ θ, ENNReal.ofReal (R_cap θ m) ∂hyperMeasure ≤ ENNReal.ofReal E_rate)
    {s t : Time} (hst : s ≤ t) :
    let r : HyperSpace H R → ℤ → Time → ℝ := fun θ m _ => load θ m / (2 * mean θ m)
    let X : UnifiedSpace H R → Time → ℝ := fun p =>
      switchedCox (sw p.1) (lamSw p.1) (r p.1) (r p.1) (mean p.1) (mean p.1)
        (fun m => pausedPath (cell₁ p.2 m)) (fun m => pausedPath (cell₂ p.2 m))
    (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (X p t - X p s) ∂unifiedMeasure
        ≤ ENNReal.ofReal (E_load * (t - s)))
      ∧ (unifiedMeasure {p : UnifiedSpace H R | X p s < X p t}
          ≤ ENNReal.ofReal (E_rate * (t - s))) := by
  intro r X
  exact switchedCox_unified_inc_and_jump_le hsw_eq hlam_eq hsw_0 hsw_m hsw_rc hsw_mono hlam_m
    hlam_nn (rate₁ := r) (rate₂ := r) (mean₁ := mean) (mean₂ := mean)
    (M₁ := fun θ m => load θ m / (2 * mean θ m)) (M₂ := fun θ m => load θ m / (2 * mean θ m))
    (fun _ _ => continuous_const) (fun _ _ => continuous_const)
    (fun θ m _ => div_nonneg (hld_nn θ m) (by linarith [hm_pos θ m]))
    (fun θ m _ => div_nonneg (hld_nn θ m) (by linarith [hm_pos θ m]))
    (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
    (fun θ m => (hm_pos θ m).le) (fun θ m => (hm_pos θ m).le)
    (fun m => ((hld_m m).comp measurable_fst).div
      (measurable_const.mul ((hm_m m).comp measurable_fst)))
    (fun m => ((hld_m m).comp measurable_fst).div
      (measurable_const.mul ((hm_m m).comp measurable_fst)))
    hm_m hm_m hcell₁_m hcell₂_m hlaw₁ hlaw₂
    (L_cap := fun θ m _ => L_cap θ m) (R_cap := fun θ m _ => R_cap θ m) hEl hEr
    (fun θ m _ => by
      dsimp only [r]; have hmp := hm_pos θ m
      rw [show mean θ m * (load θ m / (2 * mean θ m)) + mean θ m * (load θ m / (2 * mean θ m))
          = load θ m by field_simp [hmp.ne']; ring]
      exact hL_le θ m)
    (fun θ m _ => by
      dsimp only [r]; have hmp := hm_pos θ m
      rw [show load θ m / (2 * mean θ m) + load θ m / (2 * mean θ m)
          = load θ m * (mean θ m)⁻¹ by field_simp [hmp.ne']; ring]
      exact (mul_le_mul_of_nonneg_right (hL_le θ m) (inv_nonneg.mpr hmp.le)).trans (hR_le θ m))
    (fun m => (hL_m m).comp measurable_fst) (fun m => (hR_m m).comp measurable_fst)
    (fun m _ => hL_ind m) (fun m _ => hR_ind m)
    (fun m _ => hL_int m) (fun m _ => hR_int m) hst

section MacStall

set_option linter.concreteInstances false
open QueueModulation (Reads)
variable [p : WorldPrior ℝ]

/-- Use the sum of the two endpoint moments to cover their maximum
for either sign of the load slope. -/
def fpStallLoad :=
  p.stallCap * 2 * Real.exp (p.stallLoad.intercept +
    (p.stallLoad.slope^2 * networkVariance + p.stallLoad.sd^2) / 2)

/-- Both phases use the same inverse duration, each at half intensity. -/
def fpStallRate := fpStallLoad * ((1 / p.stallDuration.median) *
  Real.exp (p.stallDuration.logSd^2 / 2))

private theorem stallLoad_reads (i j : H) (m : ℤ) :
    Reads ({.xiGlobalNet, .xiHostNet i, .xiHostNet j} ∪
      {(.linkMacHolParam i j StallDraw.load m : HyperCoord H R)})
      (fun θ => PathSample.macHolLoad (extractHyper θ) i j m) := by
  have h := (pair_score (R := R) i j).pair
    (Reads.coord (.linkMacHolParam i j StallDraw.load m))
  exact h.comp (v := fun z : ℝ × ℝ => p.stallCap * sigmoid (p.stallLoad.intercept +
    p.stallLoad.slope * z.1 + p.stallLoad.sd * z.2))
    (measurable_const.mul (measurable_sigmoid.comp (by fun_prop)))

private theorem stallMean_reads (i j : H) (m : ℤ) :
    Reads {(.linkMacHolParam i j StallDraw.duration m : HyperCoord H R)}
      (fun θ => PathSample.macHolMean (extractHyper θ) i j m) :=
  (Reads.coord (.linkMacHolParam i j StallDraw.duration m)).comp
    (v := fun z : ℝ => PathSample.logNorm (Real.log p.stallDuration.median) p.stallDuration.logSd z)
    (by unfold PathSample.logNorm; fun_prop)

variable [hs : TimingSupport p]

theorem fpStallLoad_nonneg : 0 ≤ fpStallLoad :=
  mul_nonneg (mul_nonneg (hs.fractions _ (by simp [WorldPrior.fractions])).1.le
    zero_le_two) (Real.exp_pos _).le

theorem fpStallRate_nonneg : 0 ≤ fpStallRate :=
  mul_nonneg fpStallLoad_nonneg (mul_nonneg
    (one_div_pos.mpr (hs.positive _ (by simp [WorldPrior.positiveInputs]))).le (Real.exp_pos _).le)

private theorem stall_load_le (i j : H) (m : ℤ) :
    ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (PathSample.macHolLoad (extractHyper θ) i j m)
      ∂hyperMeasure ≤ ENNReal.ofReal fpStallLoad := by
  have hc := (hs.fractions p.stallCap (by simp [WorldPrior.fractions])).1
  have hx := pair_score (R := R) i j
  have hz := Reads.coord (HyperCoord.linkMacHolParam i j StallDraw.load m : HyperCoord H R)
  refine le_trans (lintegral_mono fun θ => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (sigmoid_le_exp _) hc.le)) ?_
  refine (fp_lintegral_const_exp_add hx.meas hz.meas (hx.indep hz (by simp))
    (hasLaw_hyperCoord_fp _) (μ := p.stallLoad.intercept) (b := p.stallLoad.sd) hc.le
    (mul_pos hx.positive (Real.exp_pos _)).le (hx.moment p.stallLoad.slope)).trans_eq
      (congrArg ENNReal.ofReal ?_)
  unfold fpStallLoad
  rw [← mul_assoc, mul_assoc (p.stallCap * 2), ← Real.exp_add]
  congr 2
  ring

omit p hs in
private theorem stall_mark (i j : H) (m : ℤ) (d : StallDraw) :
    Mark {.linkMacHolParam i j d m}
      (fun θ : HyperSpace H R => θ (.linkMacHolParam i j d m)) :=
  ⟨Reads.coord _, hasLaw_hyperCoord_fp _⟩

private theorem with_duration {i j : H} {m : ℤ} {S : Set (HyperCoord H R)}
    {L : HyperSpace H R → ℝ} {b : ℝ} (hL : MomentOn S L b)
    (hd : Disjoint S {.linkMacHolParam i j .duration m}) :
    MomentOn (S ∪ {.linkMacHolParam i j .duration m})
      (fun θ => L θ * (PathSample.macHolMean (extractHyper θ) i j m)⁻¹)
      (b * ((1 / p.stallDuration.median) * Real.exp (p.stallDuration.logSd^2 / 2))) := by
  have hm := hs.positive p.stallDuration.median (by simp [WorldPrior.positiveInputs])
  have h := hL.mulMark (stall_mark i j m .duration) hd (one_div_pos.mpr hm).le
    (-p.stallDuration.logSd)
  rw [neg_sq] at h
  have he (θ : HyperSpace H R) : (PathSample.macHolMean (extractHyper θ) i j m)⁻¹ =
      1 / p.stallDuration.median *
        Real.exp (-p.stallDuration.logSd * θ (.linkMacHolParam i j .duration m)) := by
    rw [PathSample.macHolMean,PathSample.logNorm,Real.exp_add,Real.exp_log hm,
      mul_inv,one_div,neg_mul,Real.exp_neg]
    rfl
  simp_rw [he]
  exact h

/-- Restrict both phase rates to the same static route event. The
duration draw stays independent of the work envelope in every regime. -/
private theorem stall_on (i j : H) (A : Set (HyperSpace H R)) (hA : MeasurableSet A)
    {S : ℤ → Set (HyperCoord H R)} {L : HyperSpace H R → ℤ → ℝ} {b : ℝ}
    (hcap : ∀ θ m, A.indicator (fun x => PathSample.macHolLoad (extractHyper x) i j m) θ ≤ L θ m)
    (hL : ∀ m, MomentOn (S m) (fun θ => L θ m) b)
    (hd : ∀ m, Disjoint (S m) {.linkMacHolParam i j .duration m})
    (hi : ∀ m, Disjoint (S m) {.swLinkCells i j, .swLinkRateG i j})
    {s t : Time} (hst : s ≤ t) :
    let X := fun w : UnifiedSpace H R => PathSample.macHolPaused (extractHyper w.1) (extractDyn w.2) i j
    (∫⁻ w, (Prod.fst ⁻¹' A).indicator (fun q => ENNReal.ofReal (X q t - X q s)) w
      ∂unifiedMeasure ≤ ENNReal.ofReal (b * (t-s))) ∧
    unifiedMeasure {w | w.1 ∈ A ∧ X w s < X w t} ≤ ENNReal.ofReal
      (b * (1 / p.stallDuration.median * Real.exp (p.stallDuration.logSd^2/2)) * (t-s)) := by
  intro X
  let Ssw : Set (HyperCoord H R) := {.swLinkCells i j, .swLinkRateG i j}
  have hc := (hs.fractions p.stallCap (by simp [WorldPrior.fractions])).1
  let load := fun (θ : HyperSpace H R) m =>
    A.indicator (fun x => PathSample.macHolLoad (extractHyper x) i j m) θ
  let mean := fun θ : HyperSpace H R => PathSample.macHolMean (extractHyper θ) i j
  have hR (m) := with_duration (hL m) (hd m)
  have h := fp_symmPhase_inc_and_jump_le (Ssw := Ssw)
    (sw := fun θ => (extractHyper θ) (.swLinkCells i j))
    (lamSw := fun θ => PathSample.linkSwRate (extractHyper θ) i j)
    (sw' := fun v => pausedPath (v ⟨.swLinkCells i j, Or.inl rfl⟩))
    (lamSw' := fun v => PathSample.logNorm (Real.log p.linkSwitchRate.median) p.linkSwitchRate.logSd
      (v ⟨.swLinkRateG i j, Or.inr rfl⟩))
    (fun _ => rfl) (fun _ => rfl) (fun _ => pausedPath_zero _)
    (fun u => (measurable_pausedPath u).comp (measurable_pi_apply _))
    (fun _ _ => pausedPath_rightContinuous _ _) (fun _ => pausedPath_monotone _)
    (by unfold PathSample.logNorm; fun_prop) (fun _ => (PathSample.logNorm_pos _ _ _).le)
    (load := load) (mean := mean)
    (fun m => (stallLoad_reads i j m).meas.indicator hA)
    (fun _ _ => Set.indicator_nonneg (fun _ _ => mul_nonneg hc.le (sigmoid_pos _).le) _)
    (fun m => (stallMean_reads i j m).meas)
    (fun _ _ => PathSample.logNorm_pos _ _ _)
    (cell₁ := fun ω m => ω (.macHolCells i j 0 m)) (cell₂ := fun ω m => ω (.macHolCells i j 1 m))
    (fun m => measurable_pi_apply (DynCoord.macHolCells i j 0 m : DynCoord H R))
    (fun m => measurable_pi_apply (DynCoord.macHolCells i j 1 m : DynCoord H R))
    (fun m => hasLaw_dynCoord_fp (.macHolCells i j 0 m))
    (fun m => hasLaw_dynCoord_fp (.macHolCells i j 1 m))
    (L_cap := L) (R_cap := fun θ m => L θ m * (mean θ m)⁻¹)
    (hL 0).pos (hR 0).pos hcap (fun _ _ => le_rfl)
    (fun m => (hL m).meas) (fun m => (hR m).meas)
    (fun m => ((hL m).comp ENNReal.measurable_ofReal).indep_switch (hi m))
    (fun m => ((hR m).comp ENNReal.measurable_ofReal).indep_switch
      (Set.disjoint_union_left.mpr ⟨hi m, by simp [Ssw]⟩))
    (fun m => (hL m).avg) (fun m => (hR m).avg) hst
  constructor
  · refine (lintegral_mono fun w => ?_).trans h.1
    by_cases ha : w.1 ∈ A
    · rw [Set.indicator_of_mem (show w ∈ Prod.fst ⁻¹' A from ha)]
      simp only [load,Set.indicator_of_mem ha]
      exact le_rfl
    rw [Set.indicator_of_notMem (show w ∈ Prod.fst ⁻¹' A → False from ha)]
    exact zero_le
  refine (measure_mono ?_).trans h.2
  rintro w ⟨ha,hw⟩
  simp only [Set.mem_ofPred_eq,load,Set.indicator_of_mem ha]
  exact hw

/-- Work and start counts include every link regime under the full prior. -/
theorem unified_macHolPaused_inc_and_jump_le (i j : H) {s t : Time} (hst : s ≤ t) :
    let X := fun p : UnifiedSpace H R => PathSample.macHolPaused (extractHyper p.1) (extractDyn p.2) i j
    (∫⁻ p, ENNReal.ofReal (X p t - X p s) ∂unifiedMeasure ≤ ENNReal.ofReal (fpStallLoad * (t-s))) ∧
      unifiedMeasure {p | X p s < X p t} ≤ ENNReal.ofReal (fpStallRate * (t-s)) := by
  let S (m : ℤ) := ({HyperCoord.xiGlobalNet, .xiHostNet i, .xiHostNet j} ∪
      {(.linkMacHolParam i j StallDraw.load m : HyperCoord H R)} : Set (HyperCoord H R))
  have hc := (hs.fractions p.stallCap (by simp [WorldPrior.fractions])).1
  have hm (m) : MomentOn (S m) (fun θ => PathSample.macHolLoad (extractHyper θ) i j m)
      fpStallLoad := ⟨stallLoad_reads i j m,fun _ => mul_nonneg hc.le (sigmoid_pos _).le,
        fpStallLoad_nonneg,stall_load_le i j m⟩
  have h := stall_on (R := R) i j Set.univ MeasurableSet.univ
    (L := fun θ => PathSample.macHolLoad (extractHyper θ) i j)
    (fun _ _ => by rw [Set.indicator_univ]) hm
    (fun _ => by simp [S]) (fun _ => by simp [S]) hst
  simpa only [Set.preimage_univ,Set.indicator_univ,Set.mem_univ,true_and,fpStallRate] using h

section SelectedStalls
open Unisono.Spec.Processes (pairOf)
variable {i j : H} (hij : i ≠ j) (A : Set (HyperSpace H R))

local notation "keys" => ({HyperCoord.xiGlobalNet, HyperCoord.xiHostNet i, HyperCoord.xiHostNet j,
  HyperCoord.xiPairRoute (pairOf i j hij), HyperCoord.pairBaseRttG (pairOf i j hij)} :
  Set (HyperCoord H R))
local notation "score" => A.indicator (fun θ =>
  Real.exp (p.stallLoad.slope * PathSample.xiPairNet (extractHyper θ) i j))
local notation "cost" b:max => p.stallCap * b * Real.exp (p.stallLoad.intercept + p.stallLoad.sd ^ 2 / 2)

/-- Work and starts only on the routes where a stall still matters.
The input moment keeps the route event and network score together.
The switch schedule, load draw and duration draw use separate coordinates. -/
theorem unified_stall_inc_and_jump_on_le (hA : MeasurableSet A) (hr : Reads keys (score))
    {b : ℝ} (hb : 0 ≤ b)
    (hint : ∫⁻ θ, ENNReal.ofReal (score θ) ∂hyperMeasure ≤ ENNReal.ofReal b)
    {s t : Time} (hst : s ≤ t) :
    let X := fun w : UnifiedSpace H R => PathSample.macHolPaused (extractHyper w.1) (extractDyn w.2) i j
    (∫⁻ w, (Prod.fst ⁻¹' A).indicator (fun q => ENNReal.ofReal (X q t - X q s)) w
      ∂unifiedMeasure ≤ ENNReal.ofReal (cost b * (t-s))) ∧
    unifiedMeasure {w | w.1 ∈ A ∧ X w s < X w t} ≤ ENNReal.ofReal
      (cost b * (1 / p.stallDuration.median * Real.exp (p.stallDuration.logSd^2/2)) * (t-s)) := by
  have hc := (hs.fractions p.stallCap (by simp [WorldPrior.fractions])).1.le
  have hy : MomentOn keys (score) b :=
    ⟨hr,fun θ => Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) θ,hb,hint⟩
  let L (θ : HyperSpace H R) (m : ℤ) := score θ * (p.stallCap * Real.exp p.stallLoad.intercept *
    Real.exp (p.stallLoad.sd * θ (.linkMacHolParam i j .load m)))
  have hl (m : ℤ) : MomentOn (keys ∪ {.linkMacHolParam i j .load m})
      (fun θ => L θ m) (cost b) := by
    have h := hy.mulMark (stall_mark i j m .load) (by simp)
      (mul_nonneg hc (Real.exp_pos p.stallLoad.intercept).le) p.stallLoad.sd
    rw [Real.exp_add,show p.stallCap * b * (Real.exp p.stallLoad.intercept *
      Real.exp (p.stallLoad.sd^2/2)) = b * (p.stallCap * Real.exp p.stallLoad.intercept *
      Real.exp (p.stallLoad.sd^2/2)) by ring]
    exact h
  refine stall_on i j A hA (L := L) ?_ hl (fun _ => by simp) (fun _ => by simp) hst
  intro θ m
  by_cases h : θ ∈ A
  · simp only [L,Set.indicator_of_mem h,PathSample.macHolLoad]
    refine (mul_le_mul_of_nonneg_left (sigmoid_le_exp _) hc).trans_eq ?_
    rw [Real.exp_add,Real.exp_add]
    simp only [extractHyper,extractHyperCoord,id_eq]
    ring
  simp only [L,Set.indicator_of_notMem h,zero_mul,le_refl]

end SelectedStalls

end MacStall

section DeviceBias

set_option linter.concreteInstances false
open QueueModulation (Reads)
variable [p : WorldPrior ℝ]

private def biasWork (h : H) (x : Option (Fin R)) (m : ℤ) (θ : HyperSpace H R) : ℝ :=
  p.biasCap * Real.exp (p.biasLoad.intercept + p.biasLoad.slope * θ (.xiHostOs h) +
    p.biasLoad.sd * θ (.devBiasParam x BiasDraw.load m))

private def biasJoint (h : H) (x : Option (Fin R)) (m : ℤ) (a b : ℝ) (θ : HyperSpace H R) : ℝ :=
  p.biasCap * a * Real.exp (p.biasLoad.intercept + p.biasLoad.slope * θ (.xiHostOs h) +
    p.biasLoad.sd * θ (.devBiasParam x BiasDraw.load m) + b * θ (.devBiasParam x BiasDraw.duration m))

theorem biasLoad_reads (dep : Deployment H R) (x : Option (Fin R)) (m : ℤ) :
    Reads {.xiHostOs (PathSample.devHost dep x), .devBiasParam x BiasDraw.load m}
      (fun θ => PathSample.devBiasLoad (extractHyper θ) dep x m) where
  meas := by
    simp only [PathSample.devBiasLoad, PathSample.xiOs, extractHyper, extractHyperCoord, id_eq]
    refine measurable_const.mul (measurable_sigmoid.comp ?_)
    fun_prop
  agree θ θ' eq := by
    simp only [PathSample.devBiasLoad, PathSample.xiOs, extractHyper, extractHyperCoord, id_eq]
    rw [eq _ (Or.inl rfl), eq _ (Or.inr rfl)]

theorem biasMean_reads (x : Option (Fin R)) (m : ℤ) :
    Reads {(HyperCoord.devBiasParam x BiasDraw.duration m : HyperCoord H R)}
      (fun θ => PathSample.devBiasMean (extractHyper θ) x m) where
  meas := by
    simp only [PathSample.devBiasMean, PathSample.logNorm, extractHyper, extractHyperCoord, id_eq]
    fun_prop
  agree θ θ' eq := by
    simp only [PathSample.devBiasMean, extractHyper, extractHyperCoord, id_eq]
    rw [eq _ rfl]

variable [hs : TimingSupport p]

private theorem biasWork_mean (h : H) (x : Option (Fin R)) (m : ℤ) :
    ∫⁻ θ, ENNReal.ofReal (biasWork h x m θ) ∂hyperMeasure ≤ ENNReal.ofReal fpDevBiasLoad := by
  have hc := (hs.fractions p.biasCap (by simp [WorldPrior.fractions])).1
  have hx := Reads.coord (HyperCoord.xiHostOs h : HyperCoord H R)
  have hz := Reads.coord (HyperCoord.devBiasParam x BiasDraw.load m : HyperCoord H R)
  refine (fp_lintegral_const_exp_add hx.meas hz.meas (hx.indep hz (by simp))
    (hasLaw_hyperCoord_fp _) (μ := p.biasLoad.intercept) (b := p.biasLoad.sd) hc.le
    (Real.exp_pos _).le (le_of_eq (lintegral_exp_of_hasLaw_gaussian
      (hasLaw_hyperCoord_fp _) p.biasLoad.slope))).trans_eq (congrArg ENNReal.ofReal ?_)
  unfold fpDevBiasLoad
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

private theorem biasJoint_mean (h : H) (x : Option (Fin R)) (m : ℤ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∫⁻ θ, ENNReal.ofReal (biasJoint h x m a b θ) ∂hyperMeasure ≤ ENNReal.ofReal
      (p.biasCap * a * Real.exp (p.biasLoad.intercept + p.biasLoad.slope^2 / 2 +
        p.biasLoad.sd^2 / 2 + b^2 / 2)) := by
  have hc := (hs.fractions p.biasCap (by simp [WorldPrior.fractions])).1
  have hx := Reads.coord (HyperCoord.xiHostOs h : HyperCoord H R)
  have hz := Reads.coord (HyperCoord.devBiasParam x BiasDraw.load m : HyperCoord H R)
  have hy := Reads.coord (HyperCoord.devBiasParam x BiasDraw.duration m : HyperCoord H R)
  refine (fp_lintegral_const_exp_add2 hx.meas hz.meas hy.meas (hx.indep hz (by simp))
    ((hx.pair hz).indep hy (by simp [Set.disjoint_singleton_right, BiasDraw.load, BiasDraw.duration]))
    (hasLaw_hyperCoord_fp _) (hasLaw_hyperCoord_fp _) (μ := p.biasLoad.intercept)
    (b₁ := p.biasLoad.sd) (b₂ := b) (mul_pos hc ha).le (Real.exp_pos _).le
    (le_of_eq (lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp _) p.biasLoad.slope))).trans_eq
    (congrArg ENNReal.ofReal ?_)
  rw [mul_assoc (p.biasCap * a), ← Real.exp_add]
  congr 2
  ring

theorem biasLoad_le (dep : Deployment H R) (x : Option (Fin R)) (m : ℤ) :
    ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (PathSample.devBiasLoad (extractHyper θ) dep x m)
      ∂hyperMeasure ≤ ENNReal.ofReal fpDevBiasLoad := by
  have hc := (hs.fractions p.biasCap (by simp [WorldPrior.fractions])).1
  exact (lintegral_mono fun _ => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (sigmoid_le_exp _) hc.le)).trans
    (biasWork_mean (PathSample.devHost dep x) x m)

/-- A short duration raises the arrival rate for the same load. -/
theorem biasRate_le (dep : Deployment H R) (x : Option (Fin R)) (m : ℤ) :
    ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (PathSample.devBiasLoad (extractHyper θ) dep x m *
      (PathSample.devBiasMean (extractHyper θ) x m)⁻¹) ∂hyperMeasure ≤ ENNReal.ofReal fpDevBiasRate := by
  have hc := (hs.fractions p.biasCap (by simp [WorldPrior.fractions])).1
  have hd : 0 < p.biasDuration.median := hs.positive _ (by simp [WorldPrior.positiveInputs])
  let h := PathSample.devHost dep x
  have hj := biasJoint_mean h x m (inv_pos.mpr hd) (-p.biasDuration.logSd)
  rw [neg_sq, ← one_div] at hj
  refine le_trans (lintegral_mono fun θ => ENNReal.ofReal_le_ofReal ?_) hj
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sigmoid_le_exp _) hc.le)
    (inv_nonneg.mpr (PathSample.logNorm_pos _ _ _).le)).trans_eq ?_
  have h1 := fp_exp_mul_logNorm_inv (c := p.biasCap) (μ₁ := p.biasLoad.intercept)
    (a₁ := p.biasLoad.slope) (a₂ := 0) (b₁ := p.biasLoad.sd) (b₂ := p.biasDuration.logSd)
    (X := θ (.xiHostOs h)) (g₁ := θ (.devBiasParam x BiasDraw.load m))
    (g₂ := θ (.devBiasParam x BiasDraw.duration m)) hd
  simp only [zero_mul, add_zero, sub_zero] at h1
  rw [one_div]
  exact h1

/-- The duration draw is independent of the host score and the load draw.
This bound is for their product in a regime, before any window selection. -/
theorem biasLoadDuration_le (dep : Deployment H R) (x : Option (Fin R)) (m : ℤ) :
    ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (PathSample.devBiasLoad (extractHyper θ) dep x m *
      PathSample.devBiasMean (extractHyper θ) x m) ∂hyperMeasure ≤ ENNReal.ofReal biasLoadDuration := by
  have hd : 0 < p.biasDuration.median := hs.positive _ (by simp [WorldPrior.positiveInputs])
  have hc := (hs.fractions p.biasCap (by simp [WorldPrior.fractions])).1
  refine le_trans (lintegral_mono fun θ => ENNReal.ofReal_le_ofReal ?_)
    (biasJoint_mean (PathSample.devHost dep x) x m hd p.biasDuration.logSd)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sigmoid_le_exp _) hc.le)
    (PathSample.logNorm_pos _ _ _).le).trans_eq ?_
  unfold biasJoint PathSample.logNorm
  simp only [PathSample.xiOs, extractHyper, extractHyperCoord, id_eq]
  rw [Real.exp_add (Real.log _), Real.exp_log hd, Real.exp_add _ (p.biasDuration.logSd * _)]
  ring

/-- **Full-prior `devBiasEp` increment & jump-rate bounds** over `unifiedMeasure`. -/
theorem unified_devBiasEp_inc_and_jump_le (dep : Deployment H R) (x : Option (Fin R))
    {s t : Time} (hst : s ≤ t) :
    (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal
        (PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep x t
          - PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep x s) ∂unifiedMeasure
      ≤ ENNReal.ofReal (fpDevBiasLoad * (t - s)))
    ∧ (unifiedMeasure {p : UnifiedSpace H R |
        PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep x s
          < PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep x t}
      ≤ ENNReal.ofReal (fpDevBiasRate * (t - s))) := by
  set h := PathSample.devHost dep x
  let Ssw : Set (HyperCoord H R) := {.swHostCells h, .swHostRateG h}
  have hc := (hs.fractions p.biasCap (by simp [WorldPrior.fractions])).1
  let load := fun θ : HyperSpace H R => PathSample.devBiasLoad (extractHyper θ) dep x
  let mean := fun θ : HyperSpace H R => PathSample.devBiasMean (extractHyper θ) x
  have rateReads (m : ℤ) := ((biasLoad_reads dep x m).pair (biasMean_reads x m)).comp
    (measurable_fst.mul measurable_snd.inv)
  exact fp_symmPhase_inc_and_jump_le (Ssw := Ssw)
    (sw := fun θ => (extractHyper θ) (.swHostCells h))
    (lamSw := fun θ => PathSample.hostSwRate (extractHyper θ) h)
    (sw' := fun v => pausedPath (v ⟨.swHostCells h, Or.inl rfl⟩))
    (lamSw' := fun v => PathSample.logNorm (Real.log p.hostSwitchRate.median) p.hostSwitchRate.logSd
      (v ⟨.swHostRateG h, Or.inr rfl⟩))
    (fun _ => rfl) (fun _ => rfl) (fun _ => pausedPath_zero _)
    (fun u => (measurable_pausedPath u).comp (measurable_pi_apply _))
    (fun _ _ => pausedPath_rightContinuous _ _) (fun _ => pausedPath_monotone _)
    (by unfold PathSample.logNorm; fun_prop) (fun _ => (PathSample.logNorm_pos _ _ _).le)
    (load := load) (mean := mean)
    (fun m => (biasLoad_reads dep x m).meas)
    (fun _ _ => mul_nonneg hc.le (sigmoid_pos _).le)
    (fun m => (biasMean_reads x m).meas)
    (fun _ _ => PathSample.logNorm_pos _ _ _)
    (cell₁ := fun ω m => ω (.devBiasCells x 0 m)) (cell₂ := fun ω m => ω (.devBiasCells x 1 m))
    (fun m => measurable_pi_apply (DynCoord.devBiasCells x 0 m : DynCoord H R))
    (fun m => measurable_pi_apply (DynCoord.devBiasCells x 1 m : DynCoord H R))
    (fun m => hasLaw_dynCoord_fp (.devBiasCells x 0 m))
    (fun m => hasLaw_dynCoord_fp (.devBiasCells x 1 m))
    (L_cap := load) (R_cap := fun θ m => load θ m * (mean θ m)⁻¹)
    fpDevBiasLoad_nonneg fpDevBiasRate_nonneg (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    (fun m => (biasLoad_reads dep x m).meas) (fun m => (rateReads m).meas)
    (fun m => ((biasLoad_reads dep x m).comp ENNReal.measurable_ofReal).indep_switch (by simp [Ssw]))
    (fun m => ((rateReads m).comp ENNReal.measurable_ofReal).indep_switch (by simp [Ssw]))
    (biasLoad_le dep x) (biasRate_le dep x) hst

end DeviceBias

/-- Coordinate predicate of host `h`'s pause hyperparameters (strictly disjoint from
`swHostCells h`, `swHostRateG h`, and all link/TX/RX-jitter coordinates!). -/
def isHostPauseHyperCoord (h : H) : HyperCoord H R → Prop
  | .xiHostOs h' => h' = h
  | .hostRegimeParam h' idx _ => h' = h ∧ idx.val ≤ HostDraw.pauseMix.val
  | .hostModGP h' idx => h' = h ∧ idx = HostGP.pause
  | .hostModTimeG h' idx => h' = h ∧ idx = HostGP.pause
  | _ => False

/-- Coordinate predicate of host `h`'s pause Cox cells. -/
def isHostPauseDynCoord (h : H) : DynCoord H R → Prop
  | .hostPauseCells h' _ _ => h' = h
  | _ => False

end FullPriorSevenCox

end Unisono.Solutions.Adaptive.Unified
