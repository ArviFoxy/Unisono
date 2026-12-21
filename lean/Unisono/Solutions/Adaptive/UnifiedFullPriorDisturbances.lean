-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Solutions.Adaptive.UnifiedQueueModulation
public import Unisono.Solutions.Adaptive.UnifiedTransportLaws
public import Unisono.Spec.Models.ProofPriorReal
public import Unisono.Spec.Models.UnifiedWorldKernelBridge
public import Unisono.Solutions.Adaptive.UnifiedBoundKernel

open scoped Unisono.Spec.ProofPrior

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.Processes (Cells cellsLaw pausedPath pausedPath_zero pausedPath_monotone pausedPath_rightContinuous measurable_pausedPath)
open Unisono.Spec.Streaming (continuous_tanh)
open Unisono.Solutions.Adaptive

variable {H : Type} {R : ℕ}

section ConstantsAndHelpers


open Unisono.Solutions.Adaptive.UnifiedBoundKernel (queueMoments networkVariance)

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
variable [p : WorldPrior ℝ] [hs : TimingSupport p]

def fpHostPausedLoad : ℝ := (queueMoments p.hostLoadCap 1 1 p.osLoad p.osPause).1
def fpHostPausedRate : ℝ := (queueMoments p.hostLoadCap 1 1 p.osLoad p.osPause).2

theorem fpHostPaused_pos : 0 < fpHostPausedLoad ∧ 0 < fpHostPausedRate :=
  queueMoments_pos (d := p.osPause) 1 p.osLoad
    (hs.fractions p.hostLoadCap (by simp [WorldPrior.fractions])).1 (k := 1) (by norm_num)
    (hs.positive _ (by simp [WorldPrior.positiveInputs]))
    (hs.positive _ (by simp [WorldPrior.positiveInputs]))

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

/-- Exact full-prior load cap for `macHolPaused` (`≈ 0.00030`). -/
def fpMacHolLoad : ℝ :=
  (1 / 2) * Real.exp (-12 + (3 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2)

/-- Exact full-prior jump-rate cap for `macHolPaused` (`≈ 0.072 / s`). -/
def fpMacHolRate : ℝ :=
  (1 / 2) * 200 * Real.exp (-12 + (3 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2 + (3 / 5 : ℝ) ^ 2 / 2)

/-- Exact full-prior load cap for `devBiasEp` (`≈ 0.000014`). -/
def fpDevBiasLoad : ℝ :=
  (1 / 4) * Real.exp (-11 + (3 / 2 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2)

/-- Exact full-prior jump-rate cap for `devBiasEp` (`≈ 0.000008 / s`). -/
def fpDevBiasRate : ℝ :=
  (1 / 4) * (1 / 2)
    * Real.exp (-11 + (3 / 2 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2 + (1 / 2 : ℝ) ^ 2 / 2)

/-- Exact full-prior independent drop probability cap (`≈ 0.00251`). -/
def fpDropProbCap : ℝ :=
  2 * Real.exp (-23 / 2 + (3 : ℝ) ^ 2 / 2 + (4 / 5 : ℝ) ^ 2 / 2)

/-- Exact full-prior storm-free MAC retry-exhaustion probability cap (`≈ 0.01001`). -/
def fpMacExhaustCap : ℝ :=
  (3 / 5 : ℝ) ^ 5 * (256 / 3125) * 2
    * Real.exp (-16 / 5 + 5 / 6 + (2 : ℝ) ^ 2 / 2 + (1 / 2 : ℝ) ^ 2 / 2)

set_option linter.concreteInstances false in
/-- Population mean of the independent target-switch intensity, per second. -/
def fpTargetSwRateMean [population : WorldPrior ℝ] : ℝ :=
  Real.exp (Real.log population.targetSwitchRate.median + population.targetSwitchRate.logSd ^ 2 / 2)

theorem fpMacHolLoad_nonneg : 0 ≤ fpMacHolLoad := by unfold fpMacHolLoad; positivity
theorem fpMacHolRate_nonneg : 0 ≤ fpMacHolRate := by unfold fpMacHolRate; positivity
theorem fpDevBiasLoad_nonneg : 0 ≤ fpDevBiasLoad := by unfold fpDevBiasLoad; positivity
theorem fpDevBiasRate_nonneg : 0 ≤ fpDevBiasRate := by unfold fpDevBiasRate; positivity
theorem fpDropProbCap_nonneg : 0 ≤ fpDropProbCap := by unfold fpDropProbCap; positivity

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

/-- Helper: two-phase rate sum `w * load / μ + (1 - w) * load / μ = load / μ` bounded by
`load * (m₁⁻¹ + m₂⁻¹)`. -/
private theorem twoPhase_rate_sum_le {load w m₁ m₂ : ℝ} (hld : 0 ≤ load) (hw0 : 0 < w)
    (hw1 : w < 1) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    let μ := w * m₁ + (1 - w) * m₂
    w * load / μ + (1 - w) * load / μ ≤ load * m₁⁻¹ + load * m₂⁻¹ := by
  intro μ
  have hμ : 0 < μ := by dsimp only [μ]; nlinarith
  have hsum : w * load / μ + (1 - w) * load / μ = load * μ⁻¹ := by
    field_simp [hμ.ne']; ring
  rw [hsum, ← mul_add]
  exact mul_le_mul_of_nonneg_left (inv_convex_comb_le hw0 hw1 hm₁ hm₂) hld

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
open Unisono.Solutions.Adaptive.UnifiedBoundKernel (queueMoments networkVariance)
open QueueModulation (ratio ratio_mem factor Envelope Reads Driver modulated)

set_option linter.concreteInstances false
variable [p : WorldPrior ℝ]

private def Covers (T : Set (HyperCoord H R))
    (load : HyperSpace H R → Time → ℝ) (m₁ m₂ : HyperSpace H R → ℝ)
    (bound : ℝ × ℝ) : Prop :=
  ∃ C : HyperSpace H R → Time → ℝ, (∀ θ u, load θ u ≤ C θ u) ∧
    Envelope T C (ratio * bound.1) ∧
    Envelope T (fun θ u => C θ u * ((m₁ θ)⁻¹ + (m₂ θ)⁻¹)) (ratio * bound.2)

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

private theorem variance_real : (networkVariance : ℝ) = scoreVariance := by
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
  moment a := by rw [lintegral_exp_network, variance_real, one_mul]

private theorem pair_score (i j : H) :
    Score {.xiGlobalNet, .xiHostNet i, .xiHostNet j}
      (fun θ : HyperSpace H R => PathSample.xiPairNet (extractHyper θ) i j) 2 networkVariance where
  meas := (net_score i).meas.max (net_score j).meas
  agree θ θ' eq := by
    unfold PathSample.xiPairNet PathSample.xiNet extractHyper extractHyperCoord
    dsimp only
    rw [eq .xiGlobalNet (by simp), eq (.xiHostNet i) (by simp), eq (.xiHostNet j) (by simp)]
  positive := by norm_num
  moment a := by rw [variance_real]; exact lintegral_exp_network_max_le i j a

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
    {load : HyperSpace H R → Time → ℝ}
    (hld : ∀ θ u, load θ u ≤ c * Real.exp ((l.intercept + l.slope * X θ + l.sd * Z θ)
      + sigmoid (p.loadModulationWidth * Y θ) * Real.tanh (G θ u))) :
    Covers T load (fun θ => duration d d.first (X θ) (Z₁ θ))
      (fun θ => duration d d.second (X θ) (Z₂ θ)) (queueMoments c k v l d) := by
  let L θ := peakWork c l (X θ) (Z θ)
  let J θ := (duration d d.first (X θ) (Z₁ θ))⁻¹ + (duration d d.second (X θ) (Z₂ θ))⁻¹
  have hL : Reads (S ∪ U) L :=
    (hx.pair hz.toReads).comp (v := fun q => peakWork c l q.1 q.2)
      (by unfold peakWork; fun_prop)
  have hJ : Reads ((S ∪ U) ∪ (A ∪ B)) (fun θ => L θ * J θ) :=
    ((hx.pair hz.toReads).pair (h₁.pair h₂.toReads)).comp
      (v := fun q => peakWork c l q.1.1 q.1.2 * ((duration d d.first q.1.1 q.2.1)⁻¹ +
        (duration d d.second q.1.1 q.2.2)⁻¹)) (by unfold peakWork duration PathSample.logNorm; fun_prop)
  refine ⟨fun θ u => factor (Y θ) (G θ u) * L θ, ?_, ?_, ?_⟩
  · intro θ u
    refine (hld θ u).trans_eq ?_
    dsimp only [factor, L, peakWork]
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  · exact modulated hy.toReads hy.law hg hL ha (Set.disjoint_union_right.mp hb).1
      (ht.mono_left (Set.union_subset_union_right _ Set.subset_union_left))
      (work_mean l d hc hx hz hi)
  · change Envelope T (fun θ u => factor (Y θ) (G θ u) * L θ * J θ) _
    simp_rw [mul_assoc]
    exact modulated hy.toReads hy.law hg hJ ha hb ht
      (rate_mean l d hc hd₁ hd₂ hx hz h₁ h₂ hi hj)

/-- Generic two-phase `switchedCox` full-prior increment & jump-rate wrapper. -/
private theorem fp_twoPhase_inc_and_jump_le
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
    (caps : ∀ m, Covers Ssw (fun θ => load θ m) (fun θ => mean₁ θ m)
      (fun θ => mean₂ θ m) (E_load, E_rate))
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
    (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (X p t - X p s) ∂unifiedMeasure
        ≤ ENNReal.ofReal (ratio * E_load * (t - s)))
      ∧ (unifiedMeasure {p : UnifiedSpace H R | X p s < X p t}
          ≤ ENNReal.ofReal (ratio * E_rate * (t - s))) := by
  intro r₁ r₂ X
  choose C hc hw hj using caps
  have hμ_pos : ∀ θ m, 0 < w θ m * mean₁ θ m + (1 - w θ m) * mean₂ θ m := fun θ m =>
    add_pos (mul_pos (hw_0 θ m) (hm₁_pos θ m)) (mul_pos (sub_pos.mpr (hw_1 θ m)) (hm₂_pos θ m))
  exact switchedCox_unified_inc_and_jump_le hsw_eq hlam_eq hsw_0 hsw_m hsw_rc hsw_mono hlam_m
    hlam_nn (rate₁ := r₁) (rate₂ := r₂) (mean₁ := mean₁) (mean₂ := mean₂)
    (M₁ := fun θ m => w θ m / (w θ m * mean₁ θ m + (1 - w θ m) * mean₂ θ m))
    (M₂ := fun θ m => (1 - w θ m) / (w θ m * mean₁ θ m + (1 - w θ m) * mean₂ θ m))
    (fun θ m => (continuous_const.mul (hld_cont θ m)).div_const _)
    (fun θ m => (continuous_const.mul (hld_cont θ m)).div_const _)
    (fun θ m u => div_nonneg (mul_nonneg (hw_0 θ m).le (hld_nn θ m u)) (hμ_pos θ m).le)
    (fun θ m u => div_nonneg (mul_nonneg (sub_nonneg.mpr (hw_1 θ m).le) (hld_nn θ m u))
      (hμ_pos θ m).le)
    (fun θ m u => div_le_div_of_nonneg_right
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hld_le1 θ m u) (hw_0 θ m).le)
      (hμ_pos θ m).le)
    (fun θ m u => div_le_div_of_nonneg_right
      (by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (hld_le1 θ m u) (sub_nonneg.mpr (hw_1 θ m).le))
      (hμ_pos θ m).le)
    (fun θ m => (hm₁_pos θ m).le) (fun θ m => (hm₂_pos θ m).le)
    (fun m => (((hw_m m).comp measurable_fst).mul (hld_m m)).div
      ((((hw_m m).comp measurable_fst).mul ((hm₁_m m).comp measurable_fst)).add
        ((measurable_const.sub ((hw_m m).comp measurable_fst)).mul
          ((hm₂_m m).comp measurable_fst))))
    (fun m => ((measurable_const.sub ((hw_m m).comp measurable_fst)).mul (hld_m m)).div
      ((((hw_m m).comp measurable_fst).mul ((hm₁_m m).comp measurable_fst)).add
        ((measurable_const.sub ((hw_m m).comp measurable_fst)).mul
          ((hm₂_m m).comp measurable_fst))))
    hm₁_m hm₂_m hcell₁_m hcell₂_m hlaw₁ hlaw₂
    (L_cap := fun θ m u => C m θ u)
    (R_cap := fun θ m u => C m θ u * ((mean₁ θ m)⁻¹ + (mean₂ θ m)⁻¹))
    (mul_nonneg ratio_mem.1.le hEl) (mul_nonneg ratio_mem.1.le hEr)
    (fun θ m u => by
      dsimp only [r₁, r₂]
      rw [twoPhase_load_identity (hw_0 θ m) (hw_1 θ m) (hm₁_pos θ m) (hm₂_pos θ m)]
      exact hc m θ u)
    (fun θ m u => by
      dsimp only [r₁, r₂]
      refine (twoPhase_rate_sum_le (hld_nn θ m u) (hw_0 θ m) (hw_1 θ m)
        (hm₁_pos θ m) (hm₂_pos θ m)).trans ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_right (hc m θ u) (add_nonneg
        (inv_nonneg.mpr (hm₁_pos θ m).le) (inv_nonneg.mpr (hm₂_pos θ m).le)))
    (fun m => (hw m).joint) (fun m => (hj m).joint)
    (fun m => (hw m).switches) (fun m => (hj m).switches)
    (fun m => (hw m).mean) (fun m => (hj m).mean) hst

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

omit p in
private theorem measurable_load {Ω : Type} [MeasurableSpace Ω] {a : Ω → Fin 2 → ℝ}
    (k : Fin 2) (h : ∀ i, Measurable fun x => a x i) :
    Measurable fun x => softmaxLoad (a x) k := by
  unfold softmaxLoad
  simp only [Fin.sum_univ_two]
  exact (h k).exp.div (measurable_const.add ((h 0).exp.add (h 1).exp))

private theorem host_load_measurable (h : H) (m : ℤ) (k : Fin 2) :
    Measurable fun x : HyperSpace H R × Time =>
      PathSample.hostBlockLoad (extractHyper x.1) h m x.2 k := by
  have hz (i) : Measurable fun x : HyperSpace H R × Time => x.1 (.hostRegimeParam h i m) :=
    (measurable_pi_apply (HyperCoord.hostRegimeParam h i m : HyperCoord H R)).comp measurable_fst
  have hg (i) := continuous_tanh.measurable.comp (host_driver (R := R) h i).joint
  unfold PathSample.hostBlockLoad
  refine measurable_const.mul (measurable_load k ?_)
  intro i
  fin_cases i
  · have hx : Measurable fun x : HyperSpace H R × Time => x.1 (.xiHostOs h) :=
      (measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R)).comp measurable_fst
    exact ((measurable_const.add (measurable_const.mul hx)).add
      (measurable_const.mul (hz HostDraw.pauseLoad))).add
      ((measurable_sigmoid.comp (measurable_const.mul (hz HostDraw.pauseModulation))).mul
        (hg HostGP.pause))
  · have hx : Measurable fun x : HyperSpace H R × Time => PathSample.xiNet (extractHyper x.1) h :=
      (net_score h).meas.comp measurable_fst
    exact ((measurable_const.add (measurable_const.mul hx)).add
      (measurable_const.mul (hz HostDraw.stormLoad))).add
      ((measurable_sigmoid.comp (measurable_const.mul (hz HostDraw.stormModulation))).mul
        (hg HostGP.storm))

private theorem link_load_measurable (i j : H) (m : ℤ) (k : Fin 2) :
    Measurable fun x : HyperSpace H R × Time =>
      PathSample.linkBlockLoad (extractHyper x.1) i j m x.2 k := by
  have hz (d) : Measurable fun x : HyperSpace H R × Time => x.1 (.linkRegimeParam i j d m) :=
    (measurable_pi_apply (HyperCoord.linkRegimeParam i j d m : HyperCoord H R)).comp measurable_fst
  have hg (d) := continuous_tanh.measurable.comp (link_driver (R := R) i j d).joint
  have hx : Measurable fun x : HyperSpace H R × Time =>
      PathSample.xiPairNet (extractHyper x.1) i j := (pair_score i j).meas.comp measurable_fst
  unfold PathSample.linkBlockLoad
  refine measurable_const.mul (measurable_load k ?_)
  intro d
  fin_cases d
  · exact ((measurable_const.add (measurable_const.mul hx)).add
      (measurable_const.mul (hz LinkDraw.pauseLoad))).add
      ((measurable_sigmoid.comp (measurable_const.mul (hz LinkDraw.pauseModulation))).mul
        (hg LinkGP.pause))
  · exact ((measurable_const.add (measurable_const.mul hx)).add
      (measurable_const.mul (hz LinkDraw.outageLoad))).add
      ((measurable_sigmoid.comp (measurable_const.mul (hz LinkDraw.outageModulation))).mul
        (hg LinkGP.outage))

/-- Continuity of `hostBlockLoad` on `HyperSpace H R`. -/
private theorem fp_continuous_hostBlockLoad (θ : HyperSpace H R) (h : H) (m : ℤ) (k : Fin 2) :
    Continuous fun t => PathSample.hostBlockLoad (extractHyper θ) h m t k := by
  have hgp : ∀ idx : HostGP, Continuous (PathSample.hostGP (extractHyper θ) h idx) := fun idx => by
    unfold PathSample.hostGP extractHyper extractHyperCoord; dsimp only
    exact (continuous_stationaryPath 1 1 _).comp (continuous_id.div_const _)
  unfold PathSample.hostBlockLoad
  refine continuous_const.mul (continuous_softmaxLoad_fin2 ?_ k)
  intro l; fin_cases l
  · dsimp only
    exact continuous_const.add (continuous_const.mul (continuous_tanh.comp (hgp 0)))
  · dsimp only
    exact continuous_const.add (continuous_const.mul (continuous_tanh.comp (hgp 1)))

/-- Continuity of `linkBlockLoad` on `HyperSpace H R`. -/
private theorem fp_continuous_linkBlockLoad (θ : HyperSpace H R) (i j : H) (m : ℤ) (k : Fin 2) :
    Continuous fun t => PathSample.linkBlockLoad (extractHyper θ) i j m t k := by
  have hgp : ∀ idx : LinkGP, Continuous (PathSample.linkGP (extractHyper θ) i j idx) := fun idx => by
    unfold PathSample.linkGP extractHyper extractHyperCoord; dsimp only
    exact (continuous_stationaryPath 1 1 _).comp (continuous_id.div_const _)
  unfold PathSample.linkBlockLoad
  refine continuous_const.mul (continuous_softmaxLoad_fin2 ?_ k)
  intro l; fin_cases l
  · dsimp only
    exact continuous_const.add (continuous_const.mul (continuous_tanh.comp (hgp 0)))
  · dsimp only
    exact continuous_const.add (continuous_const.mul (continuous_tanh.comp (hgp 1)))


variable [hs : TimingSupport p]

omit p in
private theorem os_score (h : H) :
    Score {.xiHostOs h} (fun θ : HyperSpace H R => θ (.xiHostOs h)) 1 1 :=
  (Mark.mk (Reads.coord _) (hasLaw_hyperCoord_fp _)).score

omit p in
private theorem channel_score :
    Score {.xiChannel} (fun θ : HyperSpace H R => θ .xiChannel) 1 1 :=
  (Mark.mk (Reads.coord _) (hasLaw_hyperCoord_fp _)).score

theorem unified_hostPaused_inc_and_jump_le_modulated (h : H) {s t : Time} (hst : s ≤ t) :
    (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal
        (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h t
          - PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h s) ∂unifiedMeasure
      ≤ ENNReal.ofReal (ratio * fpHostPausedLoad * (t - s)))
    ∧ (unifiedMeasure {p : UnifiedSpace H R |
        PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h s
          < PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h t}
      ≤ ENNReal.ofReal (ratio * fpHostPausedRate * (t - s))) := by
  let Ssw : Set (HyperCoord H R) := {.swHostCells h, .swHostRateG h}
  have hc := hs.fractions p.hostLoadCap (by simp [WorldPrior.fractions])
  refine fp_twoPhase_inc_and_jump_le (Ssw := Ssw)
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
    (fun θ m => fp_continuous_hostBlockLoad θ h m 0)
    (fun m => host_load_measurable h m 0)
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
    fpHostPausedLoad_nonneg fpHostPausedRate_nonneg ?_ hst
  intro m
  refine covers_queue p.osLoad p.osPause hc.1.le
    (hs.positive _ (by simp [WorldPrior.positiveInputs]))
    (hs.positive _ (by simp [WorldPrior.positiveInputs]))
    (os_score h) (host_mark h m .pauseLoad)
    (host_mark h m .pauseFirst) (host_mark h m .pauseSecond)
    (host_mark h m .pauseModulation) (host_driver h .pause)
    (by simp) (by simp; decide)
    (by simp) (by simp; decide)
    (by simp [Ssw]) ?_
  intro θ u
  exact mul_le_mul_of_nonneg_left (softmaxLoad_le_exp _ 0) hc.1.le

theorem unified_mediumStorm_inc_and_jump_le_modulated (h : H) {s t : Time} (hst : s ≤ t) :
    (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal
        (PathSample.mediumStorm (extractHyper p.1) (extractDyn p.2) h t
          - PathSample.mediumStorm (extractHyper p.1) (extractDyn p.2) h s) ∂unifiedMeasure
      ≤ ENNReal.ofReal (ratio * fpMediumStormLoad * (t - s)))
    ∧ (unifiedMeasure {p : UnifiedSpace H R |
        PathSample.mediumStorm (extractHyper p.1) (extractDyn p.2) h s
          < PathSample.mediumStorm (extractHyper p.1) (extractDyn p.2) h t}
      ≤ ENNReal.ofReal (ratio * fpMediumStormRate * (t - s))) := by
  let Ssw : Set (HyperCoord H R) := {.swHostCells h, .swHostRateG h}
  have hc := hs.fractions p.hostLoadCap (by simp [WorldPrior.fractions])
  refine fp_twoPhase_inc_and_jump_le (Ssw := Ssw)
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
    (fun θ m => fp_continuous_hostBlockLoad θ h m 1)
    (fun m => host_load_measurable h m 1)
    (fun _ _ _ => mul_nonneg hc.1.le (softmaxLoad_pos _ 1).le)
    (fun _ _ _ => (mul_le_of_le_one_left (softmaxLoad_pos _ 1).le hc.2.le).trans (softmaxLoad_lt_one _ 1).le)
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
    fpMediumStormLoad_nonneg fpMediumStormRate_nonneg ?_ hst
  intro m
  refine covers_queue p.mediumLoad p.mediumStorm hc.1.le
    (hs.positive _ (by simp [WorldPrior.positiveInputs]))
    (hs.positive _ (by simp [WorldPrior.positiveInputs]))
    (net_score h) (host_mark h m .stormLoad)
    (host_mark h m .stormFirst) (host_mark h m .stormSecond)
    (host_mark h m .stormModulation) (host_driver h .storm)
    (by simp) (by simp; decide)
    (by simp) (by simp; decide)
    (by simp [Ssw]) ?_
  intro θ u
  exact mul_le_mul_of_nonneg_left (softmaxLoad_le_exp _ 1) hc.1.le

theorem unified_linkPaused_inc_and_jump_le_modulated (i j : H) {s t : Time} (hst : s ≤ t) :
    (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal
        (PathSample.linkPaused (extractHyper p.1) (extractDyn p.2) i j t
          - PathSample.linkPaused (extractHyper p.1) (extractDyn p.2) i j s) ∂unifiedMeasure
      ≤ ENNReal.ofReal (ratio * fpLinkPausedLoad * (t - s)))
    ∧ (unifiedMeasure {p : UnifiedSpace H R |
        PathSample.linkPaused (extractHyper p.1) (extractDyn p.2) i j s
          < PathSample.linkPaused (extractHyper p.1) (extractDyn p.2) i j t}
      ≤ ENNReal.ofReal (ratio * fpLinkPausedRate * (t - s))) := by
  let Ssw : Set (HyperCoord H R) := {.swLinkCells i j, .swLinkRateG i j}
  have hc := hs.fractions p.linkLoadCap (by simp [WorldPrior.fractions])
  refine fp_twoPhase_inc_and_jump_le (Ssw := Ssw)
    (sw := fun θ => (extractHyper θ) (.swLinkCells i j))
    (lamSw := fun θ => PathSample.linkSwRate (extractHyper θ) i j)
    (sw' := fun v => pausedPath (v ⟨.swLinkCells i j, Or.inl rfl⟩))
    (lamSw' := fun v => PathSample.logNorm (Real.log p.linkSwitchRate.median) p.linkSwitchRate.logSd
      (v ⟨.swLinkRateG i j, Or.inr rfl⟩))
    (fun _ => rfl) (fun _ => rfl) (fun _ => pausedPath_zero _)
    (fun u => (measurable_pausedPath u).comp (measurable_pi_apply _))
    (fun _ _ => pausedPath_rightContinuous _ _) (fun _ => pausedPath_monotone _)
    (by unfold PathSample.logNorm; fun_prop) (fun _ => (PathSample.logNorm_pos _ _ _).le)
    (load := fun θ m u => PathSample.linkBlockLoad (extractHyper θ) i j m u 0)
    (w := fun θ m => PathSample.linkPauseWeight (extractHyper θ) i j m)
    (mean₁ := fun θ m => PathSample.linkPauseMean₁ (extractHyper θ) i j m)
    (mean₂ := fun θ m => PathSample.linkPauseMean₂ (extractHyper θ) i j m)
    (fun θ m => fp_continuous_linkBlockLoad θ i j m 0)
    (fun m => link_load_measurable i j m 0)
    (fun _ _ _ => mul_nonneg hc.1.le (softmaxLoad_pos _ 0).le)
    (fun _ _ _ => (mul_le_of_le_one_left (softmaxLoad_pos _ 0).le hc.2.le).trans (softmaxLoad_lt_one _ 0).le)
    (fun m => by
      unfold PathSample.linkPauseWeight extractHyper extractHyperCoord; dsimp only
      exact measurable_sigmoid.comp (measurable_const.add (measurable_const.mul
        (measurable_pi_apply (HyperCoord.linkRegimeParam i j LinkDraw.pauseMix m : HyperCoord H R)))))
    (fun _ _ => sigmoid_pos _) (fun _ _ => sigmoid_lt_one _)
    (fun m => by
      unfold PathSample.linkPauseMean₁ PathSample.logNorm extractHyper extractHyperCoord
      have := (pair_score (R := R) i j).meas; dsimp only; fun_prop)
    (fun m => by
      unfold PathSample.linkPauseMean₂ PathSample.logNorm extractHyper extractHyperCoord
      have := (pair_score (R := R) i j).meas; dsimp only; fun_prop)
    (fun _ _ => PathSample.logNorm_pos _ _ _) (fun _ _ => PathSample.logNorm_pos _ _ _)
    (cell₁ := fun ω m => ω (.linkPauseCells i j 0 m))
    (cell₂ := fun ω m => ω (.linkPauseCells i j 1 m))
    (fun m => measurable_pi_apply (DynCoord.linkPauseCells i j 0 m : DynCoord H R))
    (fun m => measurable_pi_apply (DynCoord.linkPauseCells i j 1 m : DynCoord H R))
    (fun m => hasLaw_dynCoord_fp (.linkPauseCells i j 0 m))
    (fun m => hasLaw_dynCoord_fp (.linkPauseCells i j 1 m))
    fpLinkPausedLoad_nonneg fpLinkPausedRate_nonneg ?_ hst
  intro m
  refine covers_queue p.linkLoad p.linkPause hc.1.le
    (hs.positive _ (by simp [WorldPrior.positiveInputs]))
    (hs.positive _ (by simp [WorldPrior.positiveInputs]))
    (pair_score i j) (link_mark i j m .pauseLoad)
    (link_mark i j m .pauseFirst) (link_mark i j m .pauseSecond)
    (link_mark i j m .pauseModulation) (link_driver i j .pause)
    (by simp) (by simp; decide)
    (by simp) (by simp; decide)
    (by simp [Ssw]) ?_
  intro θ u
  exact mul_le_mul_of_nonneg_left (softmaxLoad_le_exp _ 0) hc.1.le

theorem unified_outage_inc_and_jump_le_modulated (i j : H) {s t : Time} (hst : s ≤ t) :
    (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal
        (PathSample.outage (extractHyper p.1) (extractDyn p.2) i j t
          - PathSample.outage (extractHyper p.1) (extractDyn p.2) i j s) ∂unifiedMeasure
      ≤ ENNReal.ofReal (ratio * fpOutageLoad * (t - s)))
    ∧ (unifiedMeasure {p : UnifiedSpace H R |
        PathSample.outage (extractHyper p.1) (extractDyn p.2) i j s
          < PathSample.outage (extractHyper p.1) (extractDyn p.2) i j t}
      ≤ ENNReal.ofReal (ratio * fpOutageRate * (t - s))) := by
  let Ssw : Set (HyperCoord H R) := {.swLinkCells i j, .swLinkRateG i j}
  have hc := hs.fractions p.linkLoadCap (by simp [WorldPrior.fractions])
  refine fp_twoPhase_inc_and_jump_le (Ssw := Ssw)
    (sw := fun θ => (extractHyper θ) (.swLinkCells i j))
    (lamSw := fun θ => PathSample.linkSwRate (extractHyper θ) i j)
    (sw' := fun v => pausedPath (v ⟨.swLinkCells i j, Or.inl rfl⟩))
    (lamSw' := fun v => PathSample.logNorm (Real.log p.linkSwitchRate.median) p.linkSwitchRate.logSd
      (v ⟨.swLinkRateG i j, Or.inr rfl⟩))
    (fun _ => rfl) (fun _ => rfl) (fun _ => pausedPath_zero _)
    (fun u => (measurable_pausedPath u).comp (measurable_pi_apply _))
    (fun _ _ => pausedPath_rightContinuous _ _) (fun _ => pausedPath_monotone _)
    (by unfold PathSample.logNorm; fun_prop) (fun _ => (PathSample.logNorm_pos _ _ _).le)
    (load := fun θ m u => PathSample.linkBlockLoad (extractHyper θ) i j m u 1)
    (w := fun θ m => PathSample.outageWeight (extractHyper θ) i j m)
    (mean₁ := fun θ m => PathSample.outageMean₁ (extractHyper θ) i j m)
    (mean₂ := fun θ m => PathSample.outageMean₂ (extractHyper θ) i j m)
    (fun θ m => fp_continuous_linkBlockLoad θ i j m 1)
    (fun m => link_load_measurable i j m 1)
    (fun _ _ _ => mul_nonneg hc.1.le (softmaxLoad_pos _ 1).le)
    (fun _ _ _ => (mul_le_of_le_one_left (softmaxLoad_pos _ 1).le hc.2.le).trans (softmaxLoad_lt_one _ 1).le)
    (fun m => by
      unfold PathSample.outageWeight extractHyper extractHyperCoord; dsimp only
      exact measurable_sigmoid.comp ((measurable_const.sub (measurable_const.mul
        (pair_score i j |>.meas))).add (measurable_const.mul
        (measurable_pi_apply (HyperCoord.linkRegimeParam i j LinkDraw.outageMix m : HyperCoord H R)))))
    (fun _ _ => sigmoid_pos _) (fun _ _ => sigmoid_lt_one _)
    (fun m => by
      unfold PathSample.outageMean₁ PathSample.logNorm extractHyper extractHyperCoord
      have := (pair_score (R := R) i j).meas; dsimp only; fun_prop)
    (fun m => by
      unfold PathSample.outageMean₂ PathSample.logNorm extractHyper extractHyperCoord
      have := (pair_score (R := R) i j).meas; dsimp only; fun_prop)
    (fun _ _ => PathSample.logNorm_pos _ _ _) (fun _ _ => PathSample.logNorm_pos _ _ _)
    (cell₁ := fun ω m => ω (.outageCells i j 0 m))
    (cell₂ := fun ω m => ω (.outageCells i j 1 m))
    (fun m => measurable_pi_apply (DynCoord.outageCells i j 0 m : DynCoord H R))
    (fun m => measurable_pi_apply (DynCoord.outageCells i j 1 m : DynCoord H R))
    (fun m => hasLaw_dynCoord_fp (.outageCells i j 0 m))
    (fun m => hasLaw_dynCoord_fp (.outageCells i j 1 m))
    fpOutageLoad_nonneg fpOutageRate_nonneg ?_ hst
  intro m
  refine covers_queue p.outageLoad p.outage hc.1.le
    (hs.positive _ (by simp [WorldPrior.positiveInputs]))
    (hs.positive _ (by simp [WorldPrior.positiveInputs]))
    (pair_score i j) (link_mark i j m .outageLoad)
    (link_mark i j m .outageFirst) (link_mark i j m .outageSecond)
    (link_mark i j m .outageModulation) (link_driver i j .outage)
    (by simp) (by simp; decide)
    (by simp) (by simp; decide)
    (by simp [Ssw]) ?_
  intro θ u
  exact mul_le_mul_of_nonneg_left (softmaxLoad_le_exp _ 1) hc.1.le

theorem unified_channelStorm_inc_and_jump_le_modulated {s t : Time} (hst : s ≤ t) :
    (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal
        (PathSample.channelStorm (extractHyper p.1) (extractDyn p.2) t
          - PathSample.channelStorm (extractHyper p.1) (extractDyn p.2) s) ∂unifiedMeasure
      ≤ ENNReal.ofReal (ratio * fpChannelStormLoad * (t - s)))
    ∧ (unifiedMeasure {p : UnifiedSpace H R |
        PathSample.channelStorm (extractHyper p.1) (extractDyn p.2) s
          < PathSample.channelStorm (extractHyper p.1) (extractDyn p.2) t}
      ≤ ENNReal.ofReal (ratio * fpChannelStormRate * (t - s))) := by
  let Ssw : Set (HyperCoord H R) := {.swChannelCells, .swChannelRateG}
  have hc := hs.fractions p.channelLoadCap (by simp [WorldPrior.fractions])
  refine fp_twoPhase_inc_and_jump_le (Ssw := Ssw)
    (sw := fun θ => (extractHyper θ) .swChannelCells)
    (lamSw := fun θ => PathSample.chSwRate (extractHyper θ))
    (sw' := fun v => pausedPath (v ⟨.swChannelCells, Or.inl rfl⟩))
    (lamSw' := fun v => PathSample.logNorm (Real.log p.channelSwitchRate.median)
      p.channelSwitchRate.logSd (v ⟨.swChannelRateG, Or.inr rfl⟩))
    (fun _ => rfl) (fun _ => rfl) (fun _ => pausedPath_zero _)
    (fun u => (measurable_pausedPath u).comp (measurable_pi_apply _))
    (fun _ _ => pausedPath_rightContinuous _ _) (fun _ => pausedPath_monotone _)
    (by unfold PathSample.logNorm; fun_prop) (fun _ => (PathSample.logNorm_pos _ _ _).le)
    (load := fun θ m u => p.channelLoadCap * sigmoid ((p.channelLoad.intercept
      + p.channelLoad.slope * θ .xiChannel + p.channelLoad.sd * θ (.chRegimeParam .load m))
      + sigmoid (p.loadModulationWidth * θ (.chRegimeParam .modulation m))
        * Real.tanh (PathSample.chGP (extractHyper θ) u)))
    (w := fun θ m => sigmoid (p.mixtureCenter - p.stormMixSensitivity * θ .xiChannel
      + p.mixtureWidth * θ (.chRegimeParam .mixture m)))
    (mean₁ := fun θ m => duration p.channelStorm p.channelStorm.first (θ .xiChannel)
      (θ (.chRegimeParam .firstDuration m)))
    (mean₂ := fun θ m => duration p.channelStorm p.channelStorm.second (θ .xiChannel)
      (θ (.chRegimeParam .secondDuration m)))
    (fun θ m => by
      have hgp : Continuous (PathSample.chGP (extractHyper θ)) := by
        unfold PathSample.chGP extractHyper extractHyperCoord
        exact (continuous_stationaryPath 1 1 _).comp (continuous_id.div_const _)
      exact continuous_const.mul (UnifiedWorld.continuous_sigmoid.comp
        (continuous_const.add (continuous_const.mul (continuous_tanh.comp hgp)))))
    (fun m => by
      have hx : Measurable fun x : HyperSpace H R × Time => x.1 .xiChannel :=
        (measurable_pi_apply (HyperCoord.xiChannel : HyperCoord H R)).comp measurable_fst
      have hz (i) : Measurable fun x : HyperSpace H R × Time => x.1 (.chRegimeParam i m) :=
        (channel_mark m i).meas.comp measurable_fst
      exact measurable_const.mul (measurable_sigmoid.comp
        (((measurable_const.add (measurable_const.mul hx)).add (measurable_const.mul (hz .load))).add
          ((measurable_sigmoid.comp (measurable_const.mul (hz .modulation))).mul
            (continuous_tanh.measurable.comp channel_driver.joint)))))
    (fun _ _ _ => mul_nonneg hc.1.le (sigmoid_pos _).le)
    (fun _ _ _ => (mul_le_of_le_one_left (sigmoid_pos _).le hc.2.le).trans (sigmoid_lt_one _).le)
    (fun m => measurable_sigmoid.comp ((measurable_const.sub (measurable_const.mul
      (measurable_pi_apply (HyperCoord.xiChannel : HyperCoord H R)))).add
        (measurable_const.mul (channel_mark m .mixture).meas)))
    (fun _ _ => sigmoid_pos _) (fun _ _ => sigmoid_lt_one _)
    (fun m => by unfold duration PathSample.logNorm; fun_prop)
    (fun m => by unfold duration PathSample.logNorm; fun_prop)
    (fun _ _ => PathSample.logNorm_pos _ _ _) (fun _ _ => PathSample.logNorm_pos _ _ _)
    (cell₁ := fun ω m => ω (.chStormCells 0 m)) (cell₂ := fun ω m => ω (.chStormCells 1 m))
    (fun m => measurable_pi_apply (DynCoord.chStormCells 0 m : DynCoord H R))
    (fun m => measurable_pi_apply (DynCoord.chStormCells 1 m : DynCoord H R))
    (fun m => hasLaw_dynCoord_fp (.chStormCells 0 m))
    (fun m => hasLaw_dynCoord_fp (.chStormCells 1 m))
    fpChannelStormLoad_nonneg fpChannelStormRate_nonneg ?_ hst
  intro m
  refine covers_queue p.channelLoad p.channelStorm hc.1.le
    (hs.positive _ (by simp [WorldPrior.positiveInputs]))
    (hs.positive _ (by simp [WorldPrior.positiveInputs]))
    channel_score (channel_mark m .load)
    (channel_mark m .firstDuration) (channel_mark m .secondDuration)
    (channel_mark m .modulation) channel_driver
    (by simp) (by simp; decide) (by simp) (by simp; decide) (by simp [Ssw]) ?_
  intro θ u
  exact mul_le_mul_of_nonneg_left (sigmoid_le_exp _) hc.1.le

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
  let L_cap : HyperSpace H R → ℤ → ℝ := fun θ m =>
    (1 / 4) * Real.exp (-11 + (3 / 2) * θ (.xiHostOs h) + (2 / 5) * θ (.devBiasParam x 0 m))
  let R_cap : HyperSpace H R → ℤ → ℝ := fun θ m =>
    (1 / 4) * (1 / 2) * Real.exp (-11 + (3 / 2) * θ (.xiHostOs h)
      + (2 / 5) * θ (.devBiasParam x 0 m) + (-1 / 2) * θ (.devBiasParam x 1 m))
  have hL_int : ∀ m, ∫⁻ θ, ENNReal.ofReal (L_cap θ m) ∂hyperMeasure
      ≤ ENNReal.ofReal fpDevBiasLoad := fun m => by
    have hind : IndepFun (fun θ : HyperSpace H R => θ (.xiHostOs h))
        (fun θ : HyperSpace H R => θ (.devBiasParam x 0 m)) hyperMeasure :=
      indepFun_hyper_of_disjoint (S := {.xiHostOs h}) (T := {.devBiasParam x 0 m}) (by simp)
        (f' := fun u => u ⟨.xiHostOs h, rfl⟩) (g' := fun v => v ⟨.devBiasParam x 0 m, rfl⟩)
        (fun _ => rfl) (fun _ => rfl) (measurable_pi_apply _) (measurable_pi_apply _)
    have hb := fp_lintegral_const_exp_add
      (measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R))
      (measurable_pi_apply (HyperCoord.devBiasParam x 0 m : HyperCoord H R)) hind
      (hasLaw_hyperCoord_fp (.devBiasParam x 0 m)) (c := 1 / 4) (μ := -11) (a := 3 / 2)
      (b := 2 / 5) (M_X := Real.exp ((3 / 2 : ℝ) ^ 2 / 2)) (by norm_num) (Real.exp_pos _).le
      (le_of_eq (lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp (.xiHostOs h)) (3 / 2)))
    refine hb.trans_eq (congrArg ENNReal.ofReal ?_)
    unfold fpDevBiasLoad; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hR_int : ∀ m, ∫⁻ θ, ENNReal.ofReal (R_cap θ m) ∂hyperMeasure
      ≤ ENNReal.ofReal fpDevBiasRate := fun m => by
    have hind1 : IndepFun (fun θ : HyperSpace H R => θ (.xiHostOs h))
        (fun θ : HyperSpace H R => θ (.devBiasParam x 0 m)) hyperMeasure :=
      indepFun_hyper_of_disjoint (S := {.xiHostOs h}) (T := {.devBiasParam x 0 m}) (by simp)
        (f' := fun u => u ⟨.xiHostOs h, rfl⟩) (g' := fun v => v ⟨.devBiasParam x 0 m, rfl⟩)
        (fun _ => rfl) (fun _ => rfl) (measurable_pi_apply _) (measurable_pi_apply _)
    have hind2 : IndepFun (fun θ : HyperSpace H R => (θ (.xiHostOs h), θ (.devBiasParam x 0 m)))
        (fun θ : HyperSpace H R => θ (.devBiasParam x 1 m)) hyperMeasure :=
      indepFun_hyper_of_disjoint (S := {.xiHostOs h, .devBiasParam x 0 m})
        (T := {.devBiasParam x 1 m}) (by rw [Set.disjoint_singleton_right]; simp)
        (f' := fun u => (u ⟨.xiHostOs h, Or.inl rfl⟩, u ⟨.devBiasParam x 0 m, Or.inr rfl⟩))
        (g' := fun v => v ⟨.devBiasParam x 1 m, rfl⟩) (fun _ => rfl) (fun _ => rfl)
        ((measurable_pi_apply _).prodMk (measurable_pi_apply _)) (measurable_pi_apply _)
    have hb := fp_lintegral_const_exp_add2
      (measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R))
      (measurable_pi_apply (HyperCoord.devBiasParam x 0 m : HyperCoord H R))
      (measurable_pi_apply (HyperCoord.devBiasParam x 1 m : HyperCoord H R)) hind1 hind2
      (hasLaw_hyperCoord_fp (.devBiasParam x 0 m)) (hasLaw_hyperCoord_fp (.devBiasParam x 1 m))
      (c := (1 / 4) * (1 / 2)) (μ := -11) (a := 3 / 2) (b₁ := 2 / 5) (b₂ := -1 / 2)
      (M_X := Real.exp ((3 / 2 : ℝ) ^ 2 / 2)) (by norm_num) (Real.exp_pos _).le
      (le_of_eq (lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp (.xiHostOs h)) (3 / 2)))
    refine hb.trans_eq (congrArg ENNReal.ofReal ?_)
    unfold fpDevBiasRate; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  exact fp_symmPhase_inc_and_jump_le (Ssw := Ssw)
    (sw := fun θ => (extractHyper θ) (.swHostCells h))
    (lamSw := fun θ => PathSample.hostSwRate (extractHyper θ) h)
    (sw' := fun v => pausedPath (v ⟨.swHostCells h, Or.inl rfl⟩))
    (lamSw' := fun v => PathSample.logNorm (Real.log (1 / 300)) 1
      (v ⟨.swHostRateG h, Or.inr rfl⟩))
    (fun _ => rfl) (fun _ => rfl) (fun _ => pausedPath_zero _)
    (fun u => (measurable_pausedPath u).comp (measurable_pi_apply _))
    (fun _ _ => pausedPath_rightContinuous _ _) (fun _ => pausedPath_monotone _)
    (by unfold PathSample.logNorm; fun_prop) (fun _ => (PathSample.logNorm_pos _ _ _).le)
    (load := fun θ m => PathSample.devBiasLoad (extractHyper θ) dep x m)
    (mean := fun θ m => PathSample.devBiasMean (extractHyper θ) x m)
    (fun m => by
      unfold PathSample.devBiasLoad PathSample.xiOs extractHyper extractHyperCoord; dsimp only
      exact measurable_const.mul (measurable_sigmoid.comp
        ((measurable_const.add (measurable_const.mul
          (measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R)))).add
          (measurable_const.mul (measurable_pi_apply
            (HyperCoord.devBiasParam x 0 m : HyperCoord H R))))))
    (fun _ _ => mul_nonneg (by prior_values; norm_num) (sigmoid_pos _).le)
    (fun m => by
      unfold PathSample.devBiasMean PathSample.logNorm extractHyper extractHyperCoord
      dsimp only; fun_prop)
    (fun _ _ => PathSample.logNorm_pos _ _ _)
    (cell₁ := fun ω m => ω (.devBiasCells x 0 m)) (cell₂ := fun ω m => ω (.devBiasCells x 1 m))
    (fun m => measurable_pi_apply (DynCoord.devBiasCells x 0 m : DynCoord H R))
    (fun m => measurable_pi_apply (DynCoord.devBiasCells x 1 m : DynCoord H R))
    (fun m => hasLaw_dynCoord_fp (.devBiasCells x 0 m))
    (fun m => hasLaw_dynCoord_fp (.devBiasCells x 1 m))
    (L_cap := L_cap) (R_cap := R_cap) (E_load := fpDevBiasLoad) (E_rate := fpDevBiasRate)
    fpDevBiasLoad_nonneg fpDevBiasRate_nonneg
    (fun θ m => mul_le_mul_of_nonneg_left (sigmoid_le_exp _) (by prior_values; norm_num))
    (fun θ m => by
      dsimp only [L_cap, R_cap]
      have h1 := fp_exp_mul_logNorm_inv (c := 1 / 4) (d := 2) (μ₁ := -11) (a₁ := 3 / 2)
        (a₂ := 0) (b₁ := 2 / 5) (b₂ := 1 / 2) (X := θ (.xiHostOs h))
        (g₁ := θ (.devBiasParam x 0 m)) (g₂ := θ (.devBiasParam x 1 m)) (by norm_num)
      unfold PathSample.devBiasMean extractHyper extractHyperCoord; simp only [id_eq]
      prior_values
      rw [show PathSample.logNorm (Real.log 2) (1 / 2) (θ (.devBiasParam x 1 m))
          = PathSample.logNorm (Real.log 2 + 0 * θ (.xiHostOs h)) (1 / 2)
              (θ (.devBiasParam x 1 m)) by simp, h1]
      norm_num)
    (fun m => by dsimp only [L_cap]; fun_prop) (fun m => by dsimp only [R_cap]; fun_prop)
    (fun m => indepFun_hyper_of_disjoint
      (S := {.xiHostOs h, .devBiasParam x 0 m}) (T := Ssw) (by simp [Ssw])
      (f' := fun u => ENNReal.ofReal ((1 / 4) * Real.exp (-11
        + (3 / 2) * u ⟨.xiHostOs h, Or.inl rfl⟩
        + (2 / 5) * u ⟨.devBiasParam x 0 m, Or.inr rfl⟩)))
      (g' := id) (fun _ => rfl) (fun _ => rfl) (by fun_prop) measurable_id)
    (fun m => indepFun_hyper_of_disjoint
      (S := {.xiHostOs h, .devBiasParam x 0 m, .devBiasParam x 1 m}) (T := Ssw) (by simp [Ssw])
      (f' := fun u => ENNReal.ofReal ((1 / 4) * (1 / 2) * Real.exp (-11
        + (3 / 2) * u ⟨.xiHostOs h, Or.inl rfl⟩
        + (2 / 5) * u ⟨.devBiasParam x 0 m, Or.inr (Or.inl rfl)⟩
        + (-1 / 2) * u ⟨.devBiasParam x 1 m, Or.inr (Or.inr rfl)⟩)))
      (g' := id) (fun _ => rfl) (fun _ => rfl) (by fun_prop) measurable_id)
    hL_int hR_int hst

/-- Coordinate predicate of host `h`'s pause hyperparameters (strictly disjoint from
`swHostCells h`, `swHostRateG h`, and all link/TX/RX-jitter coordinates!). -/
def isHostPauseHyperCoord (h : H) : HyperCoord H R → Prop
  | .xiHostOs h' => h' = h
  | .hostRegimeParam h' idx _ => h' = h ∧ idx.val ≤ 6
  | .hostModGP h' idx => h' = h ∧ idx = 0
  | .hostModTimeG h' idx => h' = h ∧ idx = 0
  | _ => False

/-- Coordinate predicate of host `h`'s pause Cox cells. -/
def isHostPauseDynCoord (h : H) : DynCoord H R → Prop
  | .hostPauseCells h' _ _ => h' = h
  | _ => False

end FullPriorSevenCox

end Unisono.Solutions.Adaptive.Unified
