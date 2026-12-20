/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedQueueModulation

/-!
# Concrete Full-Prior Disturbance Moments & Tails on `UnifiedWorld`

Instantiates `UnifiedFullPriorMoments` across **every** physical disturbance process of
`UnifiedWorld` directly over the **full, untruncated** prior `unifiedMeasure`:

1. **Exact closed-form full-prior constants & MGF helpers (`Section 1`):**
   exact `Real.exp` expressions derived directly from `UnifiedWorld.lean` hyperparameters, plus
   reusable 1- and 2-coordinate Gaussian/macro MGF integrators and GP measurability helpers.
2. **All 7 Cox episode families + `devBiasEp` + RX `hostPaused` random-time tail (`Section 2`):**
   - `unified_hostPaused_inc_and_jump_le` (`fpHostPausedLoad`, `fpHostPausedRate`)
   - `unified_mediumStorm_inc_and_jump_le` (`fpMediumStormLoad`, `fpMediumStormRate`)
   - `unified_linkPaused_inc_and_jump_le` (`fpLinkPausedLoad`, `fpLinkPausedRate`)
   - `unified_outage_inc_and_jump_le` (`fpOutageLoad`, `fpOutageRate`)
   - `unified_channelStorm_inc_and_jump_le` (`fpChannelStormLoad`, `fpChannelStormRate`)
   - `unified_macHolPaused_inc_and_jump_le` (`fpMacHolLoad`, `fpMacHolRate`)
   - `unified_devBiasEp_inc_and_jump_le` (`fpDevBiasLoad`, `fpDevBiasRate`)
   - `unified_hostPaused_backlog_gt_randomTime_le`: full-prior dyadic Chebyshev tail at ANY random
     arrival time `τ` (such as `reaches`) independent of host `h`'s pause coordinates
     (`≤ fpHostPausedLoad + (86 / 9) * fpHostPausedCvar / x`).

Companion module `UnifiedFullPriorDelays` establishes the full-prior non-Cox loss, non-Cox forward
delay, device, clock-wander, and target-switch moment bounds using the constants defined here.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.GenerativeWorld (Cells cellsLaw pausedPath pausedPath_zero
  pausedPath_monotone pausedPath_rightContinuous measurable_pausedPath Tame backlog pairOf)
open Unisono.Spec.StreamingWorld (backlog_nonneg abs_tanh_le_one continuous_tanh)
open Unisono.Solutions.Adaptive

variable {H : Type} {R : ℕ}

/-! ## Section 1: Exact full-prior constants, MGF helpers, & GP measurability -/

section ConstantsAndHelpers

/-- Exact full-prior load cap for `hostPaused` (`≈ 0.00207`). -/
def fpHostPausedLoad : ℝ :=
  (1 / 4) * Real.exp (-6 + (3 / 2 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2)

/-- Exact full-prior jump-rate cap for `hostPaused` (`≈ 0.636 / s`). -/
def fpHostPausedRate : ℝ :=
  (1 / 4) * (500 + 250 / 3)
    * Real.exp (-6 + (9 / 10 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2)

/-- Exact full-prior load-times-mean variance constant for `hostPaused` (`≈ 0.000092 s`). -/
def fpHostPausedCvar : ℝ :=
  (1 / 4) * (1 / 500 + 3 / 250)
    * Real.exp (-6 + (21 / 10 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2)

/-- Exact full-prior load cap for `mediumStorm` (`≈ 0.00818`). -/
def fpMediumStormLoad : ℝ :=
  (1 / 4) * Real.exp (-11 / 2 + (2 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2)

/-- Exact full-prior jump-rate cap for `mediumStorm` (`≈ 0.240 / s`). -/
def fpMediumStormRate : ℝ :=
  (1 / 4) * (50 + 50 / 9)
    * Real.exp (-11 / 2 + (8 / 5 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2)

/-- Exact full-prior load cap for `linkPaused` (`≈ 0.00972`). -/
def fpLinkPausedLoad : ℝ :=
  (1 / 2) * Real.exp (-5 + (7 / 5 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2)

/-- Exact full-prior jump-rate cap for `linkPaused` (`≈ 0.782 / s`). -/
def fpLinkPausedRate : ℝ :=
  (1 / 2) * (100 + 20)
    * Real.exp (-5 + (1 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2)

/-- Exact full-prior load cap for `outage` (`≈ 0.00992`). -/
def fpOutageLoad : ℝ :=
  (1 / 2) * Real.exp (-6 + (2 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2)

/-- Exact full-prior jump-rate cap for `outage` (`≈ 0.198 / s`). -/
def fpOutageRate : ℝ :=
  (1 / 2) * (100 / 3 + 50 / 11)
    * Real.exp (-6 + (8 / 5 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2)

/-- Exact full-prior load cap for `channelStorm` (`≈ 0.00922`). -/
def fpChannelStormLoad : ℝ :=
  (1 / 4) * Real.exp (-5 + (9 / 5 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2)

/-- Exact full-prior jump-rate cap for `channelStorm` (`≈ 0.132 / s`). -/
def fpChannelStormRate : ℝ :=
  (1 / 4) * (200 / 9 + 20 / 7)
    * Real.exp (-5 + (7 / 5 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2)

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

/-- Exact full-prior expectation cap for all 10 storm-free non-Cox forward delay terms
(`≈ 0.01405 s = 14.05 ms`). -/
def fpNonCoxDelayMean : ℝ :=
  -- (1) `baseSplit * baseRtt` (E[baseSplit] = 1/2 by symmetry, indep of baseRtt)
  (1 / 1000) * Real.exp ((7 / 5 : ℝ) ^ 2 / 2 + (49 / 100 : ℝ) ^ 2 / 2 + (7 / 20 : ℝ) ^ 2 / 2)
  -- (2) `txNicBase + rxNicBase`
  + (1 / 40000) * Real.exp ((1 / 2 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2)
  -- (3) `beaconWait ≤ beaconAmp * beaconPeriod` (p = 1/2 AM-GM)
  + (9 / 100) * Real.exp (-6 + (2 : ℝ) ^ 2 / 2 + (1 / 5 : ℝ) ^ 2 / 2 + (1 / 5 : ℝ) ^ 2 / 2)
  -- (4) `dynBaseDelay` (`pairAmp + dirAmp + jmpScale`)
  + (4 / 100000) * 2 * Real.exp ((8 / 5 : ℝ) ^ 2 / 2 + (7 / 20 : ℝ) ^ 2 / 2)
  + (2 / 100000) * 2
      * Real.exp ((8 / 5 : ℝ) ^ 2 / 2 + (12 / 25 : ℝ) ^ 2 / 2 + (7 / 20 : ℝ) ^ 2 / 2)
  + (4 / 100000) * 2 * Real.exp ((8 / 5 : ℝ) ^ 2 / 2 + (7 / 20 : ℝ) ^ 2 / 2)
  -- (5) `txJitter + rxJitter`
  + (2 * (8 / 100000)) * Real.exp (1 + (8 / 5 : ℝ) ^ 2 / 2 + (7 / 20 : ℝ) ^ 2 / 2)
  -- (6) `ownJitter + pktJitter` (storm-free: `jScale = 1`)
  + (18 / 100000) * 2 * Real.exp (1 + (8 / 5 : ℝ) ^ 2 / 2 + (7 / 20 : ℝ) ^ 2 / 2)
  -- (7) `macRetryDelay` (storm-free, p = 1/2 AM-GM, `E[backoff] ≤ (16/5) * p_mac`)
  + (3 / 10000) * (16 / 5)
      * Real.exp ((-16 / 5 + 5 / 6) / 2 + (21 / 10 : ℝ) ^ 2 / 2
          + (1 / 4 : ℝ) ^ 2 / 2 + (7 / 20 : ℝ) ^ 2 / 2)

/-- Exact full-prior expectation cap for `devCbJitter` (`≈ 0.334 ms`). -/
def fpDevCbJitterMean : ℝ :=
  (1 / 10000) * Real.exp (1 + (1 / 2 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2)

/-- Exact full-prior device outlier probability cap (`≈ 0.00626`). -/
def fpDevOutProbCap : ℝ :=
  (1 / 2) * Real.exp (-9 / 2 + (2 / 5 : ℝ) ^ 2 / 2 + (3 / 10 : ℝ) ^ 2 / 2)

/-- Exact full-prior expectation cap for `|gpErr| + |qErr|` on a device report (`≈ 0.56 ms`). -/
def fpDevReportErrMean : ℝ :=
  (1 / 10000) * Real.exp (1 + (2 / 5 : ℝ) ^ 2 / 2)
    + (1 / 4000) * Real.exp ((1 / 2 : ℝ) ^ 2 / 2)

/-- Exact full-prior expectation of `hostWanderLip` (`amp / time` sum, `≈ 2.45e-8 / s`). -/
def fpHostWanderLipMean : ℝ :=
  (1 / 200000) * (1 / 300 + 1 / 1200) * Real.exp ((2 / 5 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2)

/-- Exact full-prior expectation of `targetSwRate` (`≈ 0.00275 / s`). -/
def fpTargetSwRateMean : ℝ := (1 / 600) * Real.exp (1 / 2)

/-- Exact full-prior expectation of `targetLatencyAt t` (`≈ 53.2 ms`). -/
def fpTargetLatMean : ℝ := (1 / 20) * Real.exp ((7 / 20 : ℝ) ^ 2 / 2)

theorem fpHostPausedLoad_nonneg : 0 ≤ fpHostPausedLoad := by unfold fpHostPausedLoad; positivity
theorem fpHostPausedRate_nonneg : 0 ≤ fpHostPausedRate := by unfold fpHostPausedRate; positivity
theorem fpHostPausedCvar_nonneg : 0 ≤ fpHostPausedCvar := by unfold fpHostPausedCvar; positivity
theorem fpMediumStormLoad_nonneg : 0 ≤ fpMediumStormLoad := by unfold fpMediumStormLoad; positivity
theorem fpMediumStormRate_nonneg : 0 ≤ fpMediumStormRate := by unfold fpMediumStormRate; positivity
theorem fpLinkPausedLoad_nonneg : 0 ≤ fpLinkPausedLoad := by unfold fpLinkPausedLoad; positivity
theorem fpLinkPausedRate_nonneg : 0 ≤ fpLinkPausedRate := by unfold fpLinkPausedRate; positivity
theorem fpOutageLoad_nonneg : 0 ≤ fpOutageLoad := by unfold fpOutageLoad; positivity
theorem fpOutageRate_nonneg : 0 ≤ fpOutageRate := by unfold fpOutageRate; positivity
theorem fpChannelStormLoad_nonneg : 0 ≤ fpChannelStormLoad := by
  unfold fpChannelStormLoad; positivity
theorem fpChannelStormRate_nonneg : 0 ≤ fpChannelStormRate := by
  unfold fpChannelStormRate; positivity
theorem fpMacHolLoad_nonneg : 0 ≤ fpMacHolLoad := by unfold fpMacHolLoad; positivity
theorem fpMacHolRate_nonneg : 0 ≤ fpMacHolRate := by unfold fpMacHolRate; positivity
theorem fpDevBiasLoad_nonneg : 0 ≤ fpDevBiasLoad := by unfold fpDevBiasLoad; positivity
theorem fpDevBiasRate_nonneg : 0 ≤ fpDevBiasRate := by unfold fpDevBiasRate; positivity
theorem fpDropProbCap_nonneg : 0 ≤ fpDropProbCap := by unfold fpDropProbCap; positivity
theorem fpMacExhaustCap_nonneg : 0 ≤ fpMacExhaustCap := by unfold fpMacExhaustCap; positivity
theorem fpNonCoxDelayMean_nonneg : 0 ≤ fpNonCoxDelayMean := by unfold fpNonCoxDelayMean; positivity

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

/-- Joint measurability of `PathSample.hostGP` in `(θ, t)`. -/
private theorem fp_measurable_hostGP (h : H) (idx : Fin 4) :
    Measurable fun p : HyperSpace H R × Time => PathSample.hostGP (extractHyper p.1) h idx p.2 := by
  have h1 : Measurable fun p : HyperSpace H R × Time => p.1 (.hostModGP h idx) :=
    (measurable_pi_apply (HyperCoord.hostModGP h idx : HyperCoord H R)).comp measurable_fst
  have h2 : Measurable fun p : HyperSpace H R × Time =>
      p.2 / PathSample.logNorm (Real.log 120) (3 / 5) (p.1 (.hostModTimeG h idx)) := by
    unfold PathSample.logNorm
    exact measurable_snd.div (Real.continuous_exp.measurable.comp
      (measurable_const.add (measurable_const.mul
        ((measurable_pi_apply (HyperCoord.hostModTimeG h idx : HyperCoord H R)).comp
          measurable_fst))))
  exact (measurable_stationaryPath_uncurry 1 1).comp (h1.prodMk h2)

/-- Joint measurability of `PathSample.linkGP` in `(θ, t)`. -/
private theorem fp_measurable_linkGP (i j : H) (idx : Fin 7) :
    Measurable fun p : HyperSpace H R × Time =>
      PathSample.linkGP (extractHyper p.1) i j idx p.2 := by
  have h1 : Measurable fun p : HyperSpace H R × Time => p.1 (.linkModGP i j idx) :=
    (measurable_pi_apply (HyperCoord.linkModGP i j idx : HyperCoord H R)).comp measurable_fst
  have h2 : Measurable fun p : HyperSpace H R × Time =>
      p.2 / PathSample.logNorm (Real.log 120) (3 / 5) (p.1 (.linkModTimeG i j idx)) := by
    unfold PathSample.logNorm
    exact measurable_snd.div (Real.continuous_exp.measurable.comp
      (measurable_const.add (measurable_const.mul
        ((measurable_pi_apply (HyperCoord.linkModTimeG i j idx : HyperCoord H R)).comp
          measurable_fst))))
  exact (measurable_stationaryPath_uncurry 1 1).comp (h1.prodMk h2)

/-- Joint measurability of `PathSample.chGP` in `(θ, t)`. -/
private theorem fp_measurable_chGP :
    Measurable fun p : HyperSpace H R × Time => PathSample.chGP (extractHyper p.1) p.2 := by
  have h1 : Measurable fun p : HyperSpace H R × Time => p.1 .chModGP :=
    (measurable_pi_apply (HyperCoord.chModGP : HyperCoord H R)).comp measurable_fst
  have h2 : Measurable fun p : HyperSpace H R × Time =>
      p.2 / PathSample.logNorm (Real.log 120) (3 / 5) (p.1 .chModTimeG) := by
    unfold PathSample.logNorm
    exact measurable_snd.div (Real.continuous_exp.measurable.comp
      (measurable_const.add (measurable_const.mul
        ((measurable_pi_apply (HyperCoord.chModTimeG : HyperCoord H R)).comp measurable_fst))))
  exact (measurable_stationaryPath_uncurry 1 1).comp (h1.prodMk h2)

/-- Measurability of `PathSample.xiNet` in `θ`. -/
private theorem fp_measurable_xiNet (h : H) :
    Measurable fun θ : HyperSpace H R => PathSample.xiNet (extractHyper θ) h := by
  unfold PathSample.xiNet extractHyper extractHyperCoord; dsimp only; fun_prop

/-- Measurability of `PathSample.xiPairNet` in `θ`. -/
private theorem fp_measurable_xiPairNet (i j : H) :
    Measurable fun θ : HyperSpace H R => PathSample.xiPairNet (extractHyper θ) i j :=
  (fp_measurable_xiNet i).max (fp_measurable_xiNet j)

/-- Continuity of `hostBlockLoad` on `HyperSpace H R`. -/
private theorem fp_continuous_hostBlockLoad (θ : HyperSpace H R) (h : H) (m : ℤ) (k : Fin 2) :
    Continuous fun t => PathSample.hostBlockLoad (extractHyper θ) h m t k := by
  have hgp : ∀ idx : Fin 4, Continuous (PathSample.hostGP (extractHyper θ) h idx) := fun idx => by
    unfold PathSample.hostGP extractHyper extractHyperCoord; dsimp only
    exact (continuous_stationaryPath 1 1 _).comp (continuous_id.div_const _)
  unfold PathSample.hostBlockLoad
  refine continuous_const.mul (continuous_softmaxLoad_fin2 ?_ k)
  intro l; fin_cases l
  · dsimp only
    exact continuous_const.add (continuous_const.mul (continuous_tanh.comp (hgp 0)))
  · dsimp only
    exact continuous_const.add (continuous_const.mul (continuous_tanh.comp (hgp 1)))

/-- Joint measurability of `hostBlockLoad` on `HyperSpace H R × Time`. -/
private theorem fp_measurable_hostBlockLoad (h : H) (m : ℤ) (k : Fin 2) :
    Measurable fun p : HyperSpace H R × Time =>
      PathSample.hostBlockLoad (extractHyper p.1) h m p.2 k := by
  have ha0 : Measurable fun p : HyperSpace H R × Time =>
      (-7 + (3 / 2) * PathSample.xiOs (extractHyper p.1) h + (2 / 5) * p.1 (.hostRegimeParam h 0 m))
        + sigmoid ((1 / 2) * p.1 (.hostRegimeParam h 1 m))
          * Real.tanh (PathSample.hostGP (extractHyper p.1) h 0 p.2) := by
    have hxi : Measurable fun p : HyperSpace H R × Time =>
        PathSample.xiOs (extractHyper p.1) h := by
      unfold PathSample.xiOs extractHyper extractHyperCoord; dsimp only
      exact (measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R)).comp measurable_fst
    have hg0 : Measurable fun p : HyperSpace H R × Time => p.1 (.hostRegimeParam h 0 m) :=
      (measurable_pi_apply (HyperCoord.hostRegimeParam h 0 m : HyperCoord H R)).comp measurable_fst
    have hg1 : Measurable fun p : HyperSpace H R × Time => p.1 (.hostRegimeParam h 1 m) :=
      (measurable_pi_apply (HyperCoord.hostRegimeParam h 1 m : HyperCoord H R)).comp measurable_fst
    have hsig : Measurable fun p : HyperSpace H R × Time =>
        sigmoid ((1 / 2) * p.1 (.hostRegimeParam h 1 m)) :=
      measurable_sigmoid.comp (measurable_const.mul hg1)
    have hth : Measurable fun p : HyperSpace H R × Time =>
        Real.tanh (PathSample.hostGP (extractHyper p.1) h 0 p.2) :=
      continuous_tanh.measurable.comp (fp_measurable_hostGP h 0)
    exact ((measurable_const.add (measurable_const.mul hxi)).add (measurable_const.mul hg0)).add
      (hsig.mul hth)
  have ha1 : Measurable fun p : HyperSpace H R × Time =>
      (-65 / 10 + 2 * PathSample.xiNet (extractHyper p.1) h
          + (2 / 5) * p.1 (.hostRegimeParam h 2 m))
        + sigmoid ((1 / 2) * p.1 (.hostRegimeParam h 3 m))
          * Real.tanh (PathSample.hostGP (extractHyper p.1) h 1 p.2) := by
    have hxi : Measurable fun p : HyperSpace H R × Time => PathSample.xiNet (extractHyper p.1) h :=
      (fp_measurable_xiNet h).comp measurable_fst
    have hg2 : Measurable fun p : HyperSpace H R × Time => p.1 (.hostRegimeParam h 2 m) :=
      (measurable_pi_apply (HyperCoord.hostRegimeParam h 2 m : HyperCoord H R)).comp measurable_fst
    have hg3 : Measurable fun p : HyperSpace H R × Time => p.1 (.hostRegimeParam h 3 m) :=
      (measurable_pi_apply (HyperCoord.hostRegimeParam h 3 m : HyperCoord H R)).comp measurable_fst
    have hsig : Measurable fun p : HyperSpace H R × Time =>
        sigmoid ((1 / 2) * p.1 (.hostRegimeParam h 3 m)) :=
      measurable_sigmoid.comp (measurable_const.mul hg3)
    have hth : Measurable fun p : HyperSpace H R × Time =>
        Real.tanh (PathSample.hostGP (extractHyper p.1) h 1 p.2) :=
      continuous_tanh.measurable.comp (fp_measurable_hostGP h 1)
    exact ((measurable_const.add (measurable_const.mul hxi)).add (measurable_const.mul hg2)).add
      (hsig.mul hth)
  unfold PathSample.hostBlockLoad softmaxLoad
  simp only [Fin.sum_univ_two, ↓reduceIte, Fin.one_eq_zero_iff]
  fin_cases k
  · exact measurable_const.mul ((Real.continuous_exp.measurable.comp ha0).div
      (measurable_const.add ((Real.continuous_exp.measurable.comp ha0).add
        (Real.continuous_exp.measurable.comp ha1))))
  · exact measurable_const.mul ((Real.continuous_exp.measurable.comp ha1).div
      (measurable_const.add ((Real.continuous_exp.measurable.comp ha0).add
        (Real.continuous_exp.measurable.comp ha1))))

/-- Continuity of `linkBlockLoad` on `HyperSpace H R`. -/
private theorem fp_continuous_linkBlockLoad (θ : HyperSpace H R) (i j : H) (m : ℤ) (k : Fin 2) :
    Continuous fun t => PathSample.linkBlockLoad (extractHyper θ) i j m t k := by
  have hgp : ∀ idx : Fin 7, Continuous (PathSample.linkGP (extractHyper θ) i j idx) := fun idx => by
    unfold PathSample.linkGP extractHyper extractHyperCoord; dsimp only
    exact (continuous_stationaryPath 1 1 _).comp (continuous_id.div_const _)
  unfold PathSample.linkBlockLoad
  refine continuous_const.mul (continuous_softmaxLoad_fin2 ?_ k)
  intro l; fin_cases l
  · dsimp only
    exact continuous_const.add (continuous_const.mul (continuous_tanh.comp (hgp 0)))
  · dsimp only
    exact continuous_const.add (continuous_const.mul (continuous_tanh.comp (hgp 1)))

/-- Joint measurability of `linkBlockLoad` on `HyperSpace H R × Time`. -/
private theorem fp_measurable_linkBlockLoad (i j : H) (m : ℤ) (k : Fin 2) :
    Measurable fun p : HyperSpace H R × Time =>
      PathSample.linkBlockLoad (extractHyper p.1) i j m p.2 k := by
  have hwn : Measurable fun p : HyperSpace H R × Time =>
      PathSample.xiPairNet (extractHyper p.1) i j :=
    (fp_measurable_xiPairNet i j).comp measurable_fst
  have ha0 : Measurable fun p : HyperSpace H R × Time =>
      (-6 + (7 / 5) * PathSample.xiPairNet (extractHyper p.1) i j
          + (2 / 5) * p.1 (.linkRegimeParam i j 0 m))
        + sigmoid ((1 / 2) * p.1 (.linkRegimeParam i j 1 m))
          * Real.tanh (PathSample.linkGP (extractHyper p.1) i j 0 p.2) := by
    have hg0 : Measurable fun p : HyperSpace H R × Time => p.1 (.linkRegimeParam i j 0 m) :=
      (measurable_pi_apply (HyperCoord.linkRegimeParam i j 0 m : HyperCoord H R)).comp
        measurable_fst
    have hg1 : Measurable fun p : HyperSpace H R × Time => p.1 (.linkRegimeParam i j 1 m) :=
      (measurable_pi_apply (HyperCoord.linkRegimeParam i j 1 m : HyperCoord H R)).comp
        measurable_fst
    exact ((measurable_const.add (measurable_const.mul hwn)).add (measurable_const.mul hg0)).add
      ((measurable_sigmoid.comp (measurable_const.mul hg1)).mul
        (continuous_tanh.measurable.comp (fp_measurable_linkGP i j 0)))
  have ha1 : Measurable fun p : HyperSpace H R × Time =>
      (-7 + 2 * PathSample.xiPairNet (extractHyper p.1) i j
          + (2 / 5) * p.1 (.linkRegimeParam i j 2 m))
        + sigmoid ((1 / 2) * p.1 (.linkRegimeParam i j 3 m))
          * Real.tanh (PathSample.linkGP (extractHyper p.1) i j 1 p.2) := by
    have hg2 : Measurable fun p : HyperSpace H R × Time => p.1 (.linkRegimeParam i j 2 m) :=
      (measurable_pi_apply (HyperCoord.linkRegimeParam i j 2 m : HyperCoord H R)).comp
        measurable_fst
    have hg3 : Measurable fun p : HyperSpace H R × Time => p.1 (.linkRegimeParam i j 3 m) :=
      (measurable_pi_apply (HyperCoord.linkRegimeParam i j 3 m : HyperCoord H R)).comp
        measurable_fst
    exact ((measurable_const.add (measurable_const.mul hwn)).add (measurable_const.mul hg2)).add
      ((measurable_sigmoid.comp (measurable_const.mul hg3)).mul
        (continuous_tanh.measurable.comp (fp_measurable_linkGP i j 1)))
  unfold PathSample.linkBlockLoad softmaxLoad
  simp only [Fin.sum_univ_two, ↓reduceIte, Fin.one_eq_zero_iff]
  fin_cases k
  · exact measurable_const.mul ((Real.continuous_exp.measurable.comp ha0).div
      (measurable_const.add ((Real.continuous_exp.measurable.comp ha0).add
        (Real.continuous_exp.measurable.comp ha1))))
  · exact measurable_const.mul ((Real.continuous_exp.measurable.comp ha1).div
      (measurable_const.add ((Real.continuous_exp.measurable.comp ha0).add
        (Real.continuous_exp.measurable.comp ha1))))

end ConstantsAndHelpers

/-! ## Section 2: Full-prior increment, jump-rate, & random-time bounds for all 7 Cox families -/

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

/-- Helper: two-phase variance rate `2 * (m₁² * r₁ + m₂² * r₂) ≤ 2 * load * (m₁ + m₂)`. -/
private theorem twoPhase_var_rate_le {load w m₁ m₂ : ℝ} (hld : 0 ≤ load) (hw0 : 0 < w)
    (hw1 : w < 1) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    let μ := w * m₁ + (1 - w) * m₂
    2 * (m₁ ^ 2 * (w * load / μ) + m₂ ^ 2 * ((1 - w) * load / μ))
      ≤ 2 * (load * m₁ + load * m₂) := by
  intro μ
  have hμ : 0 < μ := by dsimp only [μ]; nlinarith
  have h1 : m₁ * (w * load / μ) + m₂ * ((1 - w) * load / μ) = load :=
    twoPhase_load_identity hw0 hw1 hm₁ hm₂
  have hr1 : 0 ≤ m₁ * (w * load / μ) := by positivity
  have hr2 : 0 ≤ m₂ * ((1 - w) * load / μ) := by positivity
  have hbd : m₁ ^ 2 * (w * load / μ) + m₂ ^ 2 * ((1 - w) * load / μ)
      ≤ (m₁ + m₂) * (m₁ * (w * load / μ) + m₂ * ((1 - w) * load / μ)) := by nlinarith
  rw [h1] at hbd; linarith

open QueueModulation (ratio ratio_mem factor factor_pos factor_measurable modulation_le
  Separate separate_of_disjoint)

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
    {L_cap R_cap : HyperSpace H R → ℤ → ℝ} {E_load E_rate : ℝ}
    (hL_nn : ∀ θ m, 0 ≤ L_cap θ m) (hR_nn : ∀ θ m, 0 ≤ R_cap θ m)
    (hEl : 0 ≤ E_load) (hEr : 0 ≤ E_rate)
    (Z : ℤ → HyperSpace H R → ℝ)
    (hmZ : ∀ m, Measurable (Z m))
    (hZ : ∀ m, HasLaw (Z m) (gaussianReal 0 1) hyperMeasure)
    (hL_le : ∀ θ m u, load θ m u ≤ factor (Z m θ) * L_cap θ m)
    (hR_le : ∀ θ m, L_cap θ m * (mean₁ θ m)⁻¹ + L_cap θ m * (mean₂ θ m)⁻¹ ≤ R_cap θ m)
    (hL_m : ∀ m, Measurable fun θ => L_cap θ m) (hR_m : ∀ m, Measurable fun θ => R_cap θ m)
    (hL_ind : ∀ m, Separate Ssw (Z m) (fun θ => L_cap θ m))
    (hR_ind : ∀ m, Separate Ssw (Z m) (fun θ => R_cap θ m))
    (hL_int : ∀ m, ∫⁻ θ, ENNReal.ofReal (L_cap θ m) ∂hyperMeasure ≤ ENNReal.ofReal E_load)
    (hR_int : ∀ m, ∫⁻ θ, ENNReal.ofReal (R_cap θ m) ∂hyperMeasure ≤ ENNReal.ofReal E_rate)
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
    (L_cap := fun θ m => factor (Z m θ) * L_cap θ m)
    (R_cap := fun θ m => factor (Z m θ) * R_cap θ m)
    (fun θ m => mul_nonneg (factor_pos _).le (hL_nn θ m))
    (fun θ m => mul_nonneg (factor_pos _).le (hR_nn θ m))
    (mul_nonneg ratio_mem.1.le hEl) (mul_nonneg ratio_mem.1.le hEr)
    (fun θ m u => by
      dsimp only [r₁, r₂]
      rw [twoPhase_load_identity (hw_0 θ m) (hw_1 θ m) (hm₁_pos θ m) (hm₂_pos θ m)]
      exact hL_le θ m u)
    (fun θ m u => by
      dsimp only [r₁, r₂]
      exact (twoPhase_rate_sum_le (hld_nn θ m u) (hw_0 θ m) (hw_1 θ m)
        (hm₁_pos θ m) (hm₂_pos θ m)).trans
        ((add_le_add
          (mul_le_mul_of_nonneg_right (hL_le θ m u) (inv_nonneg.mpr (hm₁_pos θ m).le))
          (mul_le_mul_of_nonneg_right (hL_le θ m u) (inv_nonneg.mpr (hm₂_pos θ m).le))).trans
          (by rw [mul_assoc, mul_assoc, ← mul_add]
              exact mul_le_mul_of_nonneg_left (hR_le θ m) (factor_pos _).le)))
    (fun m => (factor_measurable.comp (hmZ m)).mul (hL_m m))
    (fun m => (factor_measurable.comp (hmZ m)).mul (hR_m m))
    (fun m => (hL_ind m).switches) (fun m => (hR_ind m).switches)
    (fun m => (hL_ind m).integrate (hmZ m) (hZ m) (hL_m m) (hL_int m))
    (fun m => (hR_ind m).integrate (hmZ m) (hZ m) (hR_m m) (hR_int m)) hst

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
    (hL_nn : ∀ θ m, 0 ≤ L_cap θ m) (hR_nn : ∀ θ m, 0 ≤ R_cap θ m)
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
    hm_m hm_m hcell₁_m hcell₂_m hlaw₁ hlaw₂ hL_nn hR_nn hEl hEr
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
    hL_m hR_m hL_ind hR_ind hL_int hR_int hst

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

/-- Helper: algebraic simplification of
`c * exp (μ₁ + a₁*X + b₁*g₁) * logNorm (log d + a₂*X) b₂ g₂`. -/
private theorem fp_exp_mul_logNorm {c d μ₁ a₁ a₂ b₁ b₂ X g₁ g₂ : ℝ} (hd : 0 < d) :
    c * Real.exp (μ₁ + a₁ * X + b₁ * g₁) * PathSample.logNorm (Real.log d + a₂ * X) b₂ g₂
      = c * d * Real.exp (μ₁ + (a₁ + a₂) * X + b₁ * g₁ + b₂ * g₂) := by
  unfold PathSample.logNorm
  rw [mul_assoc, ← Real.exp_add,
    show μ₁ + a₁ * X + b₁ * g₁ + (Real.log d + a₂ * X + b₂ * g₂)
      = Real.log d + (μ₁ + (a₁ + a₂) * X + b₁ * g₁ + b₂ * g₂) by ring,
    Real.exp_add, Real.exp_log hd]
  ring

/-- **1. Full-prior `hostPaused` increment & jump-rate bounds** over `unifiedMeasure`. -/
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
  let L_cap : HyperSpace H R → ℤ → ℝ := fun θ m =>
    (1 / 4) * Real.exp (-6 + (3 / 2) * θ (.xiHostOs h) + (2 / 5) * θ (.hostRegimeParam h 0 m))
  let R_cap : HyperSpace H R → ℤ → ℝ := fun θ m =>
    (1 / 4) * 500 * Real.exp (-6 + (9 / 10) * θ (.xiHostOs h)
      + (2 / 5) * θ (.hostRegimeParam h 0 m) + (-2 / 5) * θ (.hostRegimeParam h 4 m))
    + (1 / 4) * (250 / 3) * Real.exp (-6 + (9 / 10) * θ (.xiHostOs h)
      + (2 / 5) * θ (.hostRegimeParam h 0 m) + (-2 / 5) * θ (.hostRegimeParam h 5 m))
  have hL_le_load : ∀ θ m u, PathSample.hostBlockLoad (extractHyper θ) h m u 0 ≤
      factor (θ (.hostRegimeParam h 1 m)) * L_cap θ m := by
    intro θ m u
    unfold PathSample.hostBlockLoad L_cap
    have hsm := softmaxLoad_le_exp (fun j : Fin 2 =>
      if j = 0 then (-7 + (3 / 2) * PathSample.xiOs (extractHyper θ) h
          + (2 / 5) * (extractHyper θ) (.hostRegimeParam h 0 m))
        + sigmoid ((1 / 2) * (extractHyper θ) (.hostRegimeParam h 1 m))
          * Real.tanh (PathSample.hostGP (extractHyper θ) h 0 u)
      else (-65 / 10 + 2 * PathSample.xiNet (extractHyper θ) h
          + (2 / 5) * (extractHyper θ) (.hostRegimeParam h 2 m))
        + sigmoid ((1 / 2) * (extractHyper θ) (.hostRegimeParam h 3 m))
          * Real.tanh (PathSample.hostGP (extractHyper θ) h 1 u)) 0
    have hst1 := modulation_le ((1 / 2) * θ (.hostRegimeParam h 1 m))
      (PathSample.hostGP (extractHyper θ) h 0 u)
    rw [factor, mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (hsm.trans (Real.exp_le_exp.mpr ?_)) (by norm_num)
    simp only [↓reduceIte, PathSample.xiOs, extractHyper, extractHyperCoord, id_eq]
    linarith
  have hL_int : ∀ m, ∫⁻ θ, ENNReal.ofReal (L_cap θ m) ∂hyperMeasure
      ≤ ENNReal.ofReal fpHostPausedLoad := fun m => by
    have hind : IndepFun (fun θ : HyperSpace H R => θ (.xiHostOs h))
        (fun θ : HyperSpace H R => θ (.hostRegimeParam h 0 m)) hyperMeasure :=
      indepFun_hyper_of_disjoint (S := {.xiHostOs h}) (T := {.hostRegimeParam h 0 m})
        (by simp) (f' := fun u => u ⟨.xiHostOs h, rfl⟩)
        (g' := fun v => v ⟨.hostRegimeParam h 0 m, rfl⟩)
        (fun _ => rfl) (fun _ => rfl) (measurable_pi_apply _) (measurable_pi_apply _)
    have hb := fp_lintegral_const_exp_add
      (measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R))
      (measurable_pi_apply (HyperCoord.hostRegimeParam h 0 m : HyperCoord H R)) hind
      (hasLaw_hyperCoord_fp (.hostRegimeParam h 0 m)) (c := 1 / 4) (μ := -6) (a := 3 / 2)
      (b := 2 / 5) (M_X := Real.exp ((3 / 2 : ℝ) ^ 2 / 2)) (by norm_num) (Real.exp_pos _).le
      (le_of_eq (lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp (.xiHostOs h)) (3 / 2)))
    refine hb.trans_eq (congrArg ENNReal.ofReal ?_)
    unfold fpHostPausedLoad; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hR_int : ∀ m, ∫⁻ θ, ENNReal.ofReal (R_cap θ m) ∂hyperMeasure
      ≤ ENNReal.ofReal fpHostPausedRate := fun m => by
    have hterm : ∀ (idx : Fin 18) (c₀ : ℝ), idx ≠ 0 → 0 ≤ c₀ →
        ∫⁻ θ : HyperSpace H R, ENNReal.ofReal ((1 / 4) * c₀ * Real.exp (-6
            + (9 / 10) * θ (.xiHostOs h) + (2 / 5) * θ (.hostRegimeParam h 0 m)
            + (-2 / 5) * θ (.hostRegimeParam h idx m))) ∂hyperMeasure
          ≤ ENNReal.ofReal ((1 / 4) * c₀ * Real.exp (-6 + (9 / 10 : ℝ) ^ 2 / 2
            + (2 / 5 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2)) := fun idx c₀ hne hc₀ => by
      have hind1 : IndepFun (fun θ : HyperSpace H R => θ (.xiHostOs h))
          (fun θ : HyperSpace H R => θ (.hostRegimeParam h 0 m)) hyperMeasure :=
        indepFun_hyper_of_disjoint (S := {.xiHostOs h}) (T := {.hostRegimeParam h 0 m})
          (by simp) (f' := fun u => u ⟨.xiHostOs h, rfl⟩)
          (g' := fun v => v ⟨.hostRegimeParam h 0 m, rfl⟩)
          (fun _ => rfl) (fun _ => rfl) (measurable_pi_apply _) (measurable_pi_apply _)
      have hind2 : IndepFun
          (fun θ : HyperSpace H R => (θ (.xiHostOs h), θ (.hostRegimeParam h 0 m)))
          (fun θ : HyperSpace H R => θ (.hostRegimeParam h idx m)) hyperMeasure :=
        indepFun_hyper_of_disjoint
          (S := {.xiHostOs h, .hostRegimeParam h 0 m}) (T := {.hostRegimeParam h idx m})
          (by rw [Set.disjoint_singleton_right]; simp [hne])
          (f' := fun u => (u ⟨.xiHostOs h, Or.inl rfl⟩, u ⟨.hostRegimeParam h 0 m, Or.inr rfl⟩))
          (g' := fun v => v ⟨.hostRegimeParam h idx m, rfl⟩)
          (fun _ => rfl) (fun _ => rfl)
          ((measurable_pi_apply _).prodMk (measurable_pi_apply _)) (measurable_pi_apply _)
      have hb := fp_lintegral_const_exp_add2
        (measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R))
        (measurable_pi_apply (HyperCoord.hostRegimeParam h 0 m : HyperCoord H R))
        (measurable_pi_apply (HyperCoord.hostRegimeParam h idx m : HyperCoord H R)) hind1 hind2
        (hasLaw_hyperCoord_fp (.hostRegimeParam h 0 m))
        (hasLaw_hyperCoord_fp (.hostRegimeParam h idx m))
        (c := (1 / 4) * c₀) (μ := -6) (a := 9 / 10) (b₁ := 2 / 5) (b₂ := -2 / 5)
        (M_X := Real.exp ((9 / 10 : ℝ) ^ 2 / 2)) (by positivity) (Real.exp_pos _).le
        (le_of_eq (lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp (.xiHostOs h)) (9 / 10)))
      refine hb.trans_eq (congrArg ENNReal.ofReal ?_)
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hrew : ∀ θ, ENNReal.ofReal (R_cap θ m)
        = ENNReal.ofReal ((1 / 4) * 500 * Real.exp (-6 + (9 / 10) * θ (.xiHostOs h)
            + (2 / 5) * θ (.hostRegimeParam h 0 m) + (-2 / 5) * θ (.hostRegimeParam h 4 m)))
          + ENNReal.ofReal ((1 / 4) * (250 / 3) * Real.exp (-6 + (9 / 10) * θ (.xiHostOs h)
            + (2 / 5) * θ (.hostRegimeParam h 0 m) + (-2 / 5) * θ (.hostRegimeParam h 5 m))) :=
      fun θ => ENNReal.ofReal_add (by positivity) (by positivity)
    simp_rw [hrew]
    rw [lintegral_add_left (by fun_prop)]
    calc _ ≤ ENNReal.ofReal ((1 / 4) * 500 * Real.exp (-6 + (9 / 10 : ℝ) ^ 2 / 2
              + (2 / 5 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2))
            + ENNReal.ofReal ((1 / 4) * (250 / 3) * Real.exp (-6 + (9 / 10 : ℝ) ^ 2 / 2
              + (2 / 5 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2)) :=
          add_le_add (hterm 4 500 (by decide) (by norm_num))
            (hterm 5 (250 / 3) (by decide) (by norm_num))
      _ = ENNReal.ofReal fpHostPausedRate := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1
          unfold fpHostPausedRate; ring
  exact fp_twoPhase_inc_and_jump_le (Ssw := Ssw)
    (sw := fun θ => (extractHyper θ) (.swHostCells h))
    (lamSw := fun θ => PathSample.hostSwRate (extractHyper θ) h)
    (sw' := fun v => pausedPath (v ⟨.swHostCells h, Or.inl rfl⟩))
    (lamSw' := fun v => PathSample.logNorm (Real.log (1 / 300)) 1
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
    (fun m => fp_measurable_hostBlockLoad h m 0)
    (fun _ _ _ => mul_nonneg (by norm_num) (softmaxLoad_pos _ 0).le)
    (fun θ m u => (hostBlockLoad_lt_quarter (extractHyper θ) h m u 0).le.trans (by norm_num))
    (fun m => by
      unfold PathSample.hostPauseWeight extractHyper extractHyperCoord; dsimp only
      exact measurable_sigmoid.comp (measurable_const.add (measurable_const.mul
        (measurable_pi_apply (HyperCoord.hostRegimeParam h 6 m : HyperCoord H R)))))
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
    (L_cap := L_cap) (R_cap := R_cap) (E_load := fpHostPausedLoad) (E_rate := fpHostPausedRate)
    (fun _ _ => by dsimp only [L_cap]; positivity) (fun _ _ => by dsimp only [R_cap]; positivity)
    fpHostPausedLoad_nonneg fpHostPausedRate_nonneg
    (fun m θ => θ (.hostRegimeParam h 1 m))
    (fun m => measurable_pi_apply (.hostRegimeParam h 1 m : HyperCoord H R))
    (fun m => hasLaw_hyperCoord_fp (.hostRegimeParam h 1 m)) hL_le_load
    (fun θ m => by
      dsimp only [L_cap, R_cap]
      have h1 := fp_exp_mul_logNorm_inv (c := 1 / 4) (d := 2 / 1000) (μ₁ := -6) (a₁ := 3 / 2)
        (a₂ := 3 / 5) (b₁ := 2 / 5) (b₂ := 2 / 5) (X := θ (.xiHostOs h))
        (g₁ := θ (.hostRegimeParam h 0 m)) (g₂ := θ (.hostRegimeParam h 4 m)) (by norm_num)
      have h2 := fp_exp_mul_logNorm_inv (c := 1 / 4) (d := 12 / 1000) (μ₁ := -6) (a₁ := 3 / 2)
        (a₂ := 3 / 5) (b₁ := 2 / 5) (b₂ := 2 / 5) (X := θ (.xiHostOs h))
        (g₁ := θ (.hostRegimeParam h 0 m)) (g₂ := θ (.hostRegimeParam h 5 m)) (by norm_num)
      unfold PathSample.hostPauseMean₁ PathSample.hostPauseMean₂ PathSample.xiOs
        extractHyper extractHyperCoord; simp only [id_eq]
      rw [h1, h2]; norm_num)
    (fun m => by dsimp only [L_cap]; fun_prop) (fun m => by dsimp only [R_cap]; fun_prop)
    (fun m => separate_of_disjoint (.hostRegimeParam h 1 m) id measurable_id (fun _ => rfl)
      (S := {.xiHostOs h, .hostRegimeParam h 0 m}) (T := Ssw) (by simp [Ssw]) (by simp) (by simp [Ssw])
      (f' := fun u => ENNReal.ofReal ((1 / 4) * Real.exp (-6 + (3 / 2) * u ⟨.xiHostOs h, Or.inl rfl⟩
        + (2 / 5) * u ⟨.hostRegimeParam h 0 m, Or.inr rfl⟩)))
      (fun _ => rfl) (by fun_prop))
    (fun m => separate_of_disjoint (.hostRegimeParam h 1 m) id measurable_id (fun _ => rfl)
      (S := {.xiHostOs h, .hostRegimeParam h 0 m, .hostRegimeParam h 4 m, .hostRegimeParam h 5 m})
      (T := Ssw) (by simp [Ssw]) (by simp) (by simp [Ssw])
      (f' := fun u => ENNReal.ofReal (
        (1 / 4) * 500 * Real.exp (-6 + (9 / 10) * u ⟨.xiHostOs h, Or.inl rfl⟩
          + (2 / 5) * u ⟨.hostRegimeParam h 0 m, Or.inr (Or.inl rfl)⟩
          + (-2 / 5) * u ⟨.hostRegimeParam h 4 m, Or.inr (Or.inr (Or.inl rfl))⟩)
        + (1 / 4) * (250 / 3) * Real.exp (-6 + (9 / 10) * u ⟨.xiHostOs h, Or.inl rfl⟩
          + (2 / 5) * u ⟨.hostRegimeParam h 0 m, Or.inr (Or.inl rfl)⟩
          + (-2 / 5) * u ⟨.hostRegimeParam h 5 m, Or.inr (Or.inr (Or.inr rfl))⟩)))
      (fun _ => rfl) (by fun_prop))
    hL_int hR_int hst

/-- The earlier constant-amplitude estimate follows by dropping the factor. -/
theorem unified_hostPaused_inc_and_jump_le (h : H) {s t : Time} (hst : s ≤ t) :
    (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal
        (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h t
          - PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h s) ∂unifiedMeasure
      ≤ ENNReal.ofReal (fpHostPausedLoad * (t - s)))
    ∧ (unifiedMeasure {p : UnifiedSpace H R |
        PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h s
          < PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h t}
      ≤ ENNReal.ofReal (fpHostPausedRate * (t - s))) := by
  have hq := unified_hostPaused_inc_and_jump_le_modulated (R := R) h hst
  exact ⟨hq.1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left fpHostPausedLoad_nonneg ratio_mem.2.le) (sub_nonneg.mpr hst))),
    hq.2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left fpHostPausedRate_nonneg ratio_mem.2.le) (sub_nonneg.mpr hst)))⟩

/-- **2. Full-prior `mediumStorm` increment & jump-rate bounds** over `unifiedMeasure`. -/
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
  let L_cap : HyperSpace H R → ℤ → ℝ := fun θ m =>
    (1 / 4) * Real.exp (-11 / 2 + 2 * PathSample.xiNet (extractHyper θ) h
      + (2 / 5) * θ (.hostRegimeParam h 2 m))
  let R_cap : HyperSpace H R → ℤ → ℝ := fun θ m =>
    (1 / 4) * 50 * Real.exp (-11 / 2 + (8 / 5) * PathSample.xiNet (extractHyper θ) h
      + (2 / 5) * θ (.hostRegimeParam h 2 m) + (-2 / 5) * θ (.hostRegimeParam h 7 m))
    + (1 / 4) * (50 / 9) * Real.exp (-11 / 2 + (8 / 5) * PathSample.xiNet (extractHyper θ) h
      + (2 / 5) * θ (.hostRegimeParam h 2 m) + (-2 / 5) * θ (.hostRegimeParam h 8 m))
  have hL_le : ∀ θ m u, PathSample.hostBlockLoad (extractHyper θ) h m u 1 ≤
      factor (θ (.hostRegimeParam h 3 m)) * L_cap θ m := by
    intro θ m u; unfold PathSample.hostBlockLoad L_cap
    have hsm := softmaxLoad_le_exp (fun j : Fin 2 =>
      if j = 0 then (-7 + (3 / 2) * PathSample.xiOs (extractHyper θ) h
          + (2 / 5) * (extractHyper θ) (.hostRegimeParam h 0 m))
        + sigmoid ((1 / 2) * (extractHyper θ) (.hostRegimeParam h 1 m))
          * Real.tanh (PathSample.hostGP (extractHyper θ) h 0 u)
      else (-65 / 10 + 2 * PathSample.xiNet (extractHyper θ) h
          + (2 / 5) * (extractHyper θ) (.hostRegimeParam h 2 m))
        + sigmoid ((1 / 2) * (extractHyper θ) (.hostRegimeParam h 3 m))
          * Real.tanh (PathSample.hostGP (extractHyper θ) h 1 u)) 1
    have hst1 := modulation_le ((1 / 2) * (extractHyper θ) (.hostRegimeParam h 3 m))
      (PathSample.hostGP (extractHyper θ) h 1 u)
    rw [factor, mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (hsm.trans (Real.exp_le_exp.mpr ?_)) (by norm_num)
    rw [ite_eq_right (fun h0 => absurd h0 (by decide : (1 : Fin 2) ≠ 0))]
    have hg2 : (extractHyper θ) (.hostRegimeParam h 2 m) = θ (.hostRegimeParam h 2 m) := rfl
    rw [hg2, show (extractHyper θ) (.hostRegimeParam h 3 m) = θ (.hostRegimeParam h 3 m) by rfl] at *
    linarith only [hst1]
  have hL_int : ∀ m, ∫⁻ θ, ENNReal.ofReal (L_cap θ m) ∂hyperMeasure
      ≤ ENNReal.ofReal fpMediumStormLoad := fun m => by
    have hind : IndepFun (fun θ : HyperSpace H R => PathSample.xiNet (extractHyper θ) h)
        (fun θ : HyperSpace H R => θ (.hostRegimeParam h 2 m)) hyperMeasure :=
      indepFun_hyper_of_disjoint (S := {.xiGlobalNet, .xiHostNet h}) (T := {.hostRegimeParam h 2 m})
        (by rw [Set.disjoint_singleton_right]; simp)
        (f' := fun u => (4 / 5) * u ⟨.xiGlobalNet, Or.inl rfl⟩
          + (3 / 5) * u ⟨.xiHostNet h, Or.inr rfl⟩)
        (g' := fun v => v ⟨.hostRegimeParam h 2 m, rfl⟩)
        (fun _ => rfl) (fun _ => rfl) (by fun_prop) (measurable_pi_apply _)
    have hb := fp_lintegral_const_exp_add (fp_measurable_xiNet h)
      (measurable_pi_apply (HyperCoord.hostRegimeParam h 2 m : HyperCoord H R)) hind
      (hasLaw_hyperCoord_fp (.hostRegimeParam h 2 m)) (c := 1 / 4) (μ := -11 / 2) (a := 2)
      (b := 2 / 5) (M_X := Real.exp ((2 : ℝ) ^ 2 / 2)) (by norm_num) (Real.exp_pos _).le
      (le_of_eq (lintegral_exp_xiNet h 2))
    refine hb.trans_eq (congrArg ENNReal.ofReal ?_)
    unfold fpMediumStormLoad; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hR_int : ∀ m, ∫⁻ θ, ENNReal.ofReal (R_cap θ m) ∂hyperMeasure
      ≤ ENNReal.ofReal fpMediumStormRate := fun m => by
    have hterm : ∀ (idx : Fin 18) (c₀ : ℝ), idx ≠ 2 → 0 ≤ c₀ →
        ∫⁻ θ : HyperSpace H R, ENNReal.ofReal ((1 / 4) * c₀ * Real.exp (-11 / 2
            + (8 / 5) * PathSample.xiNet (extractHyper θ) h
            + (2 / 5) * θ (.hostRegimeParam h 2 m)
            + (-2 / 5) * θ (.hostRegimeParam h idx m))) ∂hyperMeasure
          ≤ ENNReal.ofReal ((1 / 4) * c₀ * Real.exp (-11 / 2 + (8 / 5 : ℝ) ^ 2 / 2
            + (2 / 5 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2)) := fun idx c₀ hne hc₀ => by
      have hind1 : IndepFun (fun θ : HyperSpace H R => PathSample.xiNet (extractHyper θ) h)
          (fun θ : HyperSpace H R => θ (.hostRegimeParam h 2 m)) hyperMeasure :=
        indepFun_hyper_of_disjoint (S := {.xiGlobalNet, .xiHostNet h})
          (T := {.hostRegimeParam h 2 m}) (by rw [Set.disjoint_singleton_right]; simp)
          (f' := fun u => (4 / 5) * u ⟨.xiGlobalNet, Or.inl rfl⟩
            + (3 / 5) * u ⟨.xiHostNet h, Or.inr rfl⟩)
          (g' := fun v => v ⟨.hostRegimeParam h 2 m, rfl⟩)
          (fun _ => rfl) (fun _ => rfl) (by fun_prop) (measurable_pi_apply _)
      have hind2 : IndepFun
          (fun θ : HyperSpace H R =>
            (PathSample.xiNet (extractHyper θ) h, θ (.hostRegimeParam h 2 m)))
          (fun θ : HyperSpace H R => θ (.hostRegimeParam h idx m)) hyperMeasure :=
        indepFun_hyper_of_disjoint
          (S := {.xiGlobalNet, .xiHostNet h, .hostRegimeParam h 2 m})
          (T := {.hostRegimeParam h idx m}) (by rw [Set.disjoint_singleton_right]; simp [hne])
          (f' := fun u => ((4 / 5) * u ⟨.xiGlobalNet, Or.inl rfl⟩
            + (3 / 5) * u ⟨.xiHostNet h, Or.inr (Or.inl rfl)⟩,
            u ⟨.hostRegimeParam h 2 m, Or.inr (Or.inr rfl)⟩))
          (g' := fun v => v ⟨.hostRegimeParam h idx m, rfl⟩)
          (fun _ => rfl) (fun _ => rfl)
          ((by fun_prop : Measurable _).prodMk (measurable_pi_apply _)) (measurable_pi_apply _)
      have hb := fp_lintegral_const_exp_add2 (fp_measurable_xiNet h)
        (measurable_pi_apply (HyperCoord.hostRegimeParam h 2 m : HyperCoord H R))
        (measurable_pi_apply (HyperCoord.hostRegimeParam h idx m : HyperCoord H R)) hind1 hind2
        (hasLaw_hyperCoord_fp (.hostRegimeParam h 2 m))
        (hasLaw_hyperCoord_fp (.hostRegimeParam h idx m))
        (c := (1 / 4) * c₀) (μ := -11 / 2) (a := 8 / 5) (b₁ := 2 / 5) (b₂ := -2 / 5)
        (M_X := Real.exp ((8 / 5 : ℝ) ^ 2 / 2)) (by positivity) (Real.exp_pos _).le
        (le_of_eq (lintegral_exp_xiNet h (8 / 5)))
      refine hb.trans_eq (congrArg ENNReal.ofReal ?_)
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hrew : ∀ θ, ENNReal.ofReal (R_cap θ m)
        = ENNReal.ofReal ((1 / 4) * 50 * Real.exp (-11 / 2
            + (8 / 5) * PathSample.xiNet (extractHyper θ) h
            + (2 / 5) * θ (.hostRegimeParam h 2 m) + (-2 / 5) * θ (.hostRegimeParam h 7 m)))
          + ENNReal.ofReal ((1 / 4) * (50 / 9) * Real.exp (-11 / 2
            + (8 / 5) * PathSample.xiNet (extractHyper θ) h
            + (2 / 5) * θ (.hostRegimeParam h 2 m) + (-2 / 5) * θ (.hostRegimeParam h 8 m))) :=
      fun θ => ENNReal.ofReal_add (by positivity) (by positivity)
    simp_rw [hrew]
    have hm1 : Measurable fun θ : HyperSpace H R =>
        ENNReal.ofReal ((1 / 4) * 50 * Real.exp (-11 / 2
          + (8 / 5) * PathSample.xiNet (extractHyper θ) h
          + (2 / 5) * θ (.hostRegimeParam h 2 m) + (-2 / 5) * θ (.hostRegimeParam h 7 m))) := by
      have := fp_measurable_xiNet (R := R) h; fun_prop
    rw [lintegral_add_left hm1]
    calc _ ≤ ENNReal.ofReal ((1 / 4) * 50 * Real.exp (-11 / 2 + (8 / 5 : ℝ) ^ 2 / 2
              + (2 / 5 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2))
            + ENNReal.ofReal ((1 / 4) * (50 / 9) * Real.exp (-11 / 2 + (8 / 5 : ℝ) ^ 2 / 2
              + (2 / 5 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2)) :=
          add_le_add (hterm 7 50 (by decide) (by norm_num))
            (hterm 8 (50 / 9) (by decide) (by norm_num))
      _ = ENNReal.ofReal fpMediumStormRate := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1
          unfold fpMediumStormRate; ring
  exact fp_twoPhase_inc_and_jump_le (Ssw := Ssw)
    (sw := fun θ => (extractHyper θ) (.swHostCells h))
    (lamSw := fun θ => PathSample.hostSwRate (extractHyper θ) h)
    (sw' := fun v => pausedPath (v ⟨.swHostCells h, Or.inl rfl⟩))
    (lamSw' := fun v => PathSample.logNorm (Real.log (1 / 300)) 1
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
    (fun m => fp_measurable_hostBlockLoad h m 1)
    (fun _ _ _ => mul_nonneg (by norm_num) (softmaxLoad_pos _ 1).le)
    (fun θ m u => (hostBlockLoad_lt_quarter (extractHyper θ) h m u 1).le.trans (by norm_num))
    (fun m => by
      unfold PathSample.hostStormWeight extractHyper extractHyperCoord; dsimp only
      exact measurable_sigmoid.comp ((measurable_const.sub (measurable_const.mul
        (fp_measurable_xiNet h))).add (measurable_const.mul
        (measurable_pi_apply (HyperCoord.hostRegimeParam h 9 m : HyperCoord H R)))))
    (fun _ _ => sigmoid_pos _) (fun _ _ => sigmoid_lt_one _)
    (fun m => by
      unfold PathSample.hostStormMean₁ PathSample.logNorm extractHyper extractHyperCoord
      have := fp_measurable_xiNet (R := R) h; dsimp only; fun_prop)
    (fun m => by
      unfold PathSample.hostStormMean₂ PathSample.logNorm extractHyper extractHyperCoord
      have := fp_measurable_xiNet (R := R) h; dsimp only; fun_prop)
    (fun _ _ => PathSample.logNorm_pos _ _ _) (fun _ _ => PathSample.logNorm_pos _ _ _)
    (cell₁ := fun ω m => ω (.hostStormCells h 0 m))
    (cell₂ := fun ω m => ω (.hostStormCells h 1 m))
    (fun m => measurable_pi_apply (DynCoord.hostStormCells h 0 m : DynCoord H R))
    (fun m => measurable_pi_apply (DynCoord.hostStormCells h 1 m : DynCoord H R))
    (fun m => hasLaw_dynCoord_fp (.hostStormCells h 0 m))
    (fun m => hasLaw_dynCoord_fp (.hostStormCells h 1 m))
    (L_cap := L_cap) (R_cap := R_cap) (E_load := fpMediumStormLoad) (E_rate := fpMediumStormRate)
    (fun _ _ => by dsimp only [L_cap]; positivity) (fun _ _ => by dsimp only [R_cap]; positivity)
    fpMediumStormLoad_nonneg fpMediumStormRate_nonneg
    (fun m θ => θ (.hostRegimeParam h 3 m))
    (fun m => measurable_pi_apply (.hostRegimeParam h 3 m : HyperCoord H R))
    (fun m => hasLaw_hyperCoord_fp (.hostRegimeParam h 3 m)) hL_le
    (fun θ m => by
      dsimp only [L_cap, R_cap]
      have h1 := fp_exp_mul_logNorm_inv (c := 1 / 4) (d := 20 / 1000) (μ₁ := -11 / 2) (a₁ := 2)
        (a₂ := 2 / 5) (b₁ := 2 / 5) (b₂ := 2 / 5) (X := PathSample.xiNet (extractHyper θ) h)
        (g₁ := θ (.hostRegimeParam h 2 m)) (g₂ := θ (.hostRegimeParam h 7 m)) (by norm_num)
      have h2 := fp_exp_mul_logNorm_inv (c := 1 / 4) (d := 180 / 1000) (μ₁ := -11 / 2) (a₁ := 2)
        (a₂ := 2 / 5) (b₁ := 2 / 5) (b₂ := 2 / 5) (X := PathSample.xiNet (extractHyper θ) h)
        (g₁ := θ (.hostRegimeParam h 2 m)) (g₂ := θ (.hostRegimeParam h 8 m)) (by norm_num)
      unfold PathSample.hostStormMean₁ PathSample.hostStormMean₂
      change (1 / 4) * Real.exp (-11 / 2 + 2 * PathSample.xiNet (extractHyper θ) h
            + (2 / 5) * θ (.hostRegimeParam h 2 m))
          * (PathSample.logNorm
              (Real.log (20 / 1000) + (2 / 5) * PathSample.xiNet (extractHyper θ) h)
            (2 / 5) (θ (.hostRegimeParam h 7 m)))⁻¹
        + (1 / 4) * Real.exp (-11 / 2 + 2 * PathSample.xiNet (extractHyper θ) h
            + (2 / 5) * θ (.hostRegimeParam h 2 m))
          * (PathSample.logNorm
              (Real.log (180 / 1000) + (2 / 5) * PathSample.xiNet (extractHyper θ) h)
            (2 / 5) (θ (.hostRegimeParam h 8 m)))⁻¹ ≤ _
      rw [h1, h2]; norm_num)
    (fun m => by dsimp only [L_cap]; have := fp_measurable_xiNet (R := R) h; fun_prop)
    (fun m => by dsimp only [R_cap]; have := fp_measurable_xiNet (R := R) h; fun_prop)
    (fun m => separate_of_disjoint (.hostRegimeParam h 3 m) id measurable_id (fun _ => rfl)
      (S := {.xiGlobalNet, .xiHostNet h, .hostRegimeParam h 2 m}) (T := Ssw) (by simp [Ssw]) (by simp) (by simp [Ssw])
      (f' := fun u => ENNReal.ofReal ((1 / 4) * Real.exp (-11 / 2
        + 2 * ((4 / 5) * u ⟨.xiGlobalNet, Or.inl rfl⟩
          + (3 / 5) * u ⟨.xiHostNet h, Or.inr (Or.inl rfl)⟩)
        + (2 / 5) * u ⟨.hostRegimeParam h 2 m, Or.inr (Or.inr rfl)⟩)))
      (fun _ => rfl) (by fun_prop))
    (fun m => separate_of_disjoint (.hostRegimeParam h 3 m) id measurable_id (fun _ => rfl)
      (S := {.xiGlobalNet, .xiHostNet h, .hostRegimeParam h 2 m, .hostRegimeParam h 7 m,
        .hostRegimeParam h 8 m}) (T := Ssw) (by simp [Ssw]) (by simp) (by simp [Ssw])
      (f' := fun u => ENNReal.ofReal (
        (1 / 4) * 50 * Real.exp (-11 / 2
          + (8 / 5) * ((4 / 5) * u ⟨.xiGlobalNet, Or.inl rfl⟩
            + (3 / 5) * u ⟨.xiHostNet h, Or.inr (Or.inl rfl)⟩)
          + (2 / 5) * u ⟨.hostRegimeParam h 2 m, Or.inr (Or.inr (Or.inl rfl))⟩
          + (-2 / 5) * u ⟨.hostRegimeParam h 7 m, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩)
        + (1 / 4) * (50 / 9) * Real.exp (-11 / 2
          + (8 / 5) * ((4 / 5) * u ⟨.xiGlobalNet, Or.inl rfl⟩
            + (3 / 5) * u ⟨.xiHostNet h, Or.inr (Or.inl rfl)⟩)
          + (2 / 5) * u ⟨.hostRegimeParam h 2 m, Or.inr (Or.inr (Or.inl rfl))⟩
          + (-2 / 5) * u ⟨.hostRegimeParam h 8 m, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩)))
      (fun _ => rfl) (by fun_prop))
    hL_int hR_int hst

/-- The earlier constant-amplitude estimate follows by dropping the factor. -/
theorem unified_mediumStorm_inc_and_jump_le (h : H) {s t : Time} (hst : s ≤ t) :
    (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal
        (PathSample.mediumStorm (extractHyper p.1) (extractDyn p.2) h t
          - PathSample.mediumStorm (extractHyper p.1) (extractDyn p.2) h s) ∂unifiedMeasure
      ≤ ENNReal.ofReal (fpMediumStormLoad * (t - s)))
    ∧ (unifiedMeasure {p : UnifiedSpace H R |
        PathSample.mediumStorm (extractHyper p.1) (extractDyn p.2) h s
          < PathSample.mediumStorm (extractHyper p.1) (extractDyn p.2) h t}
      ≤ ENNReal.ofReal (fpMediumStormRate * (t - s))) := by
  have hq := unified_mediumStorm_inc_and_jump_le_modulated (R := R) h hst
  exact ⟨hq.1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left fpMediumStormLoad_nonneg ratio_mem.2.le) (sub_nonneg.mpr hst))),
    hq.2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left fpMediumStormRate_nonneg ratio_mem.2.le) (sub_nonneg.mpr hst)))⟩

/-- **3. Full-prior `linkPaused` increment & jump-rate bounds** over `unifiedMeasure`. -/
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
  let L_cap : HyperSpace H R → ℤ → ℝ := fun θ m =>
    (1 / 4) * Real.exp (-5 + (7 / 5) * PathSample.xiPairNet (extractHyper θ) i j
      + (2 / 5) * θ (.linkRegimeParam i j 0 m))
  let R_cap : HyperSpace H R → ℤ → ℝ := fun θ m =>
    (1 / 4) * 100 * Real.exp (-5 + 1 * PathSample.xiPairNet (extractHyper θ) i j
      + (2 / 5) * θ (.linkRegimeParam i j 0 m) + (-2 / 5) * θ (.linkRegimeParam i j 4 m))
    + (1 / 4) * 20 * Real.exp (-5 + 1 * PathSample.xiPairNet (extractHyper θ) i j
      + (2 / 5) * θ (.linkRegimeParam i j 0 m) + (-2 / 5) * θ (.linkRegimeParam i j 5 m))
  have hL_le : ∀ θ m u, PathSample.linkBlockLoad (extractHyper θ) i j m u 0 ≤
      factor (θ (.linkRegimeParam i j 1 m)) * L_cap θ m := by
    intro θ m u; unfold PathSample.linkBlockLoad L_cap
    have hsm := softmaxLoad_le_exp (fun l : Fin 2 =>
      if l = 0 then (-6 + (7 / 5) * PathSample.xiPairNet (extractHyper θ) i j
          + (2 / 5) * (extractHyper θ) (.linkRegimeParam i j 0 m))
        + sigmoid ((1 / 2) * (extractHyper θ) (.linkRegimeParam i j 1 m))
          * Real.tanh (PathSample.linkGP (extractHyper θ) i j 0 u)
      else (-7 + 2 * PathSample.xiPairNet (extractHyper θ) i j
          + (2 / 5) * (extractHyper θ) (.linkRegimeParam i j 2 m))
        + sigmoid ((1 / 2) * (extractHyper θ) (.linkRegimeParam i j 3 m))
          * Real.tanh (PathSample.linkGP (extractHyper θ) i j 1 u)) 0
    have hst1 := modulation_le ((1 / 2) * θ (.linkRegimeParam i j 1 m))
      (PathSample.linkGP (extractHyper θ) i j 0 u)
    rw [factor, mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (hsm.trans (Real.exp_le_exp.mpr ?_)) (by norm_num)
    simp only [↓reduceIte, extractHyper, extractHyperCoord, id_eq]; linarith
  have hL_int : ∀ m, ∫⁻ θ, ENNReal.ofReal (L_cap θ m) ∂hyperMeasure
      ≤ ENNReal.ofReal fpLinkPausedLoad := fun m => by
    have hind : IndepFun (fun θ : HyperSpace H R => PathSample.xiPairNet (extractHyper θ) i j)
        (fun θ : HyperSpace H R => θ (.linkRegimeParam i j 0 m)) hyperMeasure :=
      indepFun_hyper_of_disjoint (S := {.xiGlobalNet, .xiHostNet i, .xiHostNet j})
        (T := {.linkRegimeParam i j 0 m}) (by rw [Set.disjoint_singleton_right]; simp)
        (f' := fun u => max
          ((4 / 5) * u ⟨.xiGlobalNet, Or.inl rfl⟩
            + (3 / 5) * u ⟨.xiHostNet i, Or.inr (Or.inl rfl)⟩)
          ((4 / 5) * u ⟨.xiGlobalNet, Or.inl rfl⟩
            + (3 / 5) * u ⟨.xiHostNet j, Or.inr (Or.inr rfl)⟩))
        (g' := fun v => v ⟨.linkRegimeParam i j 0 m, rfl⟩)
        (fun _ => rfl) (fun _ => rfl) (by fun_prop) (measurable_pi_apply _)
    have hb := fp_lintegral_const_exp_add (fp_measurable_xiPairNet i j)
      (measurable_pi_apply (HyperCoord.linkRegimeParam i j 0 m : HyperCoord H R)) hind
      (hasLaw_hyperCoord_fp (.linkRegimeParam i j 0 m)) (c := 1 / 4) (μ := -5) (a := 7 / 5)
      (b := 2 / 5) (M_X := 2 * Real.exp ((7 / 5 : ℝ) ^ 2 / 2)) (by norm_num) (by positivity)
      (lintegral_exp_xiPairNet_le i j (7 / 5))
    refine hb.trans_eq (congrArg ENNReal.ofReal ?_)
    unfold fpLinkPausedLoad
    rw [show (1 / 4 : ℝ) * (2 * Real.exp ((7 / 5 : ℝ) ^ 2 / 2))
        * Real.exp (-5 + (2 / 5 : ℝ) ^ 2 / 2)
      = (1 / 2) * (Real.exp ((7 / 5 : ℝ) ^ 2 / 2) * Real.exp (-5 + (2 / 5 : ℝ) ^ 2 / 2)) by ring,
      ← Real.exp_add]
    congr 2; ring
  have hR_int : ∀ m, ∫⁻ θ, ENNReal.ofReal (R_cap θ m) ∂hyperMeasure
      ≤ ENNReal.ofReal fpLinkPausedRate := fun m => by
    have hterm : ∀ (idx : Fin 30) (c₀ : ℝ), idx ≠ 0 → 0 ≤ c₀ →
        ∫⁻ θ : HyperSpace H R, ENNReal.ofReal ((1 / 4) * c₀ * Real.exp (-5
            + 1 * PathSample.xiPairNet (extractHyper θ) i j
            + (2 / 5) * θ (.linkRegimeParam i j 0 m)
            + (-2 / 5) * θ (.linkRegimeParam i j idx m))) ∂hyperMeasure
          ≤ ENNReal.ofReal ((1 / 2) * c₀ * Real.exp (-5 + (1 : ℝ) ^ 2 / 2
            + (2 / 5 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2)) := fun idx c₀ hne hc₀ => by
      have hind1 : IndepFun (fun θ : HyperSpace H R => PathSample.xiPairNet (extractHyper θ) i j)
          (fun θ : HyperSpace H R => θ (.linkRegimeParam i j 0 m)) hyperMeasure :=
        indepFun_hyper_of_disjoint (S := {.xiGlobalNet, .xiHostNet i, .xiHostNet j})
          (T := {.linkRegimeParam i j 0 m}) (by rw [Set.disjoint_singleton_right]; simp)
          (f' := fun u => max
            ((4 / 5) * u ⟨.xiGlobalNet, Or.inl rfl⟩
              + (3 / 5) * u ⟨.xiHostNet i, Or.inr (Or.inl rfl)⟩)
            ((4 / 5) * u ⟨.xiGlobalNet, Or.inl rfl⟩
              + (3 / 5) * u ⟨.xiHostNet j, Or.inr (Or.inr rfl)⟩))
          (g' := fun v => v ⟨.linkRegimeParam i j 0 m, rfl⟩)
          (fun _ => rfl) (fun _ => rfl) (by fun_prop) (measurable_pi_apply _)
      have hind2 : IndepFun
          (fun θ : HyperSpace H R =>
            (PathSample.xiPairNet (extractHyper θ) i j, θ (.linkRegimeParam i j 0 m)))
          (fun θ : HyperSpace H R => θ (.linkRegimeParam i j idx m)) hyperMeasure :=
        indepFun_hyper_of_disjoint
          (S := {.xiGlobalNet, .xiHostNet i, .xiHostNet j, .linkRegimeParam i j 0 m})
          (T := {.linkRegimeParam i j idx m}) (by rw [Set.disjoint_singleton_right]; simp [hne])
          (f' := fun u => (max
            ((4 / 5) * u ⟨.xiGlobalNet, Or.inl rfl⟩
              + (3 / 5) * u ⟨.xiHostNet i, Or.inr (Or.inl rfl)⟩)
            ((4 / 5) * u ⟨.xiGlobalNet, Or.inl rfl⟩
              + (3 / 5) * u ⟨.xiHostNet j, Or.inr (Or.inr (Or.inl rfl))⟩),
            u ⟨.linkRegimeParam i j 0 m, Or.inr (Or.inr (Or.inr rfl))⟩))
          (g' := fun v => v ⟨.linkRegimeParam i j idx m, rfl⟩)
          (fun _ => rfl) (fun _ => rfl)
          ((by fun_prop : Measurable _).prodMk (measurable_pi_apply _)) (measurable_pi_apply _)
      have hb := fp_lintegral_const_exp_add2 (fp_measurable_xiPairNet i j)
        (measurable_pi_apply (HyperCoord.linkRegimeParam i j 0 m : HyperCoord H R))
        (measurable_pi_apply (HyperCoord.linkRegimeParam i j idx m : HyperCoord H R)) hind1 hind2
        (hasLaw_hyperCoord_fp (.linkRegimeParam i j 0 m))
        (hasLaw_hyperCoord_fp (.linkRegimeParam i j idx m))
        (c := (1 / 4) * c₀) (μ := -5) (a := 1) (b₁ := 2 / 5) (b₂ := -2 / 5)
        (M_X := 2 * Real.exp ((1 : ℝ) ^ 2 / 2)) (by positivity) (by positivity)
        (lintegral_exp_xiPairNet_le i j 1)
      refine hb.trans_eq (congrArg ENNReal.ofReal ?_)
      rw [show (1 / 4 : ℝ) * c₀ * (2 * Real.exp ((1 : ℝ) ^ 2 / 2))
          * Real.exp (-5 + (2 / 5 : ℝ) ^ 2 / 2 + (-2 / 5 : ℝ) ^ 2 / 2)
        = (1 / 2) * c₀ * (Real.exp ((1 : ℝ) ^ 2 / 2)
          * Real.exp (-5 + (2 / 5 : ℝ) ^ 2 / 2 + (-2 / 5 : ℝ) ^ 2 / 2)) by ring,
        ← Real.exp_add]
      congr 2; ring
    have hrew : ∀ θ, ENNReal.ofReal (R_cap θ m)
        = ENNReal.ofReal ((1 / 4) * 100 * Real.exp (-5
            + 1 * PathSample.xiPairNet (extractHyper θ) i j
            + (2 / 5) * θ (.linkRegimeParam i j 0 m) + (-2 / 5) * θ (.linkRegimeParam i j 4 m)))
          + ENNReal.ofReal ((1 / 4) * 20 * Real.exp (-5
            + 1 * PathSample.xiPairNet (extractHyper θ) i j
            + (2 / 5) * θ (.linkRegimeParam i j 0 m) + (-2 / 5) * θ (.linkRegimeParam i j 5 m))) :=
      fun θ => ENNReal.ofReal_add (by positivity) (by positivity)
    simp_rw [hrew]
    have hm1 : Measurable fun θ : HyperSpace H R =>
        ENNReal.ofReal ((1 / 4) * 100 * Real.exp (-5
          + 1 * PathSample.xiPairNet (extractHyper θ) i j
          + (2 / 5) * θ (.linkRegimeParam i j 0 m) + (-2 / 5) * θ (.linkRegimeParam i j 4 m))) := by
      have := fp_measurable_xiPairNet (R := R) i j; fun_prop
    rw [lintegral_add_left hm1]
    calc _ ≤ ENNReal.ofReal ((1 / 2) * 100 * Real.exp (-5 + (1 : ℝ) ^ 2 / 2
              + (2 / 5 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2))
            + ENNReal.ofReal ((1 / 2) * 20 * Real.exp (-5 + (1 : ℝ) ^ 2 / 2
              + (2 / 5 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2)) :=
          add_le_add (hterm 4 100 (by decide) (by norm_num))
            (hterm 5 20 (by decide) (by norm_num))
      _ = ENNReal.ofReal fpLinkPausedRate := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1
          unfold fpLinkPausedRate; ring
  exact fp_twoPhase_inc_and_jump_le (Ssw := Ssw)
    (sw := fun θ => (extractHyper θ) (.swLinkCells i j))
    (lamSw := fun θ => PathSample.linkSwRate (extractHyper θ) i j)
    (sw' := fun v => pausedPath (v ⟨.swLinkCells i j, Or.inl rfl⟩))
    (lamSw' := fun v => PathSample.logNorm (Real.log (1 / 300)) 1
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
    (fun m => fp_measurable_linkBlockLoad i j m 0)
    (fun _ _ _ => mul_nonneg (by norm_num) (softmaxLoad_pos _ 0).le)
    (fun θ m u => (linkBlockLoad_lt_quarter (extractHyper θ) i j m u 0).le.trans (by norm_num))
    (fun m => by
      unfold PathSample.linkPauseWeight extractHyper extractHyperCoord; dsimp only
      exact measurable_sigmoid.comp (measurable_const.add (measurable_const.mul
        (measurable_pi_apply (HyperCoord.linkRegimeParam i j 6 m : HyperCoord H R)))))
    (fun _ _ => sigmoid_pos _) (fun _ _ => sigmoid_lt_one _)
    (fun m => by
      unfold PathSample.linkPauseMean₁ PathSample.logNorm extractHyper extractHyperCoord
      have := fp_measurable_xiPairNet (R := R) i j; dsimp only; fun_prop)
    (fun m => by
      unfold PathSample.linkPauseMean₂ PathSample.logNorm extractHyper extractHyperCoord
      have := fp_measurable_xiPairNet (R := R) i j; dsimp only; fun_prop)
    (fun _ _ => PathSample.logNorm_pos _ _ _) (fun _ _ => PathSample.logNorm_pos _ _ _)
    (cell₁ := fun ω m => ω (.linkPauseCells i j 0 m))
    (cell₂ := fun ω m => ω (.linkPauseCells i j 1 m))
    (fun m => measurable_pi_apply (DynCoord.linkPauseCells i j 0 m : DynCoord H R))
    (fun m => measurable_pi_apply (DynCoord.linkPauseCells i j 1 m : DynCoord H R))
    (fun m => hasLaw_dynCoord_fp (.linkPauseCells i j 0 m))
    (fun m => hasLaw_dynCoord_fp (.linkPauseCells i j 1 m))
    (L_cap := L_cap) (R_cap := R_cap) (E_load := fpLinkPausedLoad) (E_rate := fpLinkPausedRate)
    (fun _ _ => by dsimp only [L_cap]; positivity) (fun _ _ => by dsimp only [R_cap]; positivity)
    fpLinkPausedLoad_nonneg fpLinkPausedRate_nonneg
    (fun m θ => θ (.linkRegimeParam i j 1 m))
    (fun m => measurable_pi_apply (.linkRegimeParam i j 1 m : HyperCoord H R))
    (fun m => hasLaw_hyperCoord_fp (.linkRegimeParam i j 1 m)) hL_le
    (fun θ m => by
      dsimp only [L_cap, R_cap]
      have h1 := fp_exp_mul_logNorm_inv (c := 1 / 4) (d := 10 / 1000) (μ₁ := -5) (a₁ := 7 / 5)
        (a₂ := 2 / 5) (b₁ := 2 / 5) (b₂ := 2 / 5) (X := PathSample.xiPairNet (extractHyper θ) i j)
        (g₁ := θ (.linkRegimeParam i j 0 m)) (g₂ := θ (.linkRegimeParam i j 4 m)) (by norm_num)
      have h2 := fp_exp_mul_logNorm_inv (c := 1 / 4) (d := 50 / 1000) (μ₁ := -5) (a₁ := 7 / 5)
        (a₂ := 2 / 5) (b₁ := 2 / 5) (b₂ := 2 / 5) (X := PathSample.xiPairNet (extractHyper θ) i j)
        (g₁ := θ (.linkRegimeParam i j 0 m)) (g₂ := θ (.linkRegimeParam i j 5 m)) (by norm_num)
      unfold PathSample.linkPauseMean₁ PathSample.linkPauseMean₂
      change (1 / 4) * Real.exp (-5 + (7 / 5) * PathSample.xiPairNet (extractHyper θ) i j
            + (2 / 5) * θ (.linkRegimeParam i j 0 m))
          * (PathSample.logNorm (Real.log (10 / 1000)
              + (2 / 5) * PathSample.xiPairNet (extractHyper θ) i j)
            (2 / 5) (θ (.linkRegimeParam i j 4 m)))⁻¹
        + (1 / 4) * Real.exp (-5 + (7 / 5) * PathSample.xiPairNet (extractHyper θ) i j
            + (2 / 5) * θ (.linkRegimeParam i j 0 m))
          * (PathSample.logNorm (Real.log (50 / 1000)
              + (2 / 5) * PathSample.xiPairNet (extractHyper θ) i j)
            (2 / 5) (θ (.linkRegimeParam i j 5 m)))⁻¹ ≤ _
      rw [h1, h2]; norm_num)
    (fun m => by dsimp only [L_cap]; have := fp_measurable_xiPairNet (R := R) i j; fun_prop)
    (fun m => by dsimp only [R_cap]; have := fp_measurable_xiPairNet (R := R) i j; fun_prop)
    (fun m => separate_of_disjoint (.linkRegimeParam i j 1 m) id measurable_id (fun _ => rfl)
      (S := {.xiGlobalNet, .xiHostNet i, .xiHostNet j, .linkRegimeParam i j 0 m})
      (T := Ssw) (by simp [Ssw]) (by simp) (by simp [Ssw])
      (f' := fun u => ENNReal.ofReal ((1 / 4) * Real.exp (-5
        + (7 / 5) * max
          ((4 / 5) * u ⟨.xiGlobalNet, Or.inl rfl⟩
            + (3 / 5) * u ⟨.xiHostNet i, Or.inr (Or.inl rfl)⟩)
          ((4 / 5) * u ⟨.xiGlobalNet, Or.inl rfl⟩
            + (3 / 5) * u ⟨.xiHostNet j, Or.inr (Or.inr (Or.inl rfl))⟩)
        + (2 / 5) * u ⟨.linkRegimeParam i j 0 m, Or.inr (Or.inr (Or.inr rfl))⟩)))
      (fun _ => rfl) (by fun_prop))
    (fun m => separate_of_disjoint (.linkRegimeParam i j 1 m) id measurable_id (fun _ => rfl)
      (S := {.xiGlobalNet, .xiHostNet i, .xiHostNet j, .linkRegimeParam i j 0 m,
        .linkRegimeParam i j 4 m, .linkRegimeParam i j 5 m}) (T := Ssw) (by simp [Ssw]) (by simp) (by simp [Ssw])
      (f' := fun u => ENNReal.ofReal (
        (1 / 4) * 100 * Real.exp (-5
          + 1 * max
            ((4 / 5) * u ⟨.xiGlobalNet, Or.inl rfl⟩
              + (3 / 5) * u ⟨.xiHostNet i, Or.inr (Or.inl rfl)⟩)
            ((4 / 5) * u ⟨.xiGlobalNet, Or.inl rfl⟩
              + (3 / 5) * u ⟨.xiHostNet j, Or.inr (Or.inr (Or.inl rfl))⟩)
          + (2 / 5) * u ⟨.linkRegimeParam i j 0 m, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
          + (-2 / 5) * u ⟨.linkRegimeParam i j 4 m,
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩)
        + (1 / 4) * 20 * Real.exp (-5
          + 1 * max
            ((4 / 5) * u ⟨.xiGlobalNet, Or.inl rfl⟩
              + (3 / 5) * u ⟨.xiHostNet i, Or.inr (Or.inl rfl)⟩)
            ((4 / 5) * u ⟨.xiGlobalNet, Or.inl rfl⟩
              + (3 / 5) * u ⟨.xiHostNet j, Or.inr (Or.inr (Or.inl rfl))⟩)
          + (2 / 5) * u ⟨.linkRegimeParam i j 0 m, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
          + (-2 / 5) * u ⟨.linkRegimeParam i j 5 m,
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩)))
      (fun _ => rfl) (by fun_prop))
    hL_int hR_int hst

/-- The earlier constant-amplitude estimate follows by dropping the factor. -/
theorem unified_linkPaused_inc_and_jump_le (i j : H) {s t : Time} (hst : s ≤ t) :
    (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal
        (PathSample.linkPaused (extractHyper p.1) (extractDyn p.2) i j t
          - PathSample.linkPaused (extractHyper p.1) (extractDyn p.2) i j s) ∂unifiedMeasure
      ≤ ENNReal.ofReal (fpLinkPausedLoad * (t - s)))
    ∧ (unifiedMeasure {p : UnifiedSpace H R |
        PathSample.linkPaused (extractHyper p.1) (extractDyn p.2) i j s
          < PathSample.linkPaused (extractHyper p.1) (extractDyn p.2) i j t}
      ≤ ENNReal.ofReal (fpLinkPausedRate * (t - s))) := by
  have hq := unified_linkPaused_inc_and_jump_le_modulated (R := R) i j hst
  exact ⟨hq.1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left fpLinkPausedLoad_nonneg ratio_mem.2.le) (sub_nonneg.mpr hst))),
    hq.2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left fpLinkPausedRate_nonneg ratio_mem.2.le) (sub_nonneg.mpr hst)))⟩

/-- **4. Full-prior `outage` increment & jump-rate bounds** over `unifiedMeasure`. -/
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
  let L_cap : HyperSpace H R → ℤ → ℝ := fun θ m =>
    (1 / 4) * Real.exp (-6 + 2 * PathSample.xiPairNet (extractHyper θ) i j
      + (2 / 5) * θ (.linkRegimeParam i j 2 m))
  let R_cap : HyperSpace H R → ℤ → ℝ := fun θ m =>
    (1 / 4) * (100 / 3) * Real.exp (-6 + (8 / 5) * PathSample.xiPairNet (extractHyper θ) i j
      + (2 / 5) * θ (.linkRegimeParam i j 2 m) + (-2 / 5) * θ (.linkRegimeParam i j 7 m))
    + (1 / 4) * (50 / 11) * Real.exp (-6 + (8 / 5) * PathSample.xiPairNet (extractHyper θ) i j
      + (2 / 5) * θ (.linkRegimeParam i j 2 m) + (-2 / 5) * θ (.linkRegimeParam i j 8 m))
  have hL_le : ∀ θ m u, PathSample.linkBlockLoad (extractHyper θ) i j m u 1 ≤
      factor (θ (.linkRegimeParam i j 3 m)) * L_cap θ m := by
    intro θ m u; unfold PathSample.linkBlockLoad L_cap
    have hsm := softmaxLoad_le_exp (fun l : Fin 2 =>
      if l = 0 then (-6 + (7 / 5) * PathSample.xiPairNet (extractHyper θ) i j
          + (2 / 5) * (extractHyper θ) (.linkRegimeParam i j 0 m))
        + sigmoid ((1 / 2) * (extractHyper θ) (.linkRegimeParam i j 1 m))
          * Real.tanh (PathSample.linkGP (extractHyper θ) i j 0 u)
      else (-7 + 2 * PathSample.xiPairNet (extractHyper θ) i j
          + (2 / 5) * (extractHyper θ) (.linkRegimeParam i j 2 m))
        + sigmoid ((1 / 2) * (extractHyper θ) (.linkRegimeParam i j 3 m))
          * Real.tanh (PathSample.linkGP (extractHyper θ) i j 1 u)) 1
    have hst1 := modulation_le ((1 / 2) * (extractHyper θ) (.linkRegimeParam i j 3 m))
      (PathSample.linkGP (extractHyper θ) i j 1 u)
    rw [factor, mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (hsm.trans (Real.exp_le_exp.mpr ?_)) (by norm_num)
    rw [ite_eq_right (fun h0 => absurd h0 (by decide : (1 : Fin 2) ≠ 0))]
    have hg2 : (extractHyper θ) (.linkRegimeParam i j 2 m) = θ (.linkRegimeParam i j 2 m) := rfl
    rw [hg2, show (extractHyper θ) (.linkRegimeParam i j 3 m) = θ (.linkRegimeParam i j 3 m) by rfl] at *
    linarith only [hst1]
  have hL_int : ∀ m, ∫⁻ θ, ENNReal.ofReal (L_cap θ m) ∂hyperMeasure
      ≤ ENNReal.ofReal fpOutageLoad := fun m => by
    have hind : IndepFun (fun θ : HyperSpace H R => PathSample.xiPairNet (extractHyper θ) i j)
        (fun θ : HyperSpace H R => θ (.linkRegimeParam i j 2 m)) hyperMeasure :=
      indepFun_hyper_of_disjoint (S := {.xiGlobalNet, .xiHostNet i, .xiHostNet j})
        (T := {.linkRegimeParam i j 2 m}) (by rw [Set.disjoint_singleton_right]; simp)
        (f' := fun u => max
          ((4 / 5) * u ⟨.xiGlobalNet, Or.inl rfl⟩
            + (3 / 5) * u ⟨.xiHostNet i, Or.inr (Or.inl rfl)⟩)
          ((4 / 5) * u ⟨.xiGlobalNet, Or.inl rfl⟩
            + (3 / 5) * u ⟨.xiHostNet j, Or.inr (Or.inr rfl)⟩))
        (g' := fun v => v ⟨.linkRegimeParam i j 2 m, rfl⟩)
        (fun _ => rfl) (fun _ => rfl) (by fun_prop) (measurable_pi_apply _)
    have hb := fp_lintegral_const_exp_add (fp_measurable_xiPairNet i j)
      (measurable_pi_apply (HyperCoord.linkRegimeParam i j 2 m : HyperCoord H R)) hind
      (hasLaw_hyperCoord_fp (.linkRegimeParam i j 2 m)) (c := 1 / 4) (μ := -6) (a := 2)
      (b := 2 / 5) (M_X := 2 * Real.exp ((2 : ℝ) ^ 2 / 2)) (by norm_num) (by positivity)
      (lintegral_exp_xiPairNet_le i j 2)
    refine hb.trans_eq (congrArg ENNReal.ofReal ?_)
    unfold fpOutageLoad
    rw [show (1 / 4 : ℝ) * (2 * Real.exp ((2 : ℝ) ^ 2 / 2)) * Real.exp (-6 + (2 / 5 : ℝ) ^ 2 / 2)
      = (1 / 2) * (Real.exp ((2 : ℝ) ^ 2 / 2) * Real.exp (-6 + (2 / 5 : ℝ) ^ 2 / 2)) by ring,
      ← Real.exp_add]
    congr 2; ring
  have hR_int : ∀ m, ∫⁻ θ, ENNReal.ofReal (R_cap θ m) ∂hyperMeasure
      ≤ ENNReal.ofReal fpOutageRate := fun m => by
    have hterm : ∀ (idx : Fin 30) (c₀ : ℝ), idx ≠ 2 → 0 ≤ c₀ →
        ∫⁻ θ : HyperSpace H R, ENNReal.ofReal ((1 / 4) * c₀ * Real.exp (-6
            + (8 / 5) * PathSample.xiPairNet (extractHyper θ) i j
            + (2 / 5) * θ (.linkRegimeParam i j 2 m)
            + (-2 / 5) * θ (.linkRegimeParam i j idx m))) ∂hyperMeasure
          ≤ ENNReal.ofReal ((1 / 2) * c₀ * Real.exp (-6 + (8 / 5 : ℝ) ^ 2 / 2
            + (2 / 5 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2)) := fun idx c₀ hne hc₀ => by
      have hind1 : IndepFun (fun θ : HyperSpace H R => PathSample.xiPairNet (extractHyper θ) i j)
          (fun θ : HyperSpace H R => θ (.linkRegimeParam i j 2 m)) hyperMeasure :=
        indepFun_hyper_of_disjoint (S := {.xiGlobalNet, .xiHostNet i, .xiHostNet j})
          (T := {.linkRegimeParam i j 2 m}) (by rw [Set.disjoint_singleton_right]; simp)
          (f' := fun u => max
            ((4 / 5) * u ⟨.xiGlobalNet, Or.inl rfl⟩
              + (3 / 5) * u ⟨.xiHostNet i, Or.inr (Or.inl rfl)⟩)
            ((4 / 5) * u ⟨.xiGlobalNet, Or.inl rfl⟩
              + (3 / 5) * u ⟨.xiHostNet j, Or.inr (Or.inr rfl)⟩))
          (g' := fun v => v ⟨.linkRegimeParam i j 2 m, rfl⟩)
          (fun _ => rfl) (fun _ => rfl) (by fun_prop) (measurable_pi_apply _)
      have hind2 : IndepFun
          (fun θ : HyperSpace H R =>
            (PathSample.xiPairNet (extractHyper θ) i j, θ (.linkRegimeParam i j 2 m)))
          (fun θ : HyperSpace H R => θ (.linkRegimeParam i j idx m)) hyperMeasure :=
        indepFun_hyper_of_disjoint
          (S := {.xiGlobalNet, .xiHostNet i, .xiHostNet j, .linkRegimeParam i j 2 m})
          (T := {.linkRegimeParam i j idx m}) (by rw [Set.disjoint_singleton_right]; simp [hne])
          (f' := fun u => (max
            ((4 / 5) * u ⟨.xiGlobalNet, Or.inl rfl⟩
              + (3 / 5) * u ⟨.xiHostNet i, Or.inr (Or.inl rfl)⟩)
            ((4 / 5) * u ⟨.xiGlobalNet, Or.inl rfl⟩
              + (3 / 5) * u ⟨.xiHostNet j, Or.inr (Or.inr (Or.inl rfl))⟩),
            u ⟨.linkRegimeParam i j 2 m, Or.inr (Or.inr (Or.inr rfl))⟩))
          (g' := fun v => v ⟨.linkRegimeParam i j idx m, rfl⟩)
          (fun _ => rfl) (fun _ => rfl)
          ((by fun_prop : Measurable _).prodMk (measurable_pi_apply _)) (measurable_pi_apply _)
      have hb := fp_lintegral_const_exp_add2 (fp_measurable_xiPairNet i j)
        (measurable_pi_apply (HyperCoord.linkRegimeParam i j 2 m : HyperCoord H R))
        (measurable_pi_apply (HyperCoord.linkRegimeParam i j idx m : HyperCoord H R)) hind1 hind2
        (hasLaw_hyperCoord_fp (.linkRegimeParam i j 2 m))
        (hasLaw_hyperCoord_fp (.linkRegimeParam i j idx m))
        (c := (1 / 4) * c₀) (μ := -6) (a := 8 / 5) (b₁ := 2 / 5) (b₂ := -2 / 5)
        (M_X := 2 * Real.exp ((8 / 5 : ℝ) ^ 2 / 2)) (by positivity) (by positivity)
        (lintegral_exp_xiPairNet_le i j (8 / 5))
      refine hb.trans_eq (congrArg ENNReal.ofReal ?_)
      rw [show (1 / 4 : ℝ) * c₀ * (2 * Real.exp ((8 / 5 : ℝ) ^ 2 / 2))
          * Real.exp (-6 + (2 / 5 : ℝ) ^ 2 / 2 + (-2 / 5 : ℝ) ^ 2 / 2)
        = (1 / 2) * c₀ * (Real.exp ((8 / 5 : ℝ) ^ 2 / 2)
          * Real.exp (-6 + (2 / 5 : ℝ) ^ 2 / 2 + (-2 / 5 : ℝ) ^ 2 / 2)) by ring,
        ← Real.exp_add]
      congr 2; ring
    have hrew : ∀ θ, ENNReal.ofReal (R_cap θ m)
        = ENNReal.ofReal ((1 / 4) * (100 / 3) * Real.exp (-6
            + (8 / 5) * PathSample.xiPairNet (extractHyper θ) i j
            + (2 / 5) * θ (.linkRegimeParam i j 2 m) + (-2 / 5) * θ (.linkRegimeParam i j 7 m)))
          + ENNReal.ofReal ((1 / 4) * (50 / 11) * Real.exp (-6
            + (8 / 5) * PathSample.xiPairNet (extractHyper θ) i j
            + (2 / 5) * θ (.linkRegimeParam i j 2 m) + (-2 / 5) * θ (.linkRegimeParam i j 8 m))) :=
      fun θ => ENNReal.ofReal_add (by positivity) (by positivity)
    simp_rw [hrew]
    have hm1 : Measurable fun θ : HyperSpace H R =>
        ENNReal.ofReal ((1 / 4) * (100 / 3) * Real.exp (-6
          + (8 / 5) * PathSample.xiPairNet (extractHyper θ) i j
          + (2 / 5) * θ (.linkRegimeParam i j 2 m) + (-2 / 5) * θ (.linkRegimeParam i j 7 m))) := by
      have := fp_measurable_xiPairNet (R := R) i j; fun_prop
    rw [lintegral_add_left hm1]
    calc _ ≤ ENNReal.ofReal ((1 / 2) * (100 / 3) * Real.exp (-6 + (8 / 5 : ℝ) ^ 2 / 2
              + (2 / 5 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2))
            + ENNReal.ofReal ((1 / 2) * (50 / 11) * Real.exp (-6 + (8 / 5 : ℝ) ^ 2 / 2
              + (2 / 5 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2)) :=
          add_le_add (hterm 7 (100 / 3) (by decide) (by norm_num))
            (hterm 8 (50 / 11) (by decide) (by norm_num))
      _ = ENNReal.ofReal fpOutageRate := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1
          unfold fpOutageRate; ring
  exact fp_twoPhase_inc_and_jump_le (Ssw := Ssw)
    (sw := fun θ => (extractHyper θ) (.swLinkCells i j))
    (lamSw := fun θ => PathSample.linkSwRate (extractHyper θ) i j)
    (sw' := fun v => pausedPath (v ⟨.swLinkCells i j, Or.inl rfl⟩))
    (lamSw' := fun v => PathSample.logNorm (Real.log (1 / 300)) 1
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
    (fun m => fp_measurable_linkBlockLoad i j m 1)
    (fun _ _ _ => mul_nonneg (by norm_num) (softmaxLoad_pos _ 1).le)
    (fun θ m u => (linkBlockLoad_lt_quarter (extractHyper θ) i j m u 1).le.trans (by norm_num))
    (fun m => by
      unfold PathSample.outageWeight extractHyper extractHyperCoord; dsimp only
      exact measurable_sigmoid.comp ((measurable_const.sub (measurable_const.mul
        (fp_measurable_xiPairNet i j))).add (measurable_const.mul
        (measurable_pi_apply (HyperCoord.linkRegimeParam i j 9 m : HyperCoord H R)))))
    (fun _ _ => sigmoid_pos _) (fun _ _ => sigmoid_lt_one _)
    (fun m => by
      unfold PathSample.outageMean₁ PathSample.logNorm extractHyper extractHyperCoord
      have := fp_measurable_xiPairNet (R := R) i j; dsimp only; fun_prop)
    (fun m => by
      unfold PathSample.outageMean₂ PathSample.logNorm extractHyper extractHyperCoord
      have := fp_measurable_xiPairNet (R := R) i j; dsimp only; fun_prop)
    (fun _ _ => PathSample.logNorm_pos _ _ _) (fun _ _ => PathSample.logNorm_pos _ _ _)
    (cell₁ := fun ω m => ω (.outageCells i j 0 m))
    (cell₂ := fun ω m => ω (.outageCells i j 1 m))
    (fun m => measurable_pi_apply (DynCoord.outageCells i j 0 m : DynCoord H R))
    (fun m => measurable_pi_apply (DynCoord.outageCells i j 1 m : DynCoord H R))
    (fun m => hasLaw_dynCoord_fp (.outageCells i j 0 m))
    (fun m => hasLaw_dynCoord_fp (.outageCells i j 1 m))
    (L_cap := L_cap) (R_cap := R_cap) (E_load := fpOutageLoad) (E_rate := fpOutageRate)
    (fun _ _ => by dsimp only [L_cap]; positivity) (fun _ _ => by dsimp only [R_cap]; positivity)
    fpOutageLoad_nonneg fpOutageRate_nonneg
    (fun m θ => θ (.linkRegimeParam i j 3 m))
    (fun m => measurable_pi_apply (.linkRegimeParam i j 3 m : HyperCoord H R))
    (fun m => hasLaw_hyperCoord_fp (.linkRegimeParam i j 3 m)) hL_le
    (fun θ m => by
      dsimp only [L_cap, R_cap]
      have h1 := fp_exp_mul_logNorm_inv (c := 1 / 4) (d := 30 / 1000) (μ₁ := -6) (a₁ := 2)
        (a₂ := 2 / 5) (b₁ := 2 / 5) (b₂ := 2 / 5) (X := PathSample.xiPairNet (extractHyper θ) i j)
        (g₁ := θ (.linkRegimeParam i j 2 m)) (g₂ := θ (.linkRegimeParam i j 7 m)) (by norm_num)
      have h2 := fp_exp_mul_logNorm_inv (c := 1 / 4) (d := 220 / 1000) (μ₁ := -6) (a₁ := 2)
        (a₂ := 2 / 5) (b₁ := 2 / 5) (b₂ := 2 / 5) (X := PathSample.xiPairNet (extractHyper θ) i j)
        (g₁ := θ (.linkRegimeParam i j 2 m)) (g₂ := θ (.linkRegimeParam i j 8 m)) (by norm_num)
      unfold PathSample.outageMean₁ PathSample.outageMean₂
      change (1 / 4) * Real.exp (-6 + 2 * PathSample.xiPairNet (extractHyper θ) i j
            + (2 / 5) * θ (.linkRegimeParam i j 2 m))
          * (PathSample.logNorm (Real.log (30 / 1000)
              + (2 / 5) * PathSample.xiPairNet (extractHyper θ) i j)
            (2 / 5) (θ (.linkRegimeParam i j 7 m)))⁻¹
        + (1 / 4) * Real.exp (-6 + 2 * PathSample.xiPairNet (extractHyper θ) i j
            + (2 / 5) * θ (.linkRegimeParam i j 2 m))
          * (PathSample.logNorm (Real.log (220 / 1000)
              + (2 / 5) * PathSample.xiPairNet (extractHyper θ) i j)
            (2 / 5) (θ (.linkRegimeParam i j 8 m)))⁻¹ ≤ _
      rw [h1, h2]; norm_num)
    (fun m => by dsimp only [L_cap]; have := fp_measurable_xiPairNet (R := R) i j; fun_prop)
    (fun m => by dsimp only [R_cap]; have := fp_measurable_xiPairNet (R := R) i j; fun_prop)
    (fun m => separate_of_disjoint (.linkRegimeParam i j 3 m) id measurable_id (fun _ => rfl)
      (S := {.xiGlobalNet, .xiHostNet i, .xiHostNet j, .linkRegimeParam i j 2 m})
      (T := Ssw) (by simp [Ssw]) (by simp) (by simp [Ssw])
      (f' := fun u => ENNReal.ofReal ((1 / 4) * Real.exp (-6
        + 2 * max
          ((4 / 5) * u ⟨.xiGlobalNet, Or.inl rfl⟩
            + (3 / 5) * u ⟨.xiHostNet i, Or.inr (Or.inl rfl)⟩)
          ((4 / 5) * u ⟨.xiGlobalNet, Or.inl rfl⟩
            + (3 / 5) * u ⟨.xiHostNet j, Or.inr (Or.inr (Or.inl rfl))⟩)
        + (2 / 5) * u ⟨.linkRegimeParam i j 2 m, Or.inr (Or.inr (Or.inr rfl))⟩)))
      (fun _ => rfl) (by fun_prop))
    (fun m => separate_of_disjoint (.linkRegimeParam i j 3 m) id measurable_id (fun _ => rfl)
      (S := {.xiGlobalNet, .xiHostNet i, .xiHostNet j, .linkRegimeParam i j 2 m,
        .linkRegimeParam i j 7 m, .linkRegimeParam i j 8 m}) (T := Ssw) (by simp [Ssw]) (by simp) (by simp [Ssw])
      (f' := fun u => ENNReal.ofReal (
        (1 / 4) * (100 / 3) * Real.exp (-6
          + (8 / 5) * max
            ((4 / 5) * u ⟨.xiGlobalNet, Or.inl rfl⟩
              + (3 / 5) * u ⟨.xiHostNet i, Or.inr (Or.inl rfl)⟩)
            ((4 / 5) * u ⟨.xiGlobalNet, Or.inl rfl⟩
              + (3 / 5) * u ⟨.xiHostNet j, Or.inr (Or.inr (Or.inl rfl))⟩)
          + (2 / 5) * u ⟨.linkRegimeParam i j 2 m, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
          + (-2 / 5) * u ⟨.linkRegimeParam i j 7 m,
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩)
        + (1 / 4) * (50 / 11) * Real.exp (-6
          + (8 / 5) * max
            ((4 / 5) * u ⟨.xiGlobalNet, Or.inl rfl⟩
              + (3 / 5) * u ⟨.xiHostNet i, Or.inr (Or.inl rfl)⟩)
            ((4 / 5) * u ⟨.xiGlobalNet, Or.inl rfl⟩
              + (3 / 5) * u ⟨.xiHostNet j, Or.inr (Or.inr (Or.inl rfl))⟩)
          + (2 / 5) * u ⟨.linkRegimeParam i j 2 m, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
          + (-2 / 5) * u ⟨.linkRegimeParam i j 8 m,
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩)))
      (fun _ => rfl) (by fun_prop))
    hL_int hR_int hst

/-- The earlier constant-amplitude estimate follows by dropping the factor. -/
theorem unified_outage_inc_and_jump_le (i j : H) {s t : Time} (hst : s ≤ t) :
    (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal
        (PathSample.outage (extractHyper p.1) (extractDyn p.2) i j t
          - PathSample.outage (extractHyper p.1) (extractDyn p.2) i j s) ∂unifiedMeasure
      ≤ ENNReal.ofReal (fpOutageLoad * (t - s)))
    ∧ (unifiedMeasure {p : UnifiedSpace H R |
        PathSample.outage (extractHyper p.1) (extractDyn p.2) i j s
          < PathSample.outage (extractHyper p.1) (extractDyn p.2) i j t}
      ≤ ENNReal.ofReal (fpOutageRate * (t - s))) := by
  have hq := unified_outage_inc_and_jump_le_modulated (R := R) i j hst
  exact ⟨hq.1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left fpOutageLoad_nonneg ratio_mem.2.le) (sub_nonneg.mpr hst))),
    hq.2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left fpOutageRate_nonneg ratio_mem.2.le) (sub_nonneg.mpr hst)))⟩

/-- **5. Full-prior `channelStorm` increment & jump-rate bounds** over `unifiedMeasure`. -/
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
  let L_cap : HyperSpace H R → ℤ → ℝ := fun θ m =>
    (1 / 4) * Real.exp (-5 + (9 / 5) * θ .xiChannel + (2 / 5) * θ (.chRegimeParam 0 m))
  let R_cap : HyperSpace H R → ℤ → ℝ := fun θ m =>
    (1 / 4) * (200 / 9) * Real.exp (-5 + (7 / 5) * θ .xiChannel
      + (2 / 5) * θ (.chRegimeParam 0 m) + (-2 / 5) * θ (.chRegimeParam 2 m))
    + (1 / 4) * (20 / 7) * Real.exp (-5 + (7 / 5) * θ .xiChannel
      + (2 / 5) * θ (.chRegimeParam 0 m) + (-2 / 5) * θ (.chRegimeParam 3 m))
  have hL_int : ∀ m, ∫⁻ θ, ENNReal.ofReal (L_cap θ m) ∂hyperMeasure
      ≤ ENNReal.ofReal fpChannelStormLoad := fun m => by
    have hind : IndepFun (fun θ : HyperSpace H R => θ .xiChannel)
        (fun θ : HyperSpace H R => θ (.chRegimeParam 0 m)) hyperMeasure :=
      indepFun_hyper_of_disjoint (S := {.xiChannel}) (T := {.chRegimeParam 0 m}) (by simp)
        (f' := fun u => u ⟨.xiChannel, rfl⟩) (g' := fun v => v ⟨.chRegimeParam 0 m, rfl⟩)
        (fun _ => rfl) (fun _ => rfl) (measurable_pi_apply _) (measurable_pi_apply _)
    have hb := fp_lintegral_const_exp_add
      (measurable_pi_apply (HyperCoord.xiChannel : HyperCoord H R))
      (measurable_pi_apply (HyperCoord.chRegimeParam 0 m : HyperCoord H R)) hind
      (hasLaw_hyperCoord_fp (.chRegimeParam 0 m)) (c := 1 / 4) (μ := -5) (a := 9 / 5)
      (b := 2 / 5) (M_X := Real.exp ((9 / 5 : ℝ) ^ 2 / 2)) (by norm_num) (Real.exp_pos _).le
      (le_of_eq (lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp .xiChannel) (9 / 5)))
    refine hb.trans_eq (congrArg ENNReal.ofReal ?_)
    unfold fpChannelStormLoad; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hR_int : ∀ m, ∫⁻ θ, ENNReal.ofReal (R_cap θ m) ∂hyperMeasure
      ≤ ENNReal.ofReal fpChannelStormRate := fun m => by
    have hterm : ∀ (idx : Fin 5) (c₀ : ℝ), idx ≠ 0 → 0 ≤ c₀ →
        ∫⁻ θ : HyperSpace H R, ENNReal.ofReal ((1 / 4) * c₀ * Real.exp (-5
            + (7 / 5) * θ .xiChannel + (2 / 5) * θ (.chRegimeParam 0 m)
            + (-2 / 5) * θ (.chRegimeParam idx m))) ∂hyperMeasure
          ≤ ENNReal.ofReal ((1 / 4) * c₀ * Real.exp (-5 + (7 / 5 : ℝ) ^ 2 / 2
            + (2 / 5 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2)) := fun idx c₀ hne hc₀ => by
      have hind1 : IndepFun (fun θ : HyperSpace H R => θ .xiChannel)
          (fun θ : HyperSpace H R => θ (.chRegimeParam 0 m)) hyperMeasure :=
        indepFun_hyper_of_disjoint (S := {.xiChannel}) (T := {.chRegimeParam 0 m}) (by simp)
          (f' := fun u => u ⟨.xiChannel, rfl⟩) (g' := fun v => v ⟨.chRegimeParam 0 m, rfl⟩)
          (fun _ => rfl) (fun _ => rfl) (measurable_pi_apply _) (measurable_pi_apply _)
      have hind2 : IndepFun (fun θ : HyperSpace H R => (θ .xiChannel, θ (.chRegimeParam 0 m)))
          (fun θ : HyperSpace H R => θ (.chRegimeParam idx m)) hyperMeasure :=
        indepFun_hyper_of_disjoint (S := {.xiChannel, .chRegimeParam 0 m})
          (T := {.chRegimeParam idx m}) (by rw [Set.disjoint_singleton_right]; simp [hne])
          (f' := fun u => (u ⟨.xiChannel, Or.inl rfl⟩, u ⟨.chRegimeParam 0 m, Or.inr rfl⟩))
          (g' := fun v => v ⟨.chRegimeParam idx m, rfl⟩) (fun _ => rfl) (fun _ => rfl)
          ((measurable_pi_apply _).prodMk (measurable_pi_apply _)) (measurable_pi_apply _)
      have hb := fp_lintegral_const_exp_add2
        (measurable_pi_apply (HyperCoord.xiChannel : HyperCoord H R))
        (measurable_pi_apply (HyperCoord.chRegimeParam 0 m : HyperCoord H R))
        (measurable_pi_apply (HyperCoord.chRegimeParam idx m : HyperCoord H R)) hind1 hind2
        (hasLaw_hyperCoord_fp (.chRegimeParam 0 m)) (hasLaw_hyperCoord_fp (.chRegimeParam idx m))
        (c := (1 / 4) * c₀) (μ := -5) (a := 7 / 5) (b₁ := 2 / 5) (b₂ := -2 / 5)
        (M_X := Real.exp ((7 / 5 : ℝ) ^ 2 / 2)) (by positivity) (Real.exp_pos _).le
        (le_of_eq (lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp .xiChannel) (7 / 5)))
      refine hb.trans_eq (congrArg ENNReal.ofReal ?_)
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hrew : ∀ θ, ENNReal.ofReal (R_cap θ m)
        = ENNReal.ofReal ((1 / 4) * (200 / 9) * Real.exp (-5 + (7 / 5) * θ .xiChannel
            + (2 / 5) * θ (.chRegimeParam 0 m) + (-2 / 5) * θ (.chRegimeParam 2 m)))
          + ENNReal.ofReal ((1 / 4) * (20 / 7) * Real.exp (-5 + (7 / 5) * θ .xiChannel
            + (2 / 5) * θ (.chRegimeParam 0 m) + (-2 / 5) * θ (.chRegimeParam 3 m))) :=
      fun θ => ENNReal.ofReal_add (by positivity) (by positivity)
    simp_rw [hrew]; rw [lintegral_add_left (by fun_prop)]
    calc _ ≤ ENNReal.ofReal ((1 / 4) * (200 / 9) * Real.exp (-5 + (7 / 5 : ℝ) ^ 2 / 2
              + (2 / 5 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2))
            + ENNReal.ofReal ((1 / 4) * (20 / 7) * Real.exp (-5 + (7 / 5 : ℝ) ^ 2 / 2
              + (2 / 5 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2)) :=
          add_le_add (hterm 2 (200 / 9) (by decide) (by norm_num))
            (hterm 3 (20 / 7) (by decide) (by norm_num))
      _ = ENNReal.ofReal fpChannelStormRate := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1
          unfold fpChannelStormRate; ring
  exact fp_twoPhase_inc_and_jump_le (Ssw := Ssw)
    (sw := fun θ => (extractHyper θ) .swChannelCells)
    (lamSw := fun θ => PathSample.chSwRate (extractHyper θ))
    (sw' := fun v => pausedPath (v ⟨.swChannelCells, Or.inl rfl⟩))
    (lamSw' := fun v => PathSample.logNorm (Real.log (1 / 300)) 1
      (v ⟨.swChannelRateG, Or.inr rfl⟩))
    (fun _ => rfl) (fun _ => rfl) (fun _ => pausedPath_zero _)
    (fun u => (measurable_pausedPath u).comp (measurable_pi_apply _))
    (fun _ _ => pausedPath_rightContinuous _ _) (fun _ => pausedPath_monotone _)
    (by unfold PathSample.logNorm; fun_prop) (fun _ => (PathSample.logNorm_pos _ _ _).le)
    (load := fun θ m u => (1 / 4) * sigmoid ((-6 + (9 / 5) * PathSample.xiCh (extractHyper θ)
      + (2 / 5) * (extractHyper θ) (.chRegimeParam 0 m))
      + sigmoid ((1 / 2) * (extractHyper θ) (.chRegimeParam 1 m))
        * Real.tanh (PathSample.chGP (extractHyper θ) u)))
    (w := fun θ m => sigmoid (3 / 2 - (1 / 3) * PathSample.xiCh (extractHyper θ)
      + (1 / 2) * (extractHyper θ) (.chRegimeParam 4 m)))
    (mean₁ := fun θ m => PathSample.logNorm (Real.log (45 / 1000)
      + (2 / 5) * PathSample.xiCh (extractHyper θ)) (2 / 5) ((extractHyper θ) (.chRegimeParam 2 m)))
    (mean₂ := fun θ m => PathSample.logNorm (Real.log (350 / 1000)
      + (2 / 5) * PathSample.xiCh (extractHyper θ)) (2 / 5) ((extractHyper θ) (.chRegimeParam 3 m)))
    (fun θ m => by
      have hgp : Continuous (PathSample.chGP (extractHyper θ)) := by
        unfold PathSample.chGP extractHyper extractHyperCoord; dsimp only
        exact (continuous_stationaryPath 1 1 _).comp (continuous_id.div_const _)
      exact continuous_const.mul (continuous_sigmoid.comp
        (continuous_const.add (continuous_const.mul (continuous_tanh.comp hgp)))))
    (fun m => by
      have hxi : Measurable fun p : HyperSpace H R × Time =>
          PathSample.xiCh (extractHyper p.1) := by
        unfold PathSample.xiCh extractHyper extractHyperCoord; dsimp only
        exact (measurable_pi_apply (HyperCoord.xiChannel : HyperCoord H R)).comp measurable_fst
      have hg0 : Measurable fun p : HyperSpace H R × Time => p.1 (.chRegimeParam 0 m) :=
        (measurable_pi_apply (HyperCoord.chRegimeParam 0 m : HyperCoord H R)).comp measurable_fst
      have hg1 : Measurable fun p : HyperSpace H R × Time => p.1 (.chRegimeParam 1 m) :=
        (measurable_pi_apply (HyperCoord.chRegimeParam 1 m : HyperCoord H R)).comp measurable_fst
      exact measurable_const.mul (measurable_sigmoid.comp
        (((measurable_const.add (measurable_const.mul hxi)).add (measurable_const.mul hg0)).add
          ((measurable_sigmoid.comp (measurable_const.mul hg1)).mul
            (continuous_tanh.measurable.comp fp_measurable_chGP)))))
    (fun _ _ _ => mul_nonneg (by norm_num) (sigmoid_pos _).le)
    (fun θ m u => by linarith [sigmoid_lt_one ((-6 + (9 / 5) * PathSample.xiCh (extractHyper θ)
      + (2 / 5) * (extractHyper θ) (.chRegimeParam 0 m))
      + sigmoid ((1 / 2) * (extractHyper θ) (.chRegimeParam 1 m))
        * Real.tanh (PathSample.chGP (extractHyper θ) u))])
    (fun m => by
      unfold PathSample.xiCh extractHyper extractHyperCoord; dsimp only
      exact measurable_sigmoid.comp ((measurable_const.sub (measurable_const.mul
        (measurable_pi_apply (HyperCoord.xiChannel : HyperCoord H R)))).add (measurable_const.mul
        (measurable_pi_apply (HyperCoord.chRegimeParam 4 m : HyperCoord H R)))))
    (fun _ _ => sigmoid_pos _) (fun _ _ => sigmoid_lt_one _)
    (fun m => by
      unfold PathSample.logNorm PathSample.xiCh extractHyper extractHyperCoord; dsimp only
      fun_prop)
    (fun m => by
      unfold PathSample.logNorm PathSample.xiCh extractHyper extractHyperCoord; dsimp only
      fun_prop)
    (fun _ _ => PathSample.logNorm_pos _ _ _) (fun _ _ => PathSample.logNorm_pos _ _ _)
    (cell₁ := fun ω m => ω (.chStormCells 0 m)) (cell₂ := fun ω m => ω (.chStormCells 1 m))
    (fun m => measurable_pi_apply (DynCoord.chStormCells 0 m : DynCoord H R))
    (fun m => measurable_pi_apply (DynCoord.chStormCells 1 m : DynCoord H R))
    (fun m => hasLaw_dynCoord_fp (.chStormCells 0 m))
    (fun m => hasLaw_dynCoord_fp (.chStormCells 1 m))
    (L_cap := L_cap) (R_cap := R_cap) (E_load := fpChannelStormLoad) (E_rate := fpChannelStormRate)
    (fun _ _ => by dsimp only [L_cap]; positivity) (fun _ _ => by dsimp only [R_cap]; positivity)
    fpChannelStormLoad_nonneg fpChannelStormRate_nonneg
    (fun m θ => θ (.chRegimeParam 1 m))
    (fun m => measurable_pi_apply (.chRegimeParam 1 m : HyperCoord H R))
    (fun m => hasLaw_hyperCoord_fp (.chRegimeParam 1 m))
    (fun θ m u => by
      dsimp only [L_cap]
      have hst1 := modulation_le ((1 / 2) * (extractHyper θ) (.chRegimeParam 1 m))
        (PathSample.chGP (extractHyper θ) u)
      rw [factor, mul_left_comm, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left ((sigmoid_le_exp _).trans (Real.exp_le_exp.mpr ?_))
        (by norm_num)
      have hxi : PathSample.xiCh (extractHyper θ) = θ .xiChannel := rfl
      have hg0 : (extractHyper θ) (.chRegimeParam 0 m) = θ (.chRegimeParam 0 m) := rfl
      rw [hxi, hg0]
      change _ * _ ≤ sigmoid (1/2 * θ (.chRegimeParam 1 m)) at hst1
      linarith only [hst1])
    (fun θ m => by
      dsimp only [L_cap, R_cap]
      have h1 := fp_exp_mul_logNorm_inv (c := 1 / 4) (d := 45 / 1000) (μ₁ := -5) (a₁ := 9 / 5)
        (a₂ := 2 / 5) (b₁ := 2 / 5) (b₂ := 2 / 5) (X := θ .xiChannel)
        (g₁ := θ (.chRegimeParam 0 m)) (g₂ := θ (.chRegimeParam 2 m)) (by norm_num)
      have h2 := fp_exp_mul_logNorm_inv (c := 1 / 4) (d := 350 / 1000) (μ₁ := -5) (a₁ := 9 / 5)
        (a₂ := 2 / 5) (b₁ := 2 / 5) (b₂ := 2 / 5) (X := θ .xiChannel)
        (g₁ := θ (.chRegimeParam 0 m)) (g₂ := θ (.chRegimeParam 3 m)) (by norm_num)
      unfold PathSample.xiCh extractHyper extractHyperCoord; simp only [id_eq]
      rw [h1, h2]; norm_num)
    (fun m => by dsimp only [L_cap]; fun_prop) (fun m => by dsimp only [R_cap]; fun_prop)
    (fun m => separate_of_disjoint (.chRegimeParam 1 m) id measurable_id (fun _ => rfl)
      (S := {.xiChannel, .chRegimeParam 0 m}) (T := Ssw) (by simp [Ssw]) (by simp) (by simp [Ssw])
      (f' := fun u => ENNReal.ofReal ((1 / 4) * Real.exp (-5 + (9 / 5) * u ⟨.xiChannel, Or.inl rfl⟩
        + (2 / 5) * u ⟨.chRegimeParam 0 m, Or.inr rfl⟩)))
      (fun _ => rfl) (by fun_prop))
    (fun m => separate_of_disjoint (.chRegimeParam 1 m) id measurable_id (fun _ => rfl)
      (S := {.xiChannel, .chRegimeParam 0 m, .chRegimeParam 2 m, .chRegimeParam 3 m})
      (T := Ssw) (by simp [Ssw]) (by simp) (by simp [Ssw])
      (f' := fun u => ENNReal.ofReal (
        (1 / 4) * (200 / 9) * Real.exp (-5 + (7 / 5) * u ⟨.xiChannel, Or.inl rfl⟩
          + (2 / 5) * u ⟨.chRegimeParam 0 m, Or.inr (Or.inl rfl)⟩
          + (-2 / 5) * u ⟨.chRegimeParam 2 m, Or.inr (Or.inr (Or.inl rfl))⟩)
        + (1 / 4) * (20 / 7) * Real.exp (-5 + (7 / 5) * u ⟨.xiChannel, Or.inl rfl⟩
          + (2 / 5) * u ⟨.chRegimeParam 0 m, Or.inr (Or.inl rfl)⟩
          + (-2 / 5) * u ⟨.chRegimeParam 3 m, Or.inr (Or.inr (Or.inr rfl))⟩)))
      (fun _ => rfl) (by fun_prop))
    hL_int hR_int hst

/-- The earlier constant-amplitude estimate follows by dropping the factor. -/
theorem unified_channelStorm_inc_and_jump_le {s t : Time} (hst : s ≤ t) :
    (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal
        (PathSample.channelStorm (extractHyper p.1) (extractDyn p.2) t
          - PathSample.channelStorm (extractHyper p.1) (extractDyn p.2) s) ∂unifiedMeasure
      ≤ ENNReal.ofReal (fpChannelStormLoad * (t - s)))
    ∧ (unifiedMeasure {p : UnifiedSpace H R |
        PathSample.channelStorm (extractHyper p.1) (extractDyn p.2) s
          < PathSample.channelStorm (extractHyper p.1) (extractDyn p.2) t}
      ≤ ENNReal.ofReal (fpChannelStormRate * (t - s))) := by
  have hq := unified_channelStorm_inc_and_jump_le_modulated (H := H) (R := R) hst
  exact ⟨hq.1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left fpChannelStormLoad_nonneg ratio_mem.2.le) (sub_nonneg.mpr hst))),
    hq.2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left fpChannelStormRate_nonneg ratio_mem.2.le) (sub_nonneg.mpr hst)))⟩

/-- **6. Full-prior `macHolPaused` increment & jump-rate bounds** over `unifiedMeasure`. -/
theorem unified_macHolPaused_inc_and_jump_le (i j : H) {s t : Time} (hst : s ≤ t) :
    (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal
        (PathSample.macHolPaused (extractHyper p.1) (extractDyn p.2) i j t
          - PathSample.macHolPaused (extractHyper p.1) (extractDyn p.2) i j s) ∂unifiedMeasure
      ≤ ENNReal.ofReal (fpMacHolLoad * (t - s)))
    ∧ (unifiedMeasure {p : UnifiedSpace H R |
        PathSample.macHolPaused (extractHyper p.1) (extractDyn p.2) i j s
          < PathSample.macHolPaused (extractHyper p.1) (extractDyn p.2) i j t}
      ≤ ENNReal.ofReal (fpMacHolRate * (t - s))) := by
  let Ssw : Set (HyperCoord H R) := {.swLinkCells i j, .swLinkRateG i j}
  let L_cap : HyperSpace H R → ℤ → ℝ := fun θ m =>
    (1 / 4) * Real.exp (-12 + 3 * PathSample.xiPairNet (extractHyper θ) i j
      + (2 / 5) * θ (.linkMacHolParam i j 0 m))
  let R_cap : HyperSpace H R → ℤ → ℝ := fun θ m =>
    (1 / 4) * 200 * Real.exp (-12 + 3 * PathSample.xiPairNet (extractHyper θ) i j
      + (2 / 5) * θ (.linkMacHolParam i j 0 m) + (-3 / 5) * θ (.linkMacHolParam i j 1 m))
  have hL_int : ∀ m, ∫⁻ θ, ENNReal.ofReal (L_cap θ m) ∂hyperMeasure
      ≤ ENNReal.ofReal fpMacHolLoad := fun m => by
    have hind : IndepFun (fun θ : HyperSpace H R => PathSample.xiPairNet (extractHyper θ) i j)
        (fun θ : HyperSpace H R => θ (.linkMacHolParam i j 0 m)) hyperMeasure :=
      indepFun_hyper_of_disjoint (S := {.xiGlobalNet, .xiHostNet i, .xiHostNet j})
        (T := {.linkMacHolParam i j 0 m}) (by rw [Set.disjoint_singleton_right]; simp)
        (f' := fun u => max
          ((4 / 5) * u ⟨.xiGlobalNet, Or.inl rfl⟩
            + (3 / 5) * u ⟨.xiHostNet i, Or.inr (Or.inl rfl)⟩)
          ((4 / 5) * u ⟨.xiGlobalNet, Or.inl rfl⟩
            + (3 / 5) * u ⟨.xiHostNet j, Or.inr (Or.inr rfl)⟩))
        (g' := fun v => v ⟨.linkMacHolParam i j 0 m, rfl⟩)
        (fun _ => rfl) (fun _ => rfl) (by fun_prop) (measurable_pi_apply _)
    have hb := fp_lintegral_const_exp_add (fp_measurable_xiPairNet i j)
      (measurable_pi_apply (HyperCoord.linkMacHolParam i j 0 m : HyperCoord H R)) hind
      (hasLaw_hyperCoord_fp (.linkMacHolParam i j 0 m)) (c := 1 / 4) (μ := -12) (a := 3)
      (b := 2 / 5) (M_X := 2 * Real.exp ((3 : ℝ) ^ 2 / 2)) (by norm_num) (by positivity)
      (lintegral_exp_xiPairNet_le i j 3)
    refine hb.trans_eq (congrArg ENNReal.ofReal ?_)
    unfold fpMacHolLoad
    rw [show (1 / 4 : ℝ) * (2 * Real.exp ((3 : ℝ) ^ 2 / 2)) * Real.exp (-12 + (2 / 5 : ℝ) ^ 2 / 2)
      = (1 / 2) * (Real.exp ((3 : ℝ) ^ 2 / 2) * Real.exp (-12 + (2 / 5 : ℝ) ^ 2 / 2)) by ring,
      ← Real.exp_add]
    congr 2; ring
  have hR_int : ∀ m, ∫⁻ θ, ENNReal.ofReal (R_cap θ m) ∂hyperMeasure
      ≤ ENNReal.ofReal fpMacHolRate := fun m => by
    have hind1 : IndepFun (fun θ : HyperSpace H R => PathSample.xiPairNet (extractHyper θ) i j)
        (fun θ : HyperSpace H R => θ (.linkMacHolParam i j 0 m)) hyperMeasure :=
      indepFun_hyper_of_disjoint (S := {.xiGlobalNet, .xiHostNet i, .xiHostNet j})
        (T := {.linkMacHolParam i j 0 m}) (by rw [Set.disjoint_singleton_right]; simp)
        (f' := fun u => max
          ((4 / 5) * u ⟨.xiGlobalNet, Or.inl rfl⟩
            + (3 / 5) * u ⟨.xiHostNet i, Or.inr (Or.inl rfl)⟩)
          ((4 / 5) * u ⟨.xiGlobalNet, Or.inl rfl⟩
            + (3 / 5) * u ⟨.xiHostNet j, Or.inr (Or.inr rfl)⟩))
        (g' := fun v => v ⟨.linkMacHolParam i j 0 m, rfl⟩)
        (fun _ => rfl) (fun _ => rfl) (by fun_prop) (measurable_pi_apply _)
    have hind2 : IndepFun
        (fun θ : HyperSpace H R =>
          (PathSample.xiPairNet (extractHyper θ) i j, θ (.linkMacHolParam i j 0 m)))
        (fun θ : HyperSpace H R => θ (.linkMacHolParam i j 1 m)) hyperMeasure :=
      indepFun_hyper_of_disjoint
        (S := {.xiGlobalNet, .xiHostNet i, .xiHostNet j, .linkMacHolParam i j 0 m})
        (T := {.linkMacHolParam i j 1 m}) (by rw [Set.disjoint_singleton_right]; simp)
        (f' := fun u => (max
          ((4 / 5) * u ⟨.xiGlobalNet, Or.inl rfl⟩
            + (3 / 5) * u ⟨.xiHostNet i, Or.inr (Or.inl rfl)⟩)
          ((4 / 5) * u ⟨.xiGlobalNet, Or.inl rfl⟩
            + (3 / 5) * u ⟨.xiHostNet j, Or.inr (Or.inr (Or.inl rfl))⟩),
          u ⟨.linkMacHolParam i j 0 m, Or.inr (Or.inr (Or.inr rfl))⟩))
        (g' := fun v => v ⟨.linkMacHolParam i j 1 m, rfl⟩)
        (fun _ => rfl) (fun _ => rfl)
        ((by fun_prop : Measurable _).prodMk (measurable_pi_apply _)) (measurable_pi_apply _)
    have hb := fp_lintegral_const_exp_add2 (fp_measurable_xiPairNet i j)
      (measurable_pi_apply (HyperCoord.linkMacHolParam i j 0 m : HyperCoord H R))
      (measurable_pi_apply (HyperCoord.linkMacHolParam i j 1 m : HyperCoord H R)) hind1 hind2
      (hasLaw_hyperCoord_fp (.linkMacHolParam i j 0 m))
      (hasLaw_hyperCoord_fp (.linkMacHolParam i j 1 m))
      (c := (1 / 4) * 200) (μ := -12) (a := 3) (b₁ := 2 / 5) (b₂ := -3 / 5)
      (M_X := 2 * Real.exp ((3 : ℝ) ^ 2 / 2)) (by norm_num) (by positivity)
      (lintegral_exp_xiPairNet_le i j 3)
    refine hb.trans_eq (congrArg ENNReal.ofReal ?_)
    unfold fpMacHolRate
    rw [show (1 / 4 : ℝ) * 200 * (2 * Real.exp ((3 : ℝ) ^ 2 / 2))
        * Real.exp (-12 + (2 / 5 : ℝ) ^ 2 / 2 + (-3 / 5 : ℝ) ^ 2 / 2)
      = (1 / 2) * 200 * (Real.exp ((3 : ℝ) ^ 2 / 2)
        * Real.exp (-12 + (2 / 5 : ℝ) ^ 2 / 2 + (-3 / 5 : ℝ) ^ 2 / 2)) by ring,
      ← Real.exp_add]
    congr 2; ring
  exact fp_symmPhase_inc_and_jump_le (Ssw := Ssw)
    (sw := fun θ => (extractHyper θ) (.swLinkCells i j))
    (lamSw := fun θ => PathSample.linkSwRate (extractHyper θ) i j)
    (sw' := fun v => pausedPath (v ⟨.swLinkCells i j, Or.inl rfl⟩))
    (lamSw' := fun v => PathSample.logNorm (Real.log (1 / 300)) 1
      (v ⟨.swLinkRateG i j, Or.inr rfl⟩))
    (fun _ => rfl) (fun _ => rfl) (fun _ => pausedPath_zero _)
    (fun u => (measurable_pausedPath u).comp (measurable_pi_apply _))
    (fun _ _ => pausedPath_rightContinuous _ _) (fun _ => pausedPath_monotone _)
    (by unfold PathSample.logNorm; fun_prop) (fun _ => (PathSample.logNorm_pos _ _ _).le)
    (load := fun θ m => PathSample.macHolLoad (extractHyper θ) i j m)
    (mean := fun θ m => PathSample.macHolMean (extractHyper θ) i j m)
    (fun m => by
      unfold PathSample.macHolLoad extractHyper extractHyperCoord; dsimp only
      exact measurable_const.mul (measurable_sigmoid.comp
        ((measurable_const.add (measurable_const.mul (fp_measurable_xiPairNet i j))).add
          (measurable_const.mul (measurable_pi_apply
            (HyperCoord.linkMacHolParam i j 0 m : HyperCoord H R))))))
    (fun _ _ => mul_nonneg (by norm_num) (sigmoid_pos _).le)
    (fun m => by
      unfold PathSample.macHolMean PathSample.logNorm extractHyper extractHyperCoord
      dsimp only; fun_prop)
    (fun _ _ => PathSample.logNorm_pos _ _ _)
    (cell₁ := fun ω m => ω (.macHolCells i j 0 m)) (cell₂ := fun ω m => ω (.macHolCells i j 1 m))
    (fun m => measurable_pi_apply (DynCoord.macHolCells i j 0 m : DynCoord H R))
    (fun m => measurable_pi_apply (DynCoord.macHolCells i j 1 m : DynCoord H R))
    (fun m => hasLaw_dynCoord_fp (.macHolCells i j 0 m))
    (fun m => hasLaw_dynCoord_fp (.macHolCells i j 1 m))
    (L_cap := L_cap) (R_cap := R_cap) (E_load := fpMacHolLoad) (E_rate := fpMacHolRate)
    (fun _ _ => by dsimp only [L_cap]; positivity) (fun _ _ => by dsimp only [R_cap]; positivity)
    fpMacHolLoad_nonneg fpMacHolRate_nonneg
    (fun θ m => mul_le_mul_of_nonneg_left (sigmoid_le_exp _) (by norm_num))
    (fun θ m => by
      dsimp only [L_cap, R_cap]
      have h1 := fp_exp_mul_logNorm_inv (c := 1 / 4) (d := 5 / 1000) (μ₁ := -12) (a₁ := 3)
        (a₂ := 0) (b₁ := 2 / 5) (b₂ := 3 / 5) (X := PathSample.xiPairNet (extractHyper θ) i j)
        (g₁ := θ (.linkMacHolParam i j 0 m)) (g₂ := θ (.linkMacHolParam i j 1 m)) (by norm_num)
      unfold PathSample.macHolMean
      change (1 / 4) * Real.exp (-12 + 3 * PathSample.xiPairNet (extractHyper θ) i j
            + (2 / 5) * θ (.linkMacHolParam i j 0 m))
          * (PathSample.logNorm (Real.log (5 / 1000)) (3 / 5)
            (θ (.linkMacHolParam i j 1 m)))⁻¹ ≤ _
      rw [show PathSample.logNorm (Real.log (5 / 1000)) (3 / 5) (θ (.linkMacHolParam i j 1 m))
          = PathSample.logNorm (Real.log (5 / 1000) + 0 * PathSample.xiPairNet (extractHyper θ) i j)
              (3 / 5) (θ (.linkMacHolParam i j 1 m)) by simp, h1]
      norm_num)
    (fun m => by dsimp only [L_cap]; have := fp_measurable_xiPairNet (R := R) i j; fun_prop)
    (fun m => by dsimp only [R_cap]; have := fp_measurable_xiPairNet (R := R) i j; fun_prop)
    (fun m => indepFun_hyper_of_disjoint
      (S := {.xiGlobalNet, .xiHostNet i, .xiHostNet j, .linkMacHolParam i j 0 m})
      (T := Ssw) (by simp [Ssw])
      (f' := fun u => ENNReal.ofReal ((1 / 4) * Real.exp (-12
        + 3 * max
          ((4 / 5) * u ⟨.xiGlobalNet, Or.inl rfl⟩
            + (3 / 5) * u ⟨.xiHostNet i, Or.inr (Or.inl rfl)⟩)
          ((4 / 5) * u ⟨.xiGlobalNet, Or.inl rfl⟩
            + (3 / 5) * u ⟨.xiHostNet j, Or.inr (Or.inr (Or.inl rfl))⟩)
        + (2 / 5) * u ⟨.linkMacHolParam i j 0 m, Or.inr (Or.inr (Or.inr rfl))⟩)))
      (g' := id) (fun _ => rfl) (fun _ => rfl) (by fun_prop) measurable_id)
    (fun m => indepFun_hyper_of_disjoint
      (S := {.xiGlobalNet, .xiHostNet i, .xiHostNet j, .linkMacHolParam i j 0 m,
        .linkMacHolParam i j 1 m}) (T := Ssw) (by simp [Ssw])
      (f' := fun u => ENNReal.ofReal ((1 / 4) * 200 * Real.exp (-12
        + 3 * max
          ((4 / 5) * u ⟨.xiGlobalNet, Or.inl rfl⟩
            + (3 / 5) * u ⟨.xiHostNet i, Or.inr (Or.inl rfl)⟩)
          ((4 / 5) * u ⟨.xiGlobalNet, Or.inl rfl⟩
            + (3 / 5) * u ⟨.xiHostNet j, Or.inr (Or.inr (Or.inl rfl))⟩)
        + (2 / 5) * u ⟨.linkMacHolParam i j 0 m, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
        + (-3 / 5) * u ⟨.linkMacHolParam i j 1 m, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩)))
      (g' := id) (fun _ => rfl) (fun _ => rfl) (by fun_prop) measurable_id)
    hL_int hR_int hst

/-- **7. Full-prior `devBiasEp` increment & jump-rate bounds** over `unifiedMeasure`. -/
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
    (fun _ _ => mul_nonneg (by norm_num) (sigmoid_pos _).le)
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
    (fun _ _ => by dsimp only [L_cap]; positivity) (fun _ _ => by dsimp only [R_cap]; positivity)
    fpDevBiasLoad_nonneg fpDevBiasRate_nonneg
    (fun θ m => mul_le_mul_of_nonneg_left (sigmoid_le_exp _) (by norm_num))
    (fun θ m => by
      dsimp only [L_cap, R_cap]
      have h1 := fp_exp_mul_logNorm_inv (c := 1 / 4) (d := 2) (μ₁ := -11) (a₁ := 3 / 2)
        (a₂ := 0) (b₁ := 2 / 5) (b₂ := 1 / 2) (X := θ (.xiHostOs h))
        (g₁ := θ (.devBiasParam x 0 m)) (g₂ := θ (.devBiasParam x 1 m)) (by norm_num)
      unfold PathSample.devBiasMean extractHyper extractHyperCoord; simp only [id_eq]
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

/-- **8. Full-prior RX `hostPaused` dyadic Chebyshev tail at ANY random time `τ`** independent of
`isHostPauseHyperCoord h` and `isHostPauseDynCoord h` (in particular, `τ = reaches` on any
remote link `(i, h)` with `i ≠ h`!): `unifiedMeasure {p | x < backlog (hostPaused h) (τ p)}` is at
most `ofReal (fpHostPausedLoad + (86 / 9) * fpHostPausedCvar / x)`. -/
theorem unified_hostPaused_backlog_gt_randomTime_le (h : H)
    {τ : UnifiedSpace H R → Time} [DecidablePred (isHostPauseHyperCoord (R := R) h)]
    [DecidablePred (isHostPauseDynCoord (R := R) h)]
    (hτ_indep : ∀ u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d,
      τ ((splitPiEquiv (isHostPauseHyperCoord (R := R) h) (fun c : HyperCoord H R => c.Val)).symm
            (u_h₁, v_h),
         (splitPiEquiv (isHostPauseDynCoord (R := R) h) (fun c : DynCoord H R => c.Val)).symm
            (u_d₁, v_d))
        = τ ((splitPiEquiv (isHostPauseHyperCoord (R := R) h)
            (fun c : HyperCoord H R => c.Val)).symm
            (u_h₂, v_h),
             (splitPiEquiv (isHostPauseDynCoord (R := R) h) (fun c : DynCoord H R => c.Val)).symm
            (u_d₂, v_d)))
    {x : ℝ} (hx : 0 < x)
    (hmeas_ev : MeasurableSet {p : UnifiedSpace H R |
      x < backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) (τ p)}) :
    unifiedMeasure {p : UnifiedSpace H R |
        x < backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) (τ p)}
      ≤ ENNReal.ofReal (fpHostPausedLoad + (86 / 9) * fpHostPausedCvar / x) := by
  let Ph := isHostPauseHyperCoord (R := R) h
  let Pd := isHostPauseDynCoord (R := R) h
  let eh := splitPiEquiv Ph (fun c : HyperCoord H R => c.Val)
  let ed := splitPiEquiv Pd (fun c : DynCoord H R => c.Val)
  let L_cap : HyperSpace H R → ℤ → ℝ := fun θ m =>
    (1 / 4) * Real.exp (-6 + (3 / 2) * θ (.xiHostOs h) + (2 / 5) * θ (.hostRegimeParam h 0 m))
  let V_cap : HyperSpace H R → ℤ → ℝ := fun θ m =>
    2 * ((1 / 4) * (1 / 500) * Real.exp (-6 + (21 / 10) * θ (.xiHostOs h)
      + (2 / 5) * θ (.hostRegimeParam h 0 m) + (2 / 5) * θ (.hostRegimeParam h 4 m))
    + (1 / 4) * (3 / 250) * Real.exp (-6 + (21 / 10) * θ (.xiHostOs h)
      + (2 / 5) * θ (.hostRegimeParam h 0 m) + (2 / 5) * θ (.hostRegimeParam h 5 m)))
  have hL_le : ∀ θ m u, PathSample.hostBlockLoad (extractHyper θ) h m u 0 ≤ L_cap θ m := by
    intro θ m u; unfold PathSample.hostBlockLoad L_cap
    have hsm := softmaxLoad_le_exp (fun j : Fin 2 =>
      if j = 0 then (-7 + (3 / 2) * PathSample.xiOs (extractHyper θ) h
          + (2 / 5) * (extractHyper θ) (.hostRegimeParam h 0 m))
        + sigmoid ((1 / 2) * (extractHyper θ) (.hostRegimeParam h 1 m))
          * Real.tanh (PathSample.hostGP (extractHyper θ) h 0 u)
      else (-65 / 10 + 2 * PathSample.xiNet (extractHyper θ) h
          + (2 / 5) * (extractHyper θ) (.hostRegimeParam h 2 m))
        + sigmoid ((1 / 2) * (extractHyper θ) (.hostRegimeParam h 3 m))
          * Real.tanh (PathSample.hostGP (extractHyper θ) h 1 u)) 0
    have hst1 := sigmoid_mul_tanh_le_one ((1 / 2) * θ (.hostRegimeParam h 1 m))
      (PathSample.hostGP (extractHyper θ) h 0 u)
    refine mul_le_mul_of_nonneg_left (hsm.trans (Real.exp_le_exp.mpr ?_)) (by norm_num)
    simp only [↓reduceIte, PathSample.xiOs, extractHyper, extractHyperCoord, id_eq]; linarith
  have hL_int : ∀ m, ∫⁻ θ, ENNReal.ofReal (L_cap θ m) ∂hyperMeasure
      ≤ ENNReal.ofReal fpHostPausedLoad := fun m => by
    have hind : IndepFun (fun θ : HyperSpace H R => θ (.xiHostOs h))
        (fun θ : HyperSpace H R => θ (.hostRegimeParam h 0 m)) hyperMeasure :=
      indepFun_hyper_of_disjoint (S := {.xiHostOs h}) (T := {.hostRegimeParam h 0 m}) (by simp)
        (f' := fun u => u ⟨.xiHostOs h, rfl⟩) (g' := fun v => v ⟨.hostRegimeParam h 0 m, rfl⟩)
        (fun _ => rfl) (fun _ => rfl) (measurable_pi_apply _) (measurable_pi_apply _)
    have hb := fp_lintegral_const_exp_add
      (measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R))
      (measurable_pi_apply (HyperCoord.hostRegimeParam h 0 m : HyperCoord H R)) hind
      (hasLaw_hyperCoord_fp (.hostRegimeParam h 0 m)) (c := 1 / 4) (μ := -6) (a := 3 / 2)
      (b := 2 / 5) (M_X := Real.exp ((3 / 2 : ℝ) ^ 2 / 2)) (by norm_num) (Real.exp_pos _).le
      (le_of_eq (lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp (.xiHostOs h)) (3 / 2)))
    refine hb.trans_eq (congrArg ENNReal.ofReal ?_)
    unfold fpHostPausedLoad; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hV_int : ∀ m, ∫⁻ θ, ENNReal.ofReal (V_cap θ m) ∂hyperMeasure
      ≤ ENNReal.ofReal (2 * fpHostPausedCvar) := fun m => by
    have hterm : ∀ (idx : Fin 18) (c₀ : ℝ), idx ≠ 0 → 0 ≤ c₀ →
        ∫⁻ θ : HyperSpace H R, ENNReal.ofReal ((1 / 4) * c₀ * Real.exp (-6
            + (21 / 10) * θ (.xiHostOs h) + (2 / 5) * θ (.hostRegimeParam h 0 m)
            + (2 / 5) * θ (.hostRegimeParam h idx m))) ∂hyperMeasure
          ≤ ENNReal.ofReal ((1 / 4) * c₀ * Real.exp (-6 + (21 / 10 : ℝ) ^ 2 / 2
            + (2 / 5 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2)) := fun idx c₀ hne hc₀ => by
      have hind1 : IndepFun (fun θ : HyperSpace H R => θ (.xiHostOs h))
          (fun θ : HyperSpace H R => θ (.hostRegimeParam h 0 m)) hyperMeasure :=
        indepFun_hyper_of_disjoint (S := {.xiHostOs h}) (T := {.hostRegimeParam h 0 m}) (by simp)
          (f' := fun u => u ⟨.xiHostOs h, rfl⟩) (g' := fun v => v ⟨.hostRegimeParam h 0 m, rfl⟩)
          (fun _ => rfl) (fun _ => rfl) (measurable_pi_apply _) (measurable_pi_apply _)
      have hind2 : IndepFun
          (fun θ : HyperSpace H R => (θ (.xiHostOs h), θ (.hostRegimeParam h 0 m)))
          (fun θ : HyperSpace H R => θ (.hostRegimeParam h idx m)) hyperMeasure :=
        indepFun_hyper_of_disjoint (S := {.xiHostOs h, .hostRegimeParam h 0 m})
          (T := {.hostRegimeParam h idx m}) (by rw [Set.disjoint_singleton_right]; simp [hne])
          (f' := fun u => (u ⟨.xiHostOs h, Or.inl rfl⟩, u ⟨.hostRegimeParam h 0 m, Or.inr rfl⟩))
          (g' := fun v => v ⟨.hostRegimeParam h idx m, rfl⟩) (fun _ => rfl) (fun _ => rfl)
          ((measurable_pi_apply _).prodMk (measurable_pi_apply _)) (measurable_pi_apply _)
      have hb := fp_lintegral_const_exp_add2
        (measurable_pi_apply (HyperCoord.xiHostOs h : HyperCoord H R))
        (measurable_pi_apply (HyperCoord.hostRegimeParam h 0 m : HyperCoord H R))
        (measurable_pi_apply (HyperCoord.hostRegimeParam h idx m : HyperCoord H R)) hind1 hind2
        (hasLaw_hyperCoord_fp (.hostRegimeParam h 0 m))
        (hasLaw_hyperCoord_fp (.hostRegimeParam h idx m))
        (c := (1 / 4) * c₀) (μ := -6) (a := 21 / 10) (b₁ := 2 / 5) (b₂ := 2 / 5)
        (M_X := Real.exp ((21 / 10 : ℝ) ^ 2 / 2)) (by positivity) (Real.exp_pos _).le
        (le_of_eq (lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp (.xiHostOs h)) (21 / 10)))
      refine hb.trans_eq (congrArg ENNReal.ofReal ?_)
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hrew : ∀ θ, ENNReal.ofReal (V_cap θ m)
        = ENNReal.ofReal 2 * (
            ENNReal.ofReal ((1 / 4) * (1 / 500) * Real.exp (-6 + (21 / 10) * θ (.xiHostOs h)
              + (2 / 5) * θ (.hostRegimeParam h 0 m) + (2 / 5) * θ (.hostRegimeParam h 4 m)))
            + ENNReal.ofReal ((1 / 4) * (3 / 250) * Real.exp (-6 + (21 / 10) * θ (.xiHostOs h)
              + (2 / 5) * θ (.hostRegimeParam h 0 m) + (2 / 5) * θ (.hostRegimeParam h 5 m)))) :=
      fun θ => by
        dsimp only [V_cap]
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_add (by positivity) (by positivity)]
    simp_rw [hrew]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (by fun_prop)]
    calc _ ≤ ENNReal.ofReal 2 * (
              ENNReal.ofReal ((1 / 4) * (1 / 500) * Real.exp (-6 + (21 / 10 : ℝ) ^ 2 / 2
                + (2 / 5 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2))
              + ENNReal.ofReal ((1 / 4) * (3 / 250) * Real.exp (-6 + (21 / 10 : ℝ) ^ 2 / 2
                + (2 / 5 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2))) := by
          gcongr
          · exact hterm 4 (1 / 500) (by decide) (by norm_num)
          · exact hterm 5 (3 / 250) (by decide) (by norm_num)
      _ = ENNReal.ofReal (2 * fpHostPausedCvar) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul zero_le_two]; congr 1
          unfold fpHostPausedCvar; ring
  have hcoord_eq_Ph : ∀ {c : HyperCoord H R} (hc : Ph c) u v₁ v₂,
      eh.symm (u, v₁) c = eh.symm (u, v₂) c := fun {c} hc u v₁ v₂ => by
    have h1 : eh.symm (u, v₁) c = u ⟨c, hc⟩ := dite_eq_left hc
    have h2 : eh.symm (u, v₂) c = u ⟨c, hc⟩ := dite_eq_left hc
    exact h1.trans h2.symm
  have hcoord_eq_nPh : ∀ {c : HyperCoord H R} (hc : ¬ Ph c) u₁ u₂ v,
      eh.symm (u₁, v) c = eh.symm (u₂, v) c := fun {c} hc u₁ u₂ v => by
    have h1 : eh.symm (u₁, v) c = v ⟨c, hc⟩ := dite_eq_right hc
    have h2 : eh.symm (u₂, v) c = v ⟨c, hc⟩ := dite_eq_right hc
    exact h1.trans h2.symm
  have hcoord_eq_Pd : ∀ (ph : Fin 2) (m : ℤ) u_d v_d,
      ed.symm (u_d, v_d) (.hostPauseCells h ph m)
        = u_d ⟨.hostPauseCells h ph m, rfl⟩ := fun ph m u_d v_d =>
    dite_eq_left (show Pd (.hostPauseCells h ph m) from rfl)
  exact switchedCox_unified_backlog_gt_randomTime_le Ph Pd
    (sw := fun θ => (extractHyper θ) (.swHostCells h))
    (lamSw := fun θ => PathSample.hostSwRate (extractHyper θ) h)
    (fun _ => pausedPath_zero _) (fun _ => pausedPath_monotone _)
    (fun _ => (PathSample.logNorm_pos _ _ _).le)
    (fun u₁ u₂ v => by
      change pausedPath (eh.symm (u₁, v) (.swHostCells h))
        = pausedPath (eh.symm (u₂, v) (.swHostCells h))
      rw [hcoord_eq_nPh (by simp [Ph, isHostPauseHyperCoord])])
    (fun u₁ u₂ v => by
      unfold PathSample.hostSwRate extractHyper extractHyperCoord; dsimp only
      rw [hcoord_eq_nPh (by simp [Ph, isHostPauseHyperCoord])])
    (rate₁ := fun θ m u =>
      let w := PathSample.hostPauseWeight (extractHyper θ) h m
      let μ := w * PathSample.hostPauseMean₁ (extractHyper θ) h m
        + (1 - w) * PathSample.hostPauseMean₂ (extractHyper θ) h m
      w * PathSample.hostBlockLoad (extractHyper θ) h m u 0 / μ)
    (rate₂ := fun θ m u =>
      let w := PathSample.hostPauseWeight (extractHyper θ) h m
      let μ := w * PathSample.hostPauseMean₁ (extractHyper θ) h m
        + (1 - w) * PathSample.hostPauseMean₂ (extractHyper θ) h m
      (1 - w) * PathSample.hostBlockLoad (extractHyper θ) h m u 0 / μ)
    (mean₁ := fun θ m => PathSample.hostPauseMean₁ (extractHyper θ) h m)
    (mean₂ := fun θ m => PathSample.hostPauseMean₂ (extractHyper θ) h m)
    (M₁ := fun θ m =>
      let w := PathSample.hostPauseWeight (extractHyper θ) h m
      let μ := w * PathSample.hostPauseMean₁ (extractHyper θ) h m
        + (1 - w) * PathSample.hostPauseMean₂ (extractHyper θ) h m
      w / μ)
    (M₂ := fun θ m =>
      let w := PathSample.hostPauseWeight (extractHyper θ) h m
      let μ := w * PathSample.hostPauseMean₁ (extractHyper θ) h m
        + (1 - w) * PathSample.hostPauseMean₂ (extractHyper θ) h m
      (1 - w) / μ)
    (fun θ m => (continuous_const.mul (fp_continuous_hostBlockLoad θ h m 0)).div_const _)
    (fun θ m => (continuous_const.mul (fp_continuous_hostBlockLoad θ h m 0)).div_const _)
    (fun θ m u => by
      dsimp only
      have hw0 : 0 < PathSample.hostPauseWeight (extractHyper θ) h m := sigmoid_pos _
      have hw1 : PathSample.hostPauseWeight (extractHyper θ) h m < 1 := sigmoid_lt_one _
      have hm1 : 0 < PathSample.hostPauseMean₁ (extractHyper θ) h m := PathSample.logNorm_pos _ _ _
      have hm2 : 0 < PathSample.hostPauseMean₂ (extractHyper θ) h m := PathSample.logNorm_pos _ _ _
      have hld : 0 ≤ PathSample.hostBlockLoad (extractHyper θ) h m u 0 :=
        mul_nonneg (by norm_num) (softmaxLoad_pos _ 0).le
      exact div_nonneg (mul_nonneg hw0.le hld) (by nlinarith))
    (fun θ m u => by
      dsimp only
      have hw0 : 0 < PathSample.hostPauseWeight (extractHyper θ) h m := sigmoid_pos _
      have hw1 : PathSample.hostPauseWeight (extractHyper θ) h m < 1 := sigmoid_lt_one _
      have hm1 : 0 < PathSample.hostPauseMean₁ (extractHyper θ) h m := PathSample.logNorm_pos _ _ _
      have hm2 : 0 < PathSample.hostPauseMean₂ (extractHyper θ) h m := PathSample.logNorm_pos _ _ _
      have hld : 0 ≤ PathSample.hostBlockLoad (extractHyper θ) h m u 0 :=
        mul_nonneg (by norm_num) (softmaxLoad_pos _ 0).le
      exact div_nonneg (mul_nonneg (by linarith) hld) (by nlinarith))
    (fun θ m u => by
      dsimp only
      have hw0 : 0 < PathSample.hostPauseWeight (extractHyper θ) h m := sigmoid_pos _
      have hw1 : PathSample.hostPauseWeight (extractHyper θ) h m < 1 := sigmoid_lt_one _
      have hm1 : 0 < PathSample.hostPauseMean₁ (extractHyper θ) h m := PathSample.logNorm_pos _ _ _
      have hm2 : 0 < PathSample.hostPauseMean₂ (extractHyper θ) h m := PathSample.logNorm_pos _ _ _
      have hle1 : PathSample.hostBlockLoad (extractHyper θ) h m u 0 ≤ 1 :=
        (hostBlockLoad_lt_quarter (extractHyper θ) h m u 0).le.trans (by norm_num)
      exact div_le_div_of_nonneg_right
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hle1 hw0.le) (by nlinarith))
    (fun θ m u => by
      dsimp only
      have hw0 : 0 < PathSample.hostPauseWeight (extractHyper θ) h m := sigmoid_pos _
      have hw1 : PathSample.hostPauseWeight (extractHyper θ) h m < 1 := sigmoid_lt_one _
      have hm1 : 0 < PathSample.hostPauseMean₁ (extractHyper θ) h m := PathSample.logNorm_pos _ _ _
      have hm2 : 0 < PathSample.hostPauseMean₂ (extractHyper θ) h m := PathSample.logNorm_pos _ _ _
      have hle1 : PathSample.hostBlockLoad (extractHyper θ) h m u 0 ≤ 1 :=
        (hostBlockLoad_lt_quarter (extractHyper θ) h m u 0).le.trans (by norm_num)
      exact div_le_div_of_nonneg_right
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hle1 (by linarith)) (by nlinarith))
    (fun _ _ => (PathSample.logNorm_pos _ _ _).le)
    (fun _ _ => (PathSample.logNorm_pos _ _ _).le)
    (fun θ m u => by
      dsimp only
      have hw0 : 0 < PathSample.hostPauseWeight (extractHyper θ) h m := sigmoid_pos _
      have hw1 : PathSample.hostPauseWeight (extractHyper θ) h m < 1 := sigmoid_lt_one _
      have hm1 : 0 < PathSample.hostPauseMean₁ (extractHyper θ) h m := PathSample.logNorm_pos _ _ _
      have hm2 : 0 < PathSample.hostPauseMean₂ (extractHyper θ) h m := PathSample.logNorm_pos _ _ _
      rw [twoPhase_load_identity hw0 hw1 hm1 hm2]
      exact (hostBlockLoad_lt_quarter (extractHyper θ) h m u 0).le)
    (cell₁ := fun ω m => ω (.hostPauseCells h 0 m))
    (cell₂ := fun ω m => ω (.hostPauseCells h 1 m))
    (fun v_d => by
      let μ_d := Measure.infinitePi fun c : {c : DynCoord H R // Pd c} => dynCoordLaw c.1
      have hind_pi : iIndepFun (fun (c : {c : DynCoord H R // Pd c})
          (u_d : (k : {c : DynCoord H R // Pd c}) → k.1.Val) => u_d c) μ_d :=
        iIndepFun_infinitePi (P := fun c : {c : DynCoord H R // Pd c} => dynCoordLaw c.1)
          (X := fun _ x => x) (fun _ => measurable_id)
      let g : Fin 2 × ℤ → {c : DynCoord H R // Pd c} := fun k =>
        ⟨.hostPauseCells h k.1 k.2, rfl⟩
      have hg_inj : Function.Injective g := fun ⟨p1, m1⟩ ⟨p2, m2⟩ heq => by
        have := congrArg Subtype.val heq
        simp only [g, DynCoord.hostPauseCells.injEq] at this
        exact Prod.ext this.2.1 this.2.2
      have hpre := hind_pi.precomp hg_inj
      have heq : (fun (k : Fin 2 × ℤ) (u_d : (c : {c : DynCoord H R // Pd c}) → c.1.Val) =>
            if k.1 = 0 then ed.symm (u_d, v_d) (.hostPauseCells h 0 k.2)
            else ed.symm (u_d, v_d) (.hostPauseCells h 1 k.2))
          = fun k u_d => u_d (g k) := by
        funext ⟨ph, m⟩ u_d; fin_cases ph
        · change (if (0 : Fin 2) = 0 then _ else _) = _
          rw [ite_eq_left (rfl : (0 : Fin 2) = 0), hcoord_eq_Pd]; rfl
        · change (if (1 : Fin 2) = 0 then _ else _) = _
          rw [ite_eq_right (fun h => absurd h (by decide : (1 : Fin 2) ≠ 0)), hcoord_eq_Pd]; rfl
      change iIndepFun (fun (k : Fin 2 × ℤ) u_d =>
        if k.1 = 0 then ed.symm (u_d, v_d) (.hostPauseCells h 0 k.2)
        else ed.symm (u_d, v_d) (.hostPauseCells h 1 k.2)) μ_d
      rw [heq]; exact hpre)
    (fun v_d m => by
      let c₀ : {c : DynCoord H R // Pd c} := ⟨.hostPauseCells h 0 m, rfl⟩
      have heq : (fun u_d => ed.symm (u_d, v_d) (.hostPauseCells h 0 m)) = fun u_d => u_d c₀ :=
        funext fun u_d => hcoord_eq_Pd 0 m u_d v_d
      change HasLaw (fun u_d => ed.symm (u_d, v_d) (.hostPauseCells h 0 m)) (cellsLaw 1 unitExp) _
      rw [heq]
      exact ⟨(measurable_pi_apply c₀).aemeasurable, Measure.infinitePi_map_eval _ c₀⟩)
    (fun v_d m => by
      let c₁ : {c : DynCoord H R // Pd c} := ⟨.hostPauseCells h 1 m, rfl⟩
      have heq : (fun u_d => ed.symm (u_d, v_d) (.hostPauseCells h 1 m)) = fun u_d => u_d c₁ :=
        funext fun u_d => hcoord_eq_Pd 1 m u_d v_d
      change HasLaw (fun u_d => ed.symm (u_d, v_d) (.hostPauseCells h 1 m)) (cellsLaw 1 unitExp) _
      rw [heq]
      exact ⟨(measurable_pi_apply c₁).aemeasurable, Measure.infinitePi_map_eval _ c₁⟩)
    (L_cap := L_cap) (V_cap := V_cap) (E_load := fpHostPausedLoad) (C_var := fpHostPausedCvar)
    (fun _ _ => by dsimp only [L_cap]; positivity) (fun _ _ => by dsimp only [V_cap]; positivity)
    fpHostPausedLoad_nonneg fpHostPausedCvar_nonneg
    (fun θ m u => by
      dsimp only
      have hw0 : 0 < PathSample.hostPauseWeight (extractHyper θ) h m := sigmoid_pos _
      have hw1 : PathSample.hostPauseWeight (extractHyper θ) h m < 1 := sigmoid_lt_one _
      have hm1 : 0 < PathSample.hostPauseMean₁ (extractHyper θ) h m := PathSample.logNorm_pos _ _ _
      have hm2 : 0 < PathSample.hostPauseMean₂ (extractHyper θ) h m := PathSample.logNorm_pos _ _ _
      rw [twoPhase_load_identity hw0 hw1 hm1 hm2]; exact hL_le θ m u)
    (fun θ m u => by
      dsimp only
      have hw0 : 0 < PathSample.hostPauseWeight (extractHyper θ) h m := sigmoid_pos _
      have hw1 : PathSample.hostPauseWeight (extractHyper θ) h m < 1 := sigmoid_lt_one _
      have hm1 : 0 < PathSample.hostPauseMean₁ (extractHyper θ) h m := PathSample.logNorm_pos _ _ _
      have hm2 : 0 < PathSample.hostPauseMean₂ (extractHyper θ) h m := PathSample.logNorm_pos _ _ _
      have hld : 0 ≤ PathSample.hostBlockLoad (extractHyper θ) h m u 0 :=
        mul_nonneg (by norm_num) (softmaxLoad_pos _ 0).le
      have h1 := twoPhase_var_rate_le hld hw0 hw1 hm1 hm2
      have h2 : PathSample.hostBlockLoad (extractHyper θ) h m u 0
            * PathSample.hostPauseMean₁ (extractHyper θ) h m
          ≤ (1 / 4) * (1 / 500) * Real.exp (-6 + (21 / 10) * θ (.xiHostOs h)
            + (2 / 5) * θ (.hostRegimeParam h 0 m) + (2 / 5) * θ (.hostRegimeParam h 4 m)) := by
        refine (mul_le_mul_of_nonneg_right (hL_le θ m u) hm1.le).trans_eq ?_
        have ha := fp_exp_mul_logNorm (c := 1 / 4) (d := 2 / 1000) (μ₁ := -6) (a₁ := 3 / 2)
          (a₂ := 3 / 5) (b₁ := 2 / 5) (b₂ := 2 / 5) (X := θ (.xiHostOs h))
          (g₁ := θ (.hostRegimeParam h 0 m)) (g₂ := θ (.hostRegimeParam h 4 m)) (by norm_num)
        dsimp only [L_cap]
        unfold PathSample.hostPauseMean₁ PathSample.xiOs extractHyper extractHyperCoord
        simp only [id_eq]; rw [ha]; norm_num
      have h3 : PathSample.hostBlockLoad (extractHyper θ) h m u 0
            * PathSample.hostPauseMean₂ (extractHyper θ) h m
          ≤ (1 / 4) * (3 / 250) * Real.exp (-6 + (21 / 10) * θ (.xiHostOs h)
            + (2 / 5) * θ (.hostRegimeParam h 0 m) + (2 / 5) * θ (.hostRegimeParam h 5 m)) := by
        refine (mul_le_mul_of_nonneg_right (hL_le θ m u) hm2.le).trans_eq ?_
        have ha := fp_exp_mul_logNorm (c := 1 / 4) (d := 12 / 1000) (μ₁ := -6) (a₁ := 3 / 2)
          (a₂ := 3 / 5) (b₁ := 2 / 5) (b₂ := 2 / 5) (X := θ (.xiHostOs h))
          (g₁ := θ (.hostRegimeParam h 0 m)) (g₂ := θ (.hostRegimeParam h 5 m)) (by norm_num)
        dsimp only [L_cap]
        unfold PathSample.hostPauseMean₂ PathSample.xiOs extractHyper extractHyperCoord
        simp only [id_eq]; rw [ha]; norm_num
      dsimp only [V_cap]; linarith)
    (fun m u v₁ v₂ => by
      dsimp only [L_cap]
      rw [hcoord_eq_Ph (show Ph (.xiHostOs h) from rfl) u v₁ v₂,
        hcoord_eq_Ph (show Ph (.hostRegimeParam h 0 m) from ⟨rfl, by decide⟩) u v₁ v₂])
    (fun m u v₁ v₂ => by
      dsimp only [V_cap]
      rw [hcoord_eq_Ph (show Ph (.xiHostOs h) from rfl) u v₁ v₂,
        hcoord_eq_Ph (show Ph (.hostRegimeParam h 0 m) from ⟨rfl, by decide⟩) u v₁ v₂,
        hcoord_eq_Ph (show Ph (.hostRegimeParam h 4 m) from ⟨rfl, by decide⟩) u v₁ v₂,
        hcoord_eq_Ph (show Ph (.hostRegimeParam h 5 m) from ⟨rfl, by decide⟩) u v₁ v₂])
    (fun m => by dsimp only [L_cap]; fun_prop) (fun m => by dsimp only [V_cap]; fun_prop)
    hL_int hV_int hτ_indep hx hmeas_ev

end FullPriorSevenCox

end Unisono.Solutions.Adaptive.Unified
