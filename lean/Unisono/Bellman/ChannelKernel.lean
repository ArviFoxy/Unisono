-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Solutions.Adaptive.UnifiedAlgKernel

/-!
# Shared-channel reference for the deadline comparison

Keep the actual sender unchanged. Evaluate the effect of replacing
only the radio inputs to the deadline test at a fixed margin.
-/
@[expose] public section
namespace Unisono.Solutions.Tight.Bellman.Channel
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel

variable {K : Type} [WorldScalar K] [prior : Unisono.Spec.WorldPrior K]

/-- For a unit Gaussian score and an independent regime innovation,
take the mean odds before normalization and GP modulation. -/
def logMeanOdds (a : Unisono.Spec.Logit K) : K :=
  sAdd a.intercept (sDiv (sAdd (squared a.slope) (squared a.sd)) (sQ 2 1))

/-- Duration mean under the odds weighting. A common score contributes
the covariance between the load logit and the log duration. -/
def weightedPhaseMean (a : Unisono.Spec.Logit K) (d : Unisono.Spec.Durations K)
    (median : K) : K :=
  let shift := sMul a.slope d.slope
  let variance := sAdd (squared d.slope) (squared d.logSd)
  logNormK (sAdd (sLog median) shift) variance (sQ 1 2)

def channelLogOdds : K := logMeanOdds prior.channelLoad

def channelPhaseMean (median : K) : K :=
  weightedPhaseMean prior.channelLoad prior.channelStorm median

/-- Normalize the mean odds. This estimates the unobserved channel's
load and bounds its direct forecast tail at every nonnegative slack. -/
def forecastChannelLoad : K :=
  sMul prior.channelLoadCap (sigmoidK channelLogOdds)

/-- An odds-weighted reference, with the mixture evaluated at the
tilted center. Coupling and all other route fields stay as observed. -/
def reference (rc : LinkForecast K) : LinkForecast K :=
  {rc with chStormRho := forecastChannelLoad, chStormM1 := channelPhaseMean prior.channelStorm.first
           chStormM2 := channelPhaseMean prior.channelStorm.second
           chStormW := channelStormWeightK prior.channelLoad.slope s0}

/-- Bound the two channels' positive contributions separately. The
burst loss gated by the queue costs at most one extra load fraction. -/
def charge (ρ : K) : K := sAdd ρ (sMul ρ prior.lossLoadCap)

/-- The largest attainable load over the sender's clamped score, for
either slope sign and even when the clamp endpoints are reversed. -/
def peakLoad (kn : TightKnobs K) : K :=
  let load := fun z => channelStormLoadK z s0 s0 s0
  sMax (load kn.bayesMinZ) (load (sMax kn.bayesMinZ kn.bayesMaxZ))

/-- The interval between two deadlines pays at most one charge per
forecast, regardless of which deadline is earlier. -/
def replacementLimit (kn : TightKnobs K) : K :=
  sAdd (sMin s1 (charge (peakLoad kn))) (sMin s1 (charge forecastChannelLoad))

end Unisono.Solutions.Tight.Bellman.Channel
