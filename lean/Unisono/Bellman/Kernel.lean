-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Spec.TraceObjectives
public import Unisono.Solutions.Adaptive.UnifiedBoundKernel

/-! Prices for removing clipping from the finite Bellman comparison.
The scale z is in seconds squared and only enters the analysis. -/
@[expose] public section

namespace Unisono.Solutions.Tight.Bellman
open Unisono.Spec.UnifiedWorldKernel Unisono.Spec.TraceObjectives
open Unisono.Solutions.Adaptive.UnifiedBoundKernel

variable {K : Type} [WorldScalar K] [prior : Unisono.Spec.WorldPrior K]

/-- Maximum mean of the two loops and the play/mute cycle. -/
def slotPrice (mute stop step : K) : K :=
  sMax (sMax mute step) (sDiv (sAdd mute stop) (sAdd s1 s1))

/-- Potential at a playing sample, relative to a muted sample. -/
def playBias (mute stop step : K) : K :=
  sMax s0 (sSub stop (slotPrice mute stop step))

def stepPrice (rate u : K) (c : EvalWeights K) : K :=
  sMul c.roughness (sMul (sMul (speedChangeSq u) rate) (sExp maxClockLogRateK))

def outputPrice (rate u : K) (c : EvalWeights K) : K :=
  slotPrice c.missed c.discontinuities (stepPrice rate u c)

def framePrice (rate drain : K) (c : EvalWeights K) (z : K) : K :=
  let period := sDiv (sExp maxClockLogRateK) rate
  let width := square (sAdd drain period)
  let two := sAdd s1 s1
  sMul period (sAdd (sAdd (sMul c.sync width) (sMul c.latency drain))
    (sMul c.tracking (sAdd (sMul two width) (sMul two z))))

def fourthPrice (rate : K) (c : EvalWeights K) (z : K) : K :=
  sDiv (sMul (sDiv (sExp maxClockLogRateK) rate) c.tracking) (sMul (sAdd s1 s1) z)

/-- E[X⁴] for the target law equals its quantile at two log spreads,
raised to the fourth power. -/
def targetFourth : K := square (square (targetLatencyK (sMul (sAdd s1 s1) targetLogSpreadK)))

/-- One source skip budget in addition to the per-output and per-frame prices. -/
def prefixPrice (rate u drain : K) (c : EvalWeights K) (z : K) : K :=
  sAdd (sAdd c.missed (outputPrice rate u c)) (framePrice rate drain c z)

def comparisonThreshold (rate u drain : K) (c : EvalWeights K) (z : K) : K :=
  sMul (sMul rate (sExp maxClockLogRateK)) (prefixPrice rate u drain c z)

def overflowTail (rate : K) (c : EvalWeights K) (z : K) : K :=
  sMul (sMul rate (sExp maxClockLogRateK)) (sMul (fourthPrice rate c z) targetFourth)

/-- The one-time charge is divided by the scoring horizon. The input
`early` is the upper endpoint of `preCaptureBounds` in samples. -/
def overflowBoundary (rate u drain : K) (c : EvalWeights K) (z early : K) : K :=
  let startup := sMul (outputPrice rate u c) early
  let bias := playBias c.missed c.discontinuities (stepPrice rate u c)
  sAdd (sAdd (sAdd startup bias) (prefixPrice rate u drain c z))
    (sMul (fourthPrice rate c z) targetFourth)

end Unisono.Solutions.Tight.Bellman
