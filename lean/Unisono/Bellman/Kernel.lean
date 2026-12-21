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

/-- At latency in [-period, drain] and a positive target, the worst
error occurs at an endpoint. Budget the early endpoint up to √z. -/
def trackingBudget (period drain z : K) : K :=
  sMax (square drain) (square (sAdd period (AlgScalar.sqrt z)))

def framePrice (rate drain : K) (c : EvalWeights K) (z : K) : K :=
  let period := sDiv (sExp maxClockLogRateK) rate
  let width := square (sAdd drain period)
  sMul period (sAdd (sAdd (sMul c.sync width) (sMul c.latency drain))
    (sMul c.tracking (trackingBudget period drain z)))

/-- Coefficient of the fourth moment in the excess over the budget.
The factor 1 + period/√z comes from the tangent to the early endpoint
as a function of squared target latency. -/
def fourthPrice (rate : K) (c : EvalWeights K) (z : K) : K :=
  let period := sDiv (sExp maxClockLogRateK) rate
  let slope := sAdd s1 (sDiv period (AlgScalar.sqrt z))
  let two := sAdd s1 s1
  sDiv (sMul (sMul period c.tracking) slope) (sMul (sMul two two) z)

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

/-- Variance of the log scale contributed by the shared OS draw and
the independent mark selected by the host switch. -/
def callbackVariance : K :=
  responseVariance prior.callback.slope s1 prior.callback.logSd

/-- In the least favorable modulation the scale is the unmodulated
draw times exp(-1). Work in log units even at very small medians. -/
def callbackLogRatio (threshold : K) : K :=
  sSub (sAdd (sLog threshold) s1) (sLog prior.callback.median)

/-- Shift the two Gaussian draws in proportion to their loadings.
A larger shift improves the jitter term and costs a quadratic penalty.
The comparison holds for every real tilt and positive time threshold. -/
def callbackMissLower (threshold tilt : K) : K :=
  let v : K := callbackVariance
  let two := sAdd s1 s1
  let mean := sAdd (callbackLogRatio threshold) (sMul v (sSub (sDiv s1 two) tilt))
  sExp (sSub (sNeg (sExp mean)) (sDiv (sMul v (square tilt)) two))

/-- Average forced misses per second at one receiver. Each sample in
the block has its own slack and may use its own analysis tilt. -/
def receiverRate (rate lead : K) (block : Nat) (tilt : K → K) : K :=
  let blocks := sDiv (sMul rate (sExp (sNeg maxClockLogRateK))) (AlgScalar.ofNat block)
  let misses := (List.range block).foldl (fun acc j =>
    let t := sMul (sExp maxClockLogRateK) (sAdd lead (sDiv (AlgScalar.ofNat j) rate))
    sAdd acc (callbackMissLower t (tilt t))) s0
  sMul blocks misses

end Unisono.Solutions.Tight.Bellman
