-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Spec.Models.WorldPrior

/-!
# Shared Scalar-Polymorphic `UnifiedWorld` Physics Kernel

Scalar formulas used by the native evaluator and by the controller. Theorems in
`UnifiedWorldKernelBridge` relate specific formulas over `ℝ` to `UnifiedWorld`.
These do not establish equality of the simulated and mathematical trajectory laws.
-/

@[expose] public section

namespace Unisono.Spec.UnifiedWorldKernel

/-- Pure computable scalar arithmetic and order operations (zero axioms), supporting `ℝ`, `ℚ`,
and native `Float` without duplication between formal proofs and numerical evaluation. -/
class AlgScalar (K : Type) where
  zero : K
  one : K
  add : K → K → K
  sub : K → K → K
  mul : K → K → K
  div : K → K → K
  neg : K → K
  ofNat : Nat → K
  ofInt : Int → K
  ofFrac : Int → Nat → K
  le : K → K → Bool
  lt : K → K → Bool
  min : K → K → K
  max : K → K → K
  abs : K → K
  sqrt : K → K
  floorNat : K → Nat
  floorInt : K → Int

/-- Transcendental scalar operations required by `UnifiedWorld` physics and analytical bounds. -/
class WorldScalar (K : Type) extends AlgScalar K where
  exp : K → K
  log : K → K
  tanh : K → K
  fract : K → K

/-- Native IEEE-754 `Float` instance for fast Lean simulation and bound evaluation. -/
instance : WorldScalar Float where
  zero := 0.0
  one := 1.0
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  div := (· / ·)
  neg := (- ·)
  ofNat n := n.toFloat
  ofInt z := if z < 0 then -((-z).toNat.toFloat) else z.toNat.toFloat
  ofFrac num den :=
    let nf : Float := if num < 0 then -((-num).toNat.toFloat) else num.toNat.toFloat
    nf / den.toFloat
  le a b := decide (a ≤ b)
  lt a b := decide (a < b)
  min a b := if a ≤ b then a else b
  max a b := if a ≤ b then b else a
  abs a := Float.abs a
  sqrt := Float.sqrt
  floorNat a := if a ≤ 0.0 then 0 else (Float.floor a).toUInt64.toNat
  floorInt a :=
    let f := Float.floor a
    if f < 0.0 then -(Int.ofNat (-f).toUInt64.toNat) else Int.ofNat f.toUInt64.toNat
  exp := Float.exp
  log := Float.log
  tanh := Float.tanh
  fract a := a - Float.floor a

section Formulas

variable {K : Type} [WorldScalar K]

abbrev s0 : K := AlgScalar.zero
abbrev s1 : K := AlgScalar.one
abbrev sAdd (a b : K) : K := AlgScalar.add a b
abbrev sSub (a b : K) : K := AlgScalar.sub a b
abbrev sMul (a b : K) : K := AlgScalar.mul a b
abbrev sDiv (a b : K) : K := AlgScalar.div a b
abbrev sNeg (a : K) : K := AlgScalar.neg a
abbrev sQ (n : Int) (d : Nat) : K := AlgScalar.ofFrac n d
abbrev sMin (a b : K) : K := AlgScalar.min a b
abbrev sMax (a b : K) : K := AlgScalar.max a b
abbrev sExp (a : K) : K := WorldScalar.exp a
abbrev sLog (a : K) : K := WorldScalar.log a
abbrev sTanh (a : K) : K := WorldScalar.tanh a

/-- Physical crystal log-rate saturation limit `±500 ppm` (`5 / 10000`). -/
def maxClockLogRateK : K := sQ 5 10000

/-- Logistic sigmoid `(1 + exp (-x))⁻¹`. -/
def sigmoidK (x : K) : K := sDiv s1 (sAdd s1 (sExp (sNeg x)))

/-- Smooth bounded modulation `(1 + tanh z) / 2 ∈ (0, 1)`. -/
def unitModK (z : K) : K := sDiv (sAdd s1 (sTanh z)) (sQ 2 1)

/-- Log-Normal transform `exp (μ + σ * g)`. -/
def logNormK (μ σ g : K) : K := sExp (sAdd μ (sMul σ g))

/-- Infer a lognormal scale from two physical quantiles. They are the values
at standard normal scores `-z` and `z`. Inputs require `0 < lower < upper`
and `0 < z`. There is no assumed number of decades or tail probability. -/
def scaleFromBandK (lower upper z : K) : Scale K :=
  let lo := sLog lower
  let hi := sLog upper
  let two := sAdd s1 s1
  ⟨sExp (sDiv (sAdd lo hi) two), sDiv (sSub hi lo) (sMul two z)⟩

/-- Smoothly clamped log-rate in `(-maxClockLogRate, maxClockLogRate)`. -/
def clampLogRateK (x : K) : K :=
  sMul maxClockLogRateK (sTanh (sDiv x maxClockLogRateK))

/-- Two-component softmax load `exp a_k / (1 + exp a0 + exp a1)`. -/
def softmaxLoad2K (a0 a1 : K) (isSecond : Bool) : K :=
  let e0 := sExp a0
  let e1 := sExp a1
  let den := sAdd s1 (sAdd e0 e1)
  sDiv (if isSecond then e1 else e0) den

/-- The failure threshold for the next attempt, the next binary backoff
multiplier, and the multiplier selected by the common uniform draw. Keeping
the same draw couples delay to exhaustion. This recurrence also defines
the real-valued world, before `WorldScalar ℝ` is instantiated. -/
def retrySteps {A : Type} (mul add : A → A → A) (lt : A → A → Bool)
    (zero one p u : A) : Nat → A × A × A
  | 0 => (p, one, zero)
  | n + 1 =>
    let prev := retrySteps mul add lt zero one p u n
    (mul prev.1 p, add prev.2.1 prev.2.1,
      if lt u prev.1 then prev.2.1 else prev.2.2)

variable [prior : WorldPrior K]

def macRetryBackoffK (p u : K) : K :=
  (retrySteps sMul sAdd AlgScalar.lt s0 s1 p u prior.retryLimit).2.2

def macExhaustionK (p : K) : K :=
  (retrySteps sMul sAdd AlgScalar.lt s0 s1 p s0 prior.retryLimit).1

/-- Persistent Gaussian network score with a shared component and a host component. -/
def xiNetK (xiGlobal xiHost : K) : K :=
  sAdd (sMul prior.sharedNetwork xiGlobal) (sMul prior.privateNetwork xiHost)

/-- Round-trip propagation floor for distinct hosts. The prior sets the conditional
median at zero network and route scores. -/
def baseRttK (wn xiPair gRtt : K) : K :=
  let drv := sAdd wn (sMul prior.routeRtt xiPair)
  logNormK (sAdd (sLog prior.rtt.median) (sMul prior.rtt.slope drv)) prior.rtt.logSd gRtt

/-- Logit-normal asymmetry spread for `i ≠ j`. -/
def splitSpreadK (wn xiPair gSp : K) : K :=
  let drv := sAdd wn (sMul prior.routeSplit xiPair)
  sMul prior.splitCap
    (sigmoidK (sAdd (sAdd prior.split.intercept (sMul prior.split.slope drv)) (sMul prior.split.sd gSp)))

/-- Coefficient of the squared shift in the affinity bound for a
logit-normal direction share with log-odds standard deviation ν.
The two moments expand (2 + exp x + exp (-x))², with and without
the squared Gaussian innovation, for x = ν Z. -/
def splitShiftInfoK (ν : K) : K :=
  let v := sMul ν ν
  let two := sAdd s1 s1
  let four := sMul two two
  -- Squaring the reciprocal derivative gives a constant term 2²+2,
  -- two cross terms for each sign and the two squared exponentials.
  let center := sAdd four two
  let cross := sMul (sMul two four) (sExp (sDiv v two))
  let sides := sMul two (sExp (sMul two v))
  let m₀ := sAdd (sAdd center cross) sides
  let m₂ := sAdd (sAdd center (sMul (sAdd s1 v) cross)) (sMul (sAdd s1 (sMul four v)) sides)
  sDiv (sAdd (sDiv m₂ v) m₀) four

/-- Per-host NIC TX/RX base floor scale. -/
def hostNicScaleK (xiN gNic : K) : K :=
  logNormK (sAdd (sLog prior.nic.median) (sMul prior.nic.slope xiN)) prior.nic.logSd gNic

def txNicBaseK (nicScale gSplit : K) : K :=
  sMul (sMul prior.nicShare nicScale) (sigmoidK (sMul prior.nicSplitWidth gSplit))

def rxNicBaseK (nicScale gSplit : K) : K :=
  sMul (sMul prior.nicShare nicScale) (sigmoidK (sMul (sNeg prior.nicSplitWidth) gSplit))

/-- Clock and oscillator hyperprior scales. -/
def skewScaleK (g : K) : K := logNormK (sLog prior.skew.median) prior.skew.logSd g
def wanderAmpK (g : K) : K := logNormK (sLog prior.wander.median) prior.wander.logSd g
def wanderTimeK (isBand1 : Bool) (g : K) : K :=
  let law := if isBand1 then prior.longBand else prior.shortBand
  logNormK (sLog law.median) law.logSd g
def hostOffsetScaleK (g : K) : K := logNormK (sLog prior.offset.median) prior.offset.logSd g

/-- One independent Gaussian mark per Poisson clock or OU time scale.
The population can share a law across families or specify distinct laws. -/
def scaleDrawK (law : Scale K) (g : K) : K := logNormK (sLog law.median) law.logSd g

def swRateHostK (g : K) : K := scaleDrawK prior.hostSwitchRate g
def swRateLinkK (g : K) : K := scaleDrawK prior.linkSwitchRate g
def swRateChannelK (g : K) : K := scaleDrawK prior.channelSwitchRate g
def swRateTargetK (g : K) : K := scaleDrawK prior.targetSwitchRate g
def pairTimeK (g : K) : K := scaleDrawK prior.pairTime g

/-- Host blocking duty cycle (`isStorm = false`: OS pause; `true`: medium storm). -/
def hostBlockLoadK (xiO xiN p0 p1 p2 p3 gp0 gp1 : K) (isStorm : Bool) : K :=
  let a0 := sAdd (sAdd (sAdd prior.osLoad.intercept (sMul prior.osLoad.slope xiO)) (sMul prior.osLoad.sd p0))
    (sMul (sigmoidK (sMul prior.loadModulationWidth p1)) (sTanh gp0))
  let a1 := sAdd (sAdd (sAdd prior.mediumLoad.intercept (sMul prior.mediumLoad.slope xiN)) (sMul prior.mediumLoad.sd p2))
    (sMul (sigmoidK (sMul prior.loadModulationWidth p3)) (sTanh gp1))
  sMul prior.hostLoadCap (softmaxLoad2K a0 a1 isStorm)

def hostPauseMean1K (xiO p4 : K) : K :=
  logNormK (sAdd (sLog prior.osPause.first) (sMul prior.osPause.slope xiO)) prior.osPause.logSd p4
def hostPauseMean2K (xiO p5 : K) : K :=
  logNormK (sAdd (sLog prior.osPause.second) (sMul prior.osPause.slope xiO)) prior.osPause.logSd p5
def hostPauseWeightK (p6 : K) : K :=
  sigmoidK (sAdd prior.mixtureCenter (sMul prior.mixtureWidth p6))

def hostStormMean1K (xiN p7 : K) : K :=
  logNormK (sAdd (sLog prior.mediumStorm.first) (sMul prior.mediumStorm.slope xiN)) prior.mediumStorm.logSd p7
def hostStormMean2K (xiN p8 : K) : K :=
  logNormK (sAdd (sLog prior.mediumStorm.second) (sMul prior.mediumStorm.slope xiN)) prior.mediumStorm.logSd p8
def hostStormWeightK (xiN p9 : K) : K :=
  sigmoidK (sAdd (sSub prior.mixtureCenter (sMul prior.stormMixSensitivity xiN)) (sMul prior.mixtureWidth p9))

/-- Directed-link blocking duty cycle (`isOutage = false`: link pause; `true`: burst outage). -/
def linkBlockLoadK (wn p0 p1 p2 p3 gp0 gp1 : K) (isOutage : Bool) : K :=
  let a0 := sAdd (sAdd (sAdd prior.linkLoad.intercept (sMul prior.linkLoad.slope wn)) (sMul prior.linkLoad.sd p0))
    (sMul (sigmoidK (sMul prior.loadModulationWidth p1)) (sTanh gp0))
  let a1 := sAdd (sAdd (sAdd prior.outageLoad.intercept (sMul prior.outageLoad.slope wn)) (sMul prior.outageLoad.sd p2))
    (sMul (sigmoidK (sMul prior.loadModulationWidth p3)) (sTanh gp1))
  sMul prior.linkLoadCap (softmaxLoad2K a0 a1 isOutage)

def linkPauseMean1K (wn p4 : K) : K :=
  logNormK (sAdd (sLog prior.linkPause.first) (sMul prior.linkPause.slope wn)) prior.linkPause.logSd p4
def linkPauseMean2K (wn p5 : K) : K :=
  logNormK (sAdd (sLog prior.linkPause.second) (sMul prior.linkPause.slope wn)) prior.linkPause.logSd p5
def linkPauseWeightK (p6 : K) : K :=
  sigmoidK (sAdd prior.mixtureCenter (sMul prior.mixtureWidth p6))

def outageMean1K (wn p7 : K) : K :=
  logNormK (sAdd (sLog prior.outage.first) (sMul prior.outage.slope wn)) prior.outage.logSd p7
def outageMean2K (wn p8 : K) : K :=
  logNormK (sAdd (sLog prior.outage.second) (sMul prior.outage.slope wn)) prior.outage.logSd p8
def outageWeightK (wn p9 : K) : K :=
  sigmoidK (sAdd (sSub prior.mixtureCenter (sMul prior.stormMixSensitivity wn)) (sMul prior.mixtureWidth p9))

/-- Storm-gated burst-loss duty cycle and durations. -/
def stormLossLoadK (wn p10 p11 gp2 : K) : K :=
  sMul prior.lossLoadCap (sigmoidK (sAdd (sAdd (sAdd prior.lossLoad.intercept (sMul prior.lossLoad.slope wn)) (sMul prior.lossLoad.sd p10))
    (sMul (sigmoidK (sMul prior.loadModulationWidth p11)) (sTanh gp2))))
def stormLossMean1K (p12 : K) : K := logNormK (sLog prior.lossShort.median) prior.lossShort.logSd p12
def stormLossMean2K (p13 : K) : K := logNormK (sLog prior.lossLong.median) prior.lossLong.logSd p13
def stormLossWeightK (p14 : K) : K := sigmoidK (sAdd prior.mixtureCenter (sMul prior.mixtureWidth p14))

/-- Shared RF channel storm duty cycle and durations. -/
def channelStormLoadK (xiC p0 p1 gp : K) : K :=
  sMul prior.channelLoadCap (sigmoidK (sAdd (sAdd (sAdd prior.channelLoad.intercept (sMul prior.channelLoad.slope xiC)) (sMul prior.channelLoad.sd p0))
    (sMul (sigmoidK (sMul prior.loadModulationWidth p1)) (sTanh gp))))
def channelStormMean1K (xiC p2 : K) : K :=
  logNormK (sAdd (sLog prior.channelStorm.first) (sMul prior.channelStorm.slope xiC)) prior.channelStorm.logSd p2
def channelStormMean2K (xiC p3 : K) : K :=
  logNormK (sAdd (sLog prior.channelStorm.second) (sMul prior.channelStorm.slope xiC)) prior.channelStorm.logSd p3
def channelStormWeightK (xiC p4 : K) : K :=
  sigmoidK (sAdd (sSub prior.mixtureCenter (sMul prior.stormMixSensitivity xiC)) (sMul prior.mixtureWidth p4))

/-- Per-link FIFO MAC retry HOL blocking load and mean duration. -/
def macHolLoadK (wn p0 : K) : K :=
  sMul prior.stallCap (sigmoidK (sAdd (sAdd prior.stallLoad.intercept (sMul prior.stallLoad.slope wn)) (sMul prior.stallLoad.sd p0)))
def macHolMeanK (p1 : K) : K := logNormK (sLog prior.stallDuration.median) prior.stallDuration.logSd p1

/-- Beacon power-save interval and buffering amplitude. -/
def beaconPeriodK (g : K) : K := logNormK (sLog prior.beaconPeriod.median) prior.beaconPeriod.logSd g
def beaconAmpK (wn p : K) : K :=
  sMul prior.beaconCap (sigmoidK (sAdd (sAdd prior.beaconLoad.intercept (sMul prior.beaconLoad.slope wn)) (sMul prior.beaconLoad.sd p)))

/-- Persistent device driver timestamp-bias load, mean duration, and step amplitude. -/
def devBiasLoadK (xiO p0 : K) : K :=
  sMul prior.biasCap (sigmoidK (sAdd (sAdd prior.biasLoad.intercept (sMul prior.biasLoad.slope xiO)) (sMul prior.biasLoad.sd p0)))
def devBiasMeanK (p1 : K) : K := logNormK (sLog prior.biasDuration.median) prior.biasDuration.logSd p1
def devBiasAmpK (p2 : K) : K := logNormK (sLog prior.biasSize.median) prior.biasSize.logSd p2

/-- Dynamic baseline delay parameters and route-jump rate. -/
def routeJumpRateK (p17 : K) : K := logNormK (sLog prior.routeRate.median) prior.routeRate.logSd p17
def dynBasePairAmpK (wn p15 : K) : K :=
  logNormK (sAdd (sLog prior.pairWander.median) (sMul prior.pairWander.slope wn)) prior.pairWander.logSd p15
def dynBaseDirAmpK (wn xiPair p16 : K) : K :=
  logNormK (sAdd (sLog prior.directionWander.median)
    (sMul prior.directionWander.slope (sAdd wn (sMul prior.routeDirection xiPair)))) prior.directionWander.logSd p16
def dynBaseJmpScaleK (wn p18 : K) : K :=
  logNormK (sAdd (sLog prior.routeJump.median) (sMul prior.routeJump.slope wn)) prior.routeJump.logSd p18

/-- Jitter redraw rates, base scales, and volatility amplitudes. -/
def txJitRateK (xiN p : K) : K := logNormK (sAdd (sLog prior.hostRedraw.median) (sMul prior.hostRedraw.slope xiN)) prior.hostRedraw.logSd p
def ownJitRateK (wn p : K) : K := logNormK (sAdd (sLog prior.linkRedraw.median) (sMul prior.linkRedraw.slope wn)) prior.linkRedraw.logSd p
def txJitScaleK (xiN p : K) : K :=
  logNormK (sAdd (sLog prior.hostJitter.median) (sMul prior.hostJitter.slope xiN)) prior.hostJitter.logSd p
def ownJitScaleK (wn p : K) : K :=
  logNormK (sAdd (sLog prior.linkJitter.median) (sMul prior.linkJitter.slope wn)) prior.linkJitter.logSd p
def pktJitScaleK (wn p : K) : K :=
  logNormK (sAdd (sLog prior.packetJitter.median) (sMul prior.packetJitter.slope wn)) prior.packetJitter.logSd p
def jitVolK (p : K) : K := sigmoidK (sAdd prior.volatilityCenter (sMul prior.volatilityWidth p))

/-- MAC failure probability, retry slot, storm couplings, and independent drop probability. -/
def macFailProbK (wn p28 linkGp6 chGp stormBoost : K) : K :=
  sMul prior.failureCap (sigmoidK (sAdd (sAdd (sAdd
    (sAdd (sAdd prior.failure.intercept (sMul prior.failure.slope wn)) (sMul prior.failure.sd p28))
    (sMul prior.linkFailureMod (sTanh linkGp6)))
    (sMul prior.channelFailureMod (sTanh chGp)))
    (sMul prior.stormBoost stormBoost)))

def macRetrySlotK (wn p29 : K) : K :=
  logNormK (sAdd (sLog prior.retrySlot.median) (sMul prior.retrySlot.slope wn)) prior.retrySlot.logSd p29

def stormCouplingK (xiN p16 gp1 : K) : K :=
  sMul (sigmoidK (sAdd (sAdd prior.coupling.intercept (sMul prior.coupling.slope xiN)) (sMul prior.coupling.sd p16)))
    (sExp (sMul prior.couplingMod (sTanh gp1)))

def stormJitterFactorK (xiN p17 gp1 : K) : K :=
  sMul (logNormK (sAdd prior.jitterBoost.intercept (sMul prior.jitterBoost.slope xiN)) prior.jitterBoost.sd p17)
    (sExp (sMul prior.couplingMod (sTanh gp1)))

def channelCouplingK (wn p24 chGp : K) : K :=
  sMul (sigmoidK (sAdd (sAdd prior.coupling.intercept (sMul prior.coupling.slope wn)) (sMul prior.coupling.sd p24)))
    (sExp (sMul prior.couplingMod (sTanh chGp)))

def channelJitterFactorK (wn p25 chGp : K) : K :=
  sMul (logNormK (sAdd prior.jitterBoost.intercept (sMul prior.jitterBoost.slope wn)) prior.jitterBoost.sd p25)
    (sExp (sMul prior.couplingMod (sTanh chGp)))

def dropProbK (wn p26 p27 gp6 : K) : K :=
  sigmoidK (sAdd (sAdd (sAdd prior.drop.intercept (sMul prior.drop.slope wn)) (sMul prior.drop.sd p26))
    (sMul (sigmoidK (sMul prior.dropModWidth p27)) (sTanh gp6)))

/-- Audio-device callback jitter, report error, and target latency formulas. -/
def devCbScaleK (xiO p0 : K) : K :=
  logNormK (sAdd (sLog prior.callback.median) (sMul prior.callback.slope xiO)) prior.callback.logSd p0
def devRepStdK (p2 : K) : K := logNormK (sLog prior.report.median) prior.report.logSd p2
def devRepTimeK (g : K) : K := logNormK (sLog prior.reportTime.median) prior.reportTime.logSd g
def devQuantStepK (g : K) : K := logNormK (sLog prior.quantization.median) prior.quantization.logSd g
def devOutProbK (xiO p4 gp2 : K) : K :=
  sMul prior.outlierCap (sigmoidK (sAdd (sAdd (sAdd prior.outlier.intercept (sMul prior.outlier.slope xiO)) (sMul prior.outlier.sd p4))
    (sMul prior.outlierMod (sTanh gp2))))
def devOutAmpK (p5 : K) : K := logNormK (sLog prior.outlierSize.median) prior.outlierSize.logSd p5
def devPBiasK (xiO p6 p7 : K) : K :=
  sMul (logNormK (sAdd (sLog prior.pauseBias.median) (sMul prior.pauseBias.slope xiO)) prior.pauseBias.logSd p6) (sTanh p7)
def targetLogSpreadK : K := prior.target.logSd
def targetLatencyK (p0 : K) : K := logNormK (sLog prior.target.median) targetLogSpreadK p0

end Formulas

end Unisono.Spec.UnifiedWorldKernel
