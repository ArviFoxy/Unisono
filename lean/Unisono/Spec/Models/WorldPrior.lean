-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Lean.Data.Json

/-!
# Distributions of physical parameters

A prior describes a population. Its parameters are independent of the random
draws in `HyperSpace`. The law has no default instance. Time is in seconds,
frequencies are in inverse seconds, and log spreads use natural logarithms.
-/

@[expose] public section

namespace Unisono.Spec

/-- Positive random scale with log equal to `log median + logSd * Z`. -/
structure Scale (K : Type) where
  median : K
  logSd : K
  deriving Lean.ToJson, Lean.FromJson

/-- The log median shifts by `slope * score` before the independent draw. -/
structure Exposure (K : Type) where
  median : K
  slope : K
  logSd : K
  deriving Lean.ToJson, Lean.FromJson

/-- Two independent conditional draws of exponential mean durations.
A shared score shifts both log medians, preserving dependence. -/
structure Durations (K : Type) where
  first : K
  second : K
  slope : K
  logSd : K
  deriving Lean.ToJson, Lean.FromJson

/-- Normal driver `intercept + slope * score + sd * Z`, before the link function. -/
structure Logit (K : Type) where
  intercept : K
  slope : K
  sd : K
  deriving Lean.ToJson, Lean.FromJson

/-- Public population law. A value of this type contains no realized
environment scores, Gaussian paths, timestamps or packet outcomes. -/
class WorldPrior (K : Type) where
  -- Latent network scores and static path asymmetry
  sharedNetwork : K
  privateNetwork : K
  rtt : Exposure K
  routeRtt : K
  /-- Upper endpoint of the standard deviation of directional log odds.
  The resulting time share lies in (0,1) for any positive spread. -/
  splitCap : K
  split : Logit K
  routeSplit : K
  nic : Exposure K
  nicShare : K
  nicSplitWidth : K
  -- Host and device oscillators
  skew : Scale K
  wander : Scale K
  shortBand : Scale K
  longBand : Scale K
  offset : Scale K
  deviceCouplingWidth : K
  startupStd : K
  -- Switch rates in inverse seconds and correlation times in seconds
  hostSwitchRate : Scale K
  linkSwitchRate : Scale K
  channelSwitchRate : Scale K
  targetSwitchRate : Scale K
  hostModulationTime : Scale K
  linkModulationTime : Scale K
  deviceModulationTime : Scale K
  channelModulationTime : Scale K
  pairTime : Scale K
  target : Scale K
  -- Mixtures of interruption durations and conditional load logits
  hostLoadCap : K
  osLoad : Logit K
  mediumLoad : Logit K
  linkLoadCap : K
  linkLoad : Logit K
  outageLoad : Logit K
  lossLoadCap : K
  lossLoad : Logit K
  channelLoadCap : K
  channelLoad : Logit K
  loadModulationWidth : K
  osPause : Durations K
  mediumStorm : Durations K
  linkPause : Durations K
  outage : Durations K
  lossShort : Scale K
  lossLong : Scale K
  channelStorm : Durations K
  mixtureCenter : K
  mixtureWidth : K
  stormMixSensitivity : K
  -- MAC stalls and beacon buffering
  stallCap : K
  stallLoad : Logit K
  stallDuration : Scale K
  beaconPeriod : Scale K
  beaconCap : K
  beaconLoad : Logit K
  -- Route changes and jitter
  routeRate : Scale K
  pairWander : Exposure K
  directionWander : Exposure K
  routeDirection : K
  routeJump : Exposure K
  hostRedraw : Exposure K
  linkRedraw : Exposure K
  hostJitter : Exposure K
  linkJitter : Exposure K
  packetJitter : Exposure K
  volatilityCenter : K
  volatilityWidth : K
  -- Packet loss, retransmission and shared contention
  failureCap : K
  failure : Logit K
  linkFailureMod : K
  channelFailureMod : K
  stormBoost : K
  /-- Link-layer protocol allowance after the initial attempt. -/
  retryLimit : Nat
  retrySlot : Exposure K
  coupling : Logit K
  jitterBoost : Logit K
  couplingMod : K
  drop : Logit K
  dropModWidth : K
  -- Callback jitter and timestamp errors
  biasCap : K
  biasLoad : Logit K
  biasDuration : Scale K
  biasSize : Scale K
  callback : Exposure K
  report : Scale K
  reportTime : Scale K
  quantization : Scale K
  outlierCap : K
  outlier : Logit K
  outlierMod : K
  outlierSize : Scale K
  pauseBias : Exposure K
  deriving Lean.ToJson, Lean.FromJson

/-- Domain of the logarithms, standard deviations and widths in the law.
Slopes and logit centers are signed. -/
def WorldPrior.positiveInputs {K : Type} (p : WorldPrior K) : List K :=
  [p.sharedNetwork, p.privateNetwork, p.rtt.median, p.rtt.logSd, p.split.sd, p.splitCap,
   p.nic.median, p.nic.logSd, p.nicSplitWidth, p.skew.median, p.skew.logSd, p.wander.median,
   p.wander.logSd, p.shortBand.median, p.shortBand.logSd, p.longBand.median, p.longBand.logSd,
   p.offset.median, p.offset.logSd, p.deviceCouplingWidth, p.startupStd,
   p.hostSwitchRate.median, p.hostSwitchRate.logSd, p.linkSwitchRate.median, p.linkSwitchRate.logSd,
   p.channelSwitchRate.median, p.channelSwitchRate.logSd, p.targetSwitchRate.median, p.targetSwitchRate.logSd,
   p.hostModulationTime.median, p.hostModulationTime.logSd, p.linkModulationTime.median, p.linkModulationTime.logSd,
   p.deviceModulationTime.median, p.deviceModulationTime.logSd, p.channelModulationTime.median, p.channelModulationTime.logSd,
   p.pairTime.median, p.pairTime.logSd, p.target.median, p.target.logSd,
   p.osLoad.sd, p.mediumLoad.sd, p.linkLoad.sd, p.outageLoad.sd, p.lossLoad.sd, p.channelLoad.sd,
   p.loadModulationWidth, p.osPause.first, p.osPause.second, p.osPause.logSd, p.mediumStorm.first,
   p.mediumStorm.second, p.mediumStorm.logSd, p.linkPause.first, p.linkPause.second,
   p.linkPause.logSd, p.outage.first, p.outage.second, p.outage.logSd, p.lossShort.median,
   p.lossShort.logSd, p.lossLong.median, p.lossLong.logSd, p.channelStorm.first,
   p.channelStorm.second, p.channelStorm.logSd, p.mixtureWidth, p.stallLoad.sd,
   p.stallDuration.median, p.stallDuration.logSd, p.beaconPeriod.median, p.beaconPeriod.logSd,
   p.beaconLoad.sd, p.routeRate.median, p.routeRate.logSd, p.pairWander.median, p.pairWander.logSd,
   p.directionWander.median, p.directionWander.logSd, p.routeJump.median, p.routeJump.logSd,
   p.hostRedraw.median, p.hostRedraw.logSd, p.linkRedraw.median, p.linkRedraw.logSd,
   p.hostJitter.median, p.hostJitter.logSd, p.linkJitter.median, p.linkJitter.logSd,
   p.packetJitter.median, p.packetJitter.logSd, p.volatilityWidth, p.failure.sd, p.retrySlot.median,
   p.retrySlot.logSd, p.coupling.sd, p.jitterBoost.sd, p.drop.sd, p.dropModWidth, p.biasLoad.sd,
   p.biasDuration.median, p.biasDuration.logSd, p.biasSize.median, p.biasSize.logSd,
   p.callback.median, p.callback.logSd, p.report.median, p.report.logSd, p.reportTime.median,
   p.reportTime.logSd, p.quantization.median, p.quantization.logSd, p.outlier.sd,
   p.outlierSize.median, p.outlierSize.logSd, p.pauseBias.median, p.pauseBias.logSd]

/-- Dimensionless fractions and probability/load caps. -/
def WorldPrior.fractions {K : Type} (p : WorldPrior K) : List K :=
  [p.nicShare, p.hostLoadCap, p.linkLoadCap, p.lossLoadCap,
   p.channelLoadCap, p.stallCap, p.beaconCap, p.failureCap, p.biasCap, p.outlierCap]

/- Names for continuous Gaussian drivers and regime-specific marks. The
finite coordinate order is shared with the native sampler for seeded
replays. A coordinate labels a physical quantity, never a network class. -/

abbrev HostGP.count : Nat := 4
abbrev HostGP := Fin HostGP.count
abbrev HostGP.pause : HostGP := 0
abbrev HostGP.storm : HostGP := 1
abbrev HostGP.txJitter : HostGP := 2
abbrev HostGP.rxJitter : HostGP := 3

abbrev LinkGP.count : Nat := 7
abbrev LinkGP := Fin LinkGP.count
abbrev LinkGP.pause : LinkGP := 0
abbrev LinkGP.outage : LinkGP := 1
abbrev LinkGP.loss : LinkGP := 2
abbrev LinkGP.direction : LinkGP := 3
abbrev LinkGP.jitter : LinkGP := 4
abbrev LinkGP.packet : LinkGP := 5
abbrev LinkGP.failureAndDrop : LinkGP := 6

abbrev DeviceGP.count : Nat := 3
abbrev DeviceGP := Fin DeviceGP.count
abbrev DeviceGP.callback : DeviceGP := 0
abbrev DeviceGP.report : DeviceGP := 1
abbrev DeviceGP.outlier : DeviceGP := 2

abbrev HostDraw.count : Nat := 18
abbrev HostDraw := Fin HostDraw.count
abbrev HostDraw.pauseLoad : HostDraw := 0
abbrev HostDraw.pauseModulation : HostDraw := 1
abbrev HostDraw.stormLoad : HostDraw := 2
abbrev HostDraw.stormModulation : HostDraw := 3
abbrev HostDraw.pauseFirst : HostDraw := 4
abbrev HostDraw.pauseSecond : HostDraw := 5
abbrev HostDraw.pauseMix : HostDraw := 6
abbrev HostDraw.stormFirst : HostDraw := 7
abbrev HostDraw.stormSecond : HostDraw := 8
abbrev HostDraw.stormMix : HostDraw := 9
abbrev HostDraw.txRate : HostDraw := 10
abbrev HostDraw.txScale : HostDraw := 11
abbrev HostDraw.txVolatility : HostDraw := 12
abbrev HostDraw.rxRate : HostDraw := 13
abbrev HostDraw.rxScale : HostDraw := 14
abbrev HostDraw.rxVolatility : HostDraw := 15
abbrev HostDraw.stormCoupling : HostDraw := 16
abbrev HostDraw.stormJitter : HostDraw := 17

abbrev LinkDraw.count : Nat := 30
abbrev LinkDraw := Fin LinkDraw.count
abbrev LinkDraw.pauseLoad : LinkDraw := 0
abbrev LinkDraw.pauseModulation : LinkDraw := 1
abbrev LinkDraw.outageLoad : LinkDraw := 2
abbrev LinkDraw.outageModulation : LinkDraw := 3
abbrev LinkDraw.pauseFirst : LinkDraw := 4
abbrev LinkDraw.pauseSecond : LinkDraw := 5
abbrev LinkDraw.pauseMix : LinkDraw := 6
abbrev LinkDraw.outageFirst : LinkDraw := 7
abbrev LinkDraw.outageSecond : LinkDraw := 8
abbrev LinkDraw.outageMix : LinkDraw := 9
abbrev LinkDraw.lossLoad : LinkDraw := 10
abbrev LinkDraw.lossModulation : LinkDraw := 11
abbrev LinkDraw.lossFirst : LinkDraw := 12
abbrev LinkDraw.lossSecond : LinkDraw := 13
abbrev LinkDraw.lossMix : LinkDraw := 14
abbrev LinkDraw.pairWander : LinkDraw := 15
abbrev LinkDraw.directionWander : LinkDraw := 16
abbrev LinkDraw.routeRate : LinkDraw := 17
abbrev LinkDraw.routeJump : LinkDraw := 18
abbrev LinkDraw.jitterRate : LinkDraw := 19
abbrev LinkDraw.jitterScale : LinkDraw := 20
abbrev LinkDraw.jitterVolatility : LinkDraw := 21
abbrev LinkDraw.packetScale : LinkDraw := 22
abbrev LinkDraw.packetVolatility : LinkDraw := 23
abbrev LinkDraw.channelCoupling : LinkDraw := 24
abbrev LinkDraw.channelJitter : LinkDraw := 25
abbrev LinkDraw.drop : LinkDraw := 26
abbrev LinkDraw.dropModulation : LinkDraw := 27
abbrev LinkDraw.failure : LinkDraw := 28
abbrev LinkDraw.retrySlot : LinkDraw := 29

abbrev ChannelDraw.count : Nat := 5
abbrev ChannelDraw := Fin ChannelDraw.count
abbrev ChannelDraw.load : ChannelDraw := 0
abbrev ChannelDraw.modulation : ChannelDraw := 1
abbrev ChannelDraw.firstDuration : ChannelDraw := 2
abbrev ChannelDraw.secondDuration : ChannelDraw := 3
abbrev ChannelDraw.mixture : ChannelDraw := 4

abbrev DeviceDraw.count : Nat := 8
abbrev DeviceDraw := Fin DeviceDraw.count
abbrev DeviceDraw.callbackScale : DeviceDraw := 0
abbrev DeviceDraw.callbackVolatility : DeviceDraw := 1
abbrev DeviceDraw.reportScale : DeviceDraw := 2
abbrev DeviceDraw.reportVolatility : DeviceDraw := 3
abbrev DeviceDraw.outlierProbability : DeviceDraw := 4
abbrev DeviceDraw.outlierSize : DeviceDraw := 5
abbrev DeviceDraw.pauseBiasScale : DeviceDraw := 6
abbrev DeviceDraw.pauseBiasSign : DeviceDraw := 7

abbrev BiasDraw.count : Nat := 4
abbrev BiasDraw := Fin BiasDraw.count
abbrev BiasDraw.load : BiasDraw := 0
abbrev BiasDraw.duration : BiasDraw := 1
abbrev BiasDraw.magnitude : BiasDraw := 2
abbrev BiasDraw.sign : BiasDraw := 3

abbrev StallDraw.count : Nat := 2
abbrev StallDraw := Fin StallDraw.count
abbrev StallDraw.load : StallDraw := 0
abbrev StallDraw.duration : StallDraw := 1

end Unisono.Spec
