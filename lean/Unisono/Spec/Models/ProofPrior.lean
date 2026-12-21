-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Spec.Models.WorldPrior

/-!
The numerical input to the original distribution-specific proofs and
replay tests at `8e3ed40`. This is an explicit instantiation of the common
law. Values here have no experimental provenance.
-/

@[expose] public section

namespace Unisono.Spec

abbrev proofPrior (K : Type) [∀ n : Nat, OfNat K n] [Div K] [Neg K] : WorldPrior K where
  -- Latent network scores and static path asymmetry
  sharedNetwork := 4 / 5
  privateNetwork := 3 / 5
  selfRtt := 1 / 10000
  rtt := ⟨1 / 1000, 7 / 5, 7 / 20⟩
  routeRtt := 7 / 20
  selfSpread := 1 / 10
  splitCap := 9 / 10
  split := ⟨-6 / 5, 7 / 5, 3 / 10⟩
  routeSplit := 2 / 5
  nic := ⟨1 / 20000, 1 / 2, 2 / 5⟩
  nicShare := 1 / 2
  nicSplitWidth := 1 / 2
  -- Host and device oscillators
  skew := ⟨3 / 200000, 2 / 5⟩
  wander := ⟨1 / 200000, 2 / 5⟩
  shortBand := ⟨300, 2 / 5⟩
  longBand := ⟨1200, 2 / 5⟩
  offset := ⟨1000, 1 / 2⟩
  deviceCouplingWidth := 1
  startupStd := 1 / 4
  -- Switch rates in inverse seconds and correlation times in seconds
  hostSwitchRate := ⟨1 / 300, 1⟩
  linkSwitchRate := ⟨1 / 300, 1⟩
  channelSwitchRate := ⟨1 / 300, 1⟩
  targetSwitchRate := ⟨1 / 600, 1⟩
  hostModulationTime := ⟨120, 3 / 5⟩
  linkModulationTime := ⟨120, 3 / 5⟩
  deviceModulationTime := ⟨120, 3 / 5⟩
  channelModulationTime := ⟨120, 3 / 5⟩
  pairTime := ⟨180, 3 / 5⟩
  target := ⟨1 / 20, 7 / 20⟩
  -- Mixtures of interruption durations and conditional load logits
  hostLoadCap := 1 / 4
  osLoad := ⟨-7, 3 / 2, 2 / 5⟩
  mediumLoad := ⟨-65 / 10, 2, 2 / 5⟩
  linkLoadCap := 1 / 4
  linkLoad := ⟨-6, 7 / 5, 2 / 5⟩
  outageLoad := ⟨-7, 2, 2 / 5⟩
  lossLoadCap := 1 / 2
  lossLoad := ⟨-11 / 2, 2, 2 / 5⟩
  channelLoadCap := 1 / 4
  channelLoad := ⟨-6, 9 / 5, 2 / 5⟩
  loadModulationWidth := 1 / 2
  osPause := ⟨2 / 1000, 12 / 1000, 3 / 5, 2 / 5⟩
  mediumStorm := ⟨20 / 1000, 180 / 1000, 2 / 5, 2 / 5⟩
  linkPause := ⟨10 / 1000, 50 / 1000, 2 / 5, 2 / 5⟩
  outage := ⟨30 / 1000, 220 / 1000, 2 / 5, 2 / 5⟩
  lossShort := ⟨25 / 1000, 2 / 5⟩
  lossLong := ⟨60 / 1000, 2 / 5⟩
  channelStorm := ⟨45 / 1000, 350 / 1000, 2 / 5, 2 / 5⟩
  mixtureCenter := 3 / 2
  mixtureWidth := 1 / 2
  stormMixSensitivity := 1 / 3
  -- MAC stalls and beacon buffering
  stallCap := 1 / 4
  stallLoad := ⟨-12, 3, 2 / 5⟩
  stallDuration := ⟨5 / 1000, 3 / 5⟩
  beaconPeriod := ⟨1 / 10, 1 / 5⟩
  beaconCap := 9 / 10
  beaconLoad := ⟨-12, 4, 2 / 5⟩
  -- Route changes and jitter
  routeRate := ⟨1 / 120, 4 / 5⟩
  pairWander := ⟨4 / 100000, 8 / 5, 7 / 20⟩
  directionWander := ⟨2 / 100000, 8 / 5, 7 / 20⟩
  routeDirection := 3 / 10
  routeJump := ⟨4 / 100000, 8 / 5, 7 / 20⟩
  hostRedraw := ⟨10, 1 / 2, 2 / 5⟩
  linkRedraw := ⟨15, 1 / 2, 2 / 5⟩
  hostJitter := ⟨8 / 100000, 8 / 5, 7 / 20⟩
  linkJitter := ⟨1 / 10000, 8 / 5, 7 / 20⟩
  packetJitter := ⟨8 / 100000, 8 / 5, 7 / 20⟩
  volatilityCenter := -1 / 2
  volatilityWidth := 1 / 2
  -- Packet loss, retransmission and shared contention
  failureCap := 3 / 5
  failure := ⟨-16 / 5, 2, 1 / 2⟩
  linkFailureMod := 1 / 2
  channelFailureMod := 1 / 3
  stormBoost := 1
  retryLimit := 4
  retrySlot := ⟨5 / 10000, 11 / 10, 7 / 20⟩
  coupling := ⟨-5 / 2, 5 / 2, 2 / 5⟩
  jitterBoost := ⟨-1, 6 / 5, 2 / 5⟩
  couplingMod := 1 / 5
  drop := ⟨-25 / 2, 3, 4 / 5⟩
  dropModWidth := 1 / 2
  -- Callback jitter and timestamp errors
  biasCap := 1 / 4
  biasLoad := ⟨-11, 3 / 2, 2 / 5⟩
  biasDuration := ⟨2, 1 / 2⟩
  biasSize := ⟨1 / 20, 1 / 2⟩
  callback := ⟨1 / 10000, 1 / 2, 2 / 5⟩
  report := ⟨1 / 10000, 2 / 5⟩
  reportTime := ⟨2, 3 / 5⟩
  quantization := ⟨1 / 2000, 1 / 2⟩
  outlierCap := 1 / 2
  outlier := ⟨-5, 2 / 5, 3 / 10⟩
  outlierMod := 1 / 2
  outlierSize := ⟨1, 3 / 5⟩
  pauseBias := ⟨1 / 200, 3 / 5, 2 / 5⟩

end Unisono.Spec
