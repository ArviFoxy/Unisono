/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Models.UnifiedProcesses
public import Unisono.Spec.AverageCost
public import Unisono.Spec.Models.StreamingCodedLower
public import Mathlib.Probability.Distributions.Exponential

/-!
# The unified hierarchical Bayesian world model (`UnifiedWorld`)

This module defines the **one and only** stochastic model of the world for multi-room audio
streaming over arbitrary finite deployments (`Deployment H R`). All previous spec models
(`Ideal`, `Bounded`, `Delays`, `SecondOrder`, standalone `GenerativeWorld`, `ProposedWorld`,
standalone multi-member `StreamingWorld`, standalone spliced `RegimeSwitch`, and the six scenario
deployments in `Regimes.lean`) are **DEPRECATED**.

## Architecture

For any known finite deployment topology and local audio hardware contract `dep : Deployment H R`
(zero environment, link, clock, or disturbance parameters), `UnifiedWorld` defines **one**
parameter-free probability space `(UnifiedSpace H R, unifiedMeasure)` factorized into two
independent standard product spaces:

* **`HyperSpace H R` (`hyperMeasure`):**
  - Hierarchical latent Gaussian network/OS/route/channel fields (`xiGlobalNet`, `xiHostNet`,
    `xiHostOs`, `xiPairRoute`, `xiChannel`) calibrated continuously across switched wired LAN,
    hybrid wired/Wi-Fi, typical Wi-Fi, and congested stormy Wi-Fi deployments.
  - Independent per-entity Poisson regime-switching processes (hosts, directed links, shared RF
    channel, and application target latency) whose switch rates themselves come from continuous
    Log-Normal hyperpriors. At each switch, the entity redraws its disturbance hyperparameters
    from the continuous conditional hyperprior while topology and continuous clock/audio timelines
    persist.
  - Continuous-time stationary Ornstein–Uhlenbeck Gaussian processes modulating dynamic link
    baseline RTT/asymmetry, jitter volatility, Cox episode intensities, MAC retry contention,
    packet loss, outlier rate, storm couplings, and target latency.
* **`DynSpace H R` (`dynMeasure`):**
  - Unimodal logit-Normal pair propagation splits `baseSplit i j ∈ (0, 1)` and per-host NIC
    TX/RX asymmetry splits `txNicBase h, rxNicBase h > 0` (preserving exact host-time gauge
    symmetry; never leaked to a solution).
  - Independent physical device startup staggers `devStartG` (decoupled from large host clock
    offsets `hostOffsetG`), continuous $C^1$-smooth multi-scale GP host and host-coupled/independent
    audio-device oscillators smoothly bounded inside the physical `±500 ppm` crystal/NTP tolerance
    (`maxClockLogRate`).
  - Correlated GP device timestamp noise, quantization, sparse Cox outliers (`< 1/2`), signed
    pause-coupled bias, and bounded-volatility FIFO callback jitter.
  - Inhomogeneous Poisson redraw clocks (via `cumIntensity`, free of wall-clock teleportation),
    IEEE 802.11-style binary-exponential MAC retry chains coupling retry delay and retry-exhaustion
    packet loss, independent drop triggers, and per-regime unit-rate `Exp(1)` compound-Poisson
    processes driving all six Cox episode families (`hostPaused`, `linkPaused`, `outage`,
    `mediumStorm`, `channelStorm`, `stormLoss`).

All volatility factors use bounded smooth `sigmoid` amplitudes so every delay, jitter, report error,
oscillator rate, and target latency has finite moments of all orders (no double-exponential blowup).
`PathSample.buildWorld` factors world construction through `(HyperPaths H R × DynPaths H R)`, giving
exact real-time shift stationarity and exact host-time gauge symmetry for arbitrary real shifts `Δ`.
-/

@[expose] public noncomputable section

namespace Unisono.Spec.UnifiedWorld

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport
open Unisono.Spec.GenerativeWorld (Cells cellsLaw pausedPath pausedPath_zero pausedPath_monotone
  pausedPath_rightContinuous Tame backlog isBacklog_backlog handledAt le_handledAt handledAt_mono
  Orientation refOrientation pairOf refOrientation_pairOf)
open Unisono.Spec.StreamingWorld (fifoMax le_fifoMax fifoMax_mono fifoMax_add_const
  backlog_nonneg clockAdvance_sub_bounds clockAdvance_tendsto_atTop_of_bdd
  clockAdvance_tendsto_atBot_of_bdd)

variable {H : Type} {R : ℕ}

/-! ## Elementary standard measures -/

/-- Standard uniform probability measure on `(0, 1)`. -/
def unitUniform : Measure ℝ := ProbabilityTheory.cond volume (Set.Ioo (0 : ℝ) 1)

instance isProbabilityMeasure_unitUniform : IsProbabilityMeasure unitUniform := by
  unfold unitUniform
  exact cond_isProbabilityMeasure_of_finite
    (by rw [Real.volume_Ioo]; norm_num)
    (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)

/-- Standard unit-rate exponential probability measure `Exp(1)`. -/
abbrev unitExp : Measure ℝ := expMeasure 1

instance isProbabilityMeasure_unitExp : IsProbabilityMeasure unitExp :=
  isProbabilityMeasure_expMeasure zero_lt_one

/-- Unordered pairs of distinct hosts. -/
abbrev HostPair (H : Type) := {z : Sym2 H // ¬ z.IsDiag}

/-! ## Factor 1: Hierarchical hyperprior, regime-switching skeleton, and modulating GPs -/

/-- Coordinates of the hierarchical hyperprior, per-entity regime-switching processes, and
continuous-time modulating Gaussian processes. -/
inductive HyperCoord (H : Type) (R : ℕ) where
  -- Macro latent environment fields (standard Normal)
  | xiGlobalNet
  | xiHostNet (h : H)
  | xiHostOs (h : H)
  | xiPairRoute (z : HostPair H)
  | xiChannel
  -- Static pair propagation floor, asymmetry spread, and per-host NIC asymmetry hyperpriors
  | pairBaseRttG (z : HostPair H)
  | pairSplitSpreadG (z : HostPair H)
  | hostNicScaleG (h : H)
  -- Clock & audio-device oscillator hyperpriors (persist continuously across switches)
  | hostSkewScaleG (h : H)
  | hostWanderAmpG (h : H) (k : Fin 2)
  | hostWanderTimeG (h : H) (k : Fin 2)
  | hostOffsetScaleG (h : H)
  | devHostCouplingG (x : Option (Fin R))
  | devSkewScaleG (x : Option (Fin R))
  | devWanderAmpG (x : Option (Fin R)) (k : Fin 2)
  | devWanderTimeG (x : Option (Fin R)) (k : Fin 2)
  | devQuantStepG (x : Option (Fin R))
  | devReportTimeG (x : Option (Fin R))
  -- Per-entity Poisson switch rates (log-normal hyperpriors) and unit-rate switch counts
  | swHostRateG (h : H)
  | swHostCells (h : H)
  | swLinkRateG (i j : H)
  | swLinkCells (i j : H)
  | swChannelRateG
  | swChannelCells
  | swTargetRateG
  | swTargetCells
  -- Per-host regime-indexed hyperparameter draws (`ℤ → ℝ`)
  | hostRegimeParam (h : H) (idx : Fin 18) (m : ℤ)
  -- Per-device regime-indexed hyperparameter draws (`ℤ → ℝ`, driven by host's switch process)
  | devRegimeParam (x : Option (Fin R)) (idx : Fin 8) (m : ℤ)
  -- Per-directed-link regime-indexed hyperparameter draws (`ℤ → ℝ`)
  | linkRegimeParam (i j : H) (idx : Fin 30) (m : ℤ)
  -- Shared RF channel regime-indexed hyperparameter draws (`ℤ → ℝ`)
  | chRegimeParam (idx : Fin 5) (m : ℤ)
  -- Application target-latency regime-indexed hyperparameter draws (`ℤ → ℝ`)
  | targetRegimeParam (idx : Fin 2) (m : ℤ)
  -- Persistent multi-second driver timestamp-bias episode parameters (`0`: load, `1`: mean,
  -- `2`: magnitude, `3`: sign)
  | devBiasParam (x : Option (Fin R)) (idx : Fin 4) (m : ℤ)
  -- Per-link FIFO MAC retry head-of-line stall parameters (`0`: load, `1`: mean duration)
  | linkMacHolParam (i j : H) (idx : Fin 2) (m : ℤ)
  -- Per-link periodic beacon power-save period (static) and duty amplitude (regime-indexed)
  | linkBeaconPerG (i j : H)
  | linkBeaconAmpParam (i j : H) (m : ℤ)
  -- Continuous-time unit OU modulating GPs (`stationaryLaw 1 1`) and their log-timescales
  | hostModGP (h : H) (idx : Fin 4)
  | hostModTimeG (h : H) (idx : Fin 4)
  | linkModGP (i j : H) (idx : Fin 7)
  | linkModTimeG (i j : H) (idx : Fin 7)
  | pairModGP (z : HostPair H)
  | pairModTimeG (z : HostPair H)
  | devModGP (x : Option (Fin R)) (idx : Fin 3)
  | devModTimeG (x : Option (Fin R)) (idx : Fin 3)
  | chModGP
  | chModTimeG
  | targetModGP
  | targetModTimeG

abbrev HyperCoord.Val : HyperCoord H R → Type
  | .swHostCells _ => Cells
  | .swLinkCells _ _ => Cells
  | .swChannelCells => Cells
  | .swTargetCells => Cells
  | .hostModGP _ _ => ℝ≥0 → ℝ
  | .linkModGP _ _ _ => ℝ≥0 → ℝ
  | .pairModGP _ => ℝ≥0 → ℝ
  | .devModGP _ _ => ℝ≥0 → ℝ
  | .chModGP => ℝ≥0 → ℝ
  | .targetModGP => ℝ≥0 → ℝ
  | _ => ℝ

abbrev HyperCoord.PathVal : HyperCoord H R → Type
  | .swHostCells _ => Time → ℝ
  | .swLinkCells _ _ => Time → ℝ
  | .swChannelCells => Time → ℝ
  | .swTargetCells => Time → ℝ
  | .hostModGP _ _ => Time → ℝ
  | .linkModGP _ _ _ => Time → ℝ
  | .pairModGP _ => Time → ℝ
  | .devModGP _ _ => Time → ℝ
  | .chModGP => Time → ℝ
  | .targetModGP => Time → ℝ
  | _ => ℝ

instance : (c : HyperCoord H R) → MeasurableSpace c.Val
  | .swHostCells _ | .swLinkCells _ _ | .swChannelCells | .swTargetCells =>
      inferInstanceAs (MeasurableSpace Cells)
  | .hostModGP _ _ | .linkModGP _ _ _ | .pairModGP _ | .devModGP _ _ | .chModGP | .targetModGP =>
      inferInstanceAs (MeasurableSpace (ℝ≥0 → ℝ))
  | .xiGlobalNet | .xiHostNet _ | .xiHostOs _ | .xiPairRoute _ | .xiChannel
  | .pairBaseRttG _ | .pairSplitSpreadG _ | .hostNicScaleG _
  | .hostSkewScaleG _ | .hostWanderAmpG _ _ | .hostWanderTimeG _ _ | .hostOffsetScaleG _
  | .devHostCouplingG _ | .devSkewScaleG _ | .devWanderAmpG _ _ | .devWanderTimeG _ _
  | .devQuantStepG _ | .devReportTimeG _
  | .swHostRateG _ | .swLinkRateG _ _ | .swChannelRateG | .swTargetRateG
  | .hostRegimeParam _ _ _ | .devRegimeParam _ _ _ | .linkRegimeParam _ _ _ _
  | .chRegimeParam _ _ | .targetRegimeParam _ _
  | .devBiasParam _ _ _ | .linkMacHolParam _ _ _ _ | .linkBeaconPerG _ _
  | .linkBeaconAmpParam _ _ _
  | .hostModTimeG _ _ | .linkModTimeG _ _ _ | .pairModTimeG _
  | .devModTimeG _ _ | .chModTimeG | .targetModTimeG => inferInstanceAs (MeasurableSpace ℝ)

instance : (c : HyperCoord H R) → MeasurableSpace c.PathVal
  | .swHostCells _ | .swLinkCells _ _ | .swChannelCells | .swTargetCells
  | .hostModGP _ _ | .linkModGP _ _ _ | .pairModGP _ | .devModGP _ _ | .chModGP | .targetModGP =>
      inferInstanceAs (MeasurableSpace (Time → ℝ))
  | .xiGlobalNet | .xiHostNet _ | .xiHostOs _ | .xiPairRoute _ | .xiChannel
  | .pairBaseRttG _ | .pairSplitSpreadG _ | .hostNicScaleG _
  | .hostSkewScaleG _ | .hostWanderAmpG _ _ | .hostWanderTimeG _ _ | .hostOffsetScaleG _
  | .devHostCouplingG _ | .devSkewScaleG _ | .devWanderAmpG _ _ | .devWanderTimeG _ _
  | .devQuantStepG _ | .devReportTimeG _
  | .swHostRateG _ | .swLinkRateG _ _ | .swChannelRateG | .swTargetRateG
  | .hostRegimeParam _ _ _ | .devRegimeParam _ _ _ | .linkRegimeParam _ _ _ _
  | .chRegimeParam _ _ | .targetRegimeParam _ _
  | .devBiasParam _ _ _ | .linkMacHolParam _ _ _ _ | .linkBeaconPerG _ _
  | .linkBeaconAmpParam _ _ _
  | .hostModTimeG _ _ | .linkModTimeG _ _ _ | .pairModTimeG _
  | .devModTimeG _ _ | .chModTimeG | .targetModTimeG => inferInstanceAs (MeasurableSpace ℝ)

/-- Standard probability law on each coordinate of `HyperCoord H R`. -/
def hyperCoordLaw : (c : HyperCoord H R) → Measure c.Val
  | .swHostCells _ | .swLinkCells _ _ | .swChannelCells | .swTargetCells =>
      cellsLaw 1 (Measure.dirac 1)
  | .hostModGP _ _ | .linkModGP _ _ _ | .pairModGP _ | .devModGP _ _ | .chModGP | .targetModGP =>
      stationaryLaw 1 1
  | .xiGlobalNet | .xiHostNet _ | .xiHostOs _ | .xiPairRoute _ | .xiChannel
  | .pairBaseRttG _ | .pairSplitSpreadG _ | .hostNicScaleG _
  | .hostSkewScaleG _ | .hostWanderAmpG _ _ | .hostWanderTimeG _ _ | .hostOffsetScaleG _
  | .devHostCouplingG _ | .devSkewScaleG _ | .devWanderAmpG _ _ | .devWanderTimeG _ _
  | .devQuantStepG _ | .devReportTimeG _
  | .swHostRateG _ | .swLinkRateG _ _ | .swChannelRateG | .swTargetRateG
  | .hostRegimeParam _ _ _ | .devRegimeParam _ _ _ | .linkRegimeParam _ _ _ _
  | .chRegimeParam _ _ | .targetRegimeParam _ _
  | .devBiasParam _ _ _ | .linkMacHolParam _ _ _ _ | .linkBeaconPerG _ _
  | .linkBeaconAmpParam _ _ _
  | .hostModTimeG _ _ | .linkModTimeG _ _ _ | .pairModTimeG _
  | .devModTimeG _ _ | .chModTimeG | .targetModTimeG => gaussianReal 0 1

instance : (c : HyperCoord H R) → IsProbabilityMeasure (hyperCoordLaw c)
  | .swHostCells _ | .swLinkCells _ _ | .swChannelCells | .swTargetCells =>
      inferInstanceAs (IsProbabilityMeasure (cellsLaw 1 (Measure.dirac (1 : ℝ))))
  | .hostModGP _ _ | .linkModGP _ _ _ | .pairModGP _ | .devModGP _ _ | .chModGP | .targetModGP =>
      inferInstanceAs (IsProbabilityMeasure (stationaryLaw 1 1))
  | .xiGlobalNet | .xiHostNet _ | .xiHostOs _ | .xiPairRoute _ | .xiChannel
  | .pairBaseRttG _ | .pairSplitSpreadG _ | .hostNicScaleG _
  | .hostSkewScaleG _ | .hostWanderAmpG _ _ | .hostWanderTimeG _ _ | .hostOffsetScaleG _
  | .devHostCouplingG _ | .devSkewScaleG _ | .devWanderAmpG _ _ | .devWanderTimeG _ _
  | .devQuantStepG _ | .devReportTimeG _
  | .swHostRateG _ | .swLinkRateG _ _ | .swChannelRateG | .swTargetRateG
  | .hostRegimeParam _ _ _ | .devRegimeParam _ _ _ | .linkRegimeParam _ _ _ _
  | .chRegimeParam _ _ | .targetRegimeParam _ _
  | .devBiasParam _ _ _ | .linkMacHolParam _ _ _ _ | .linkBeaconPerG _ _
  | .linkBeaconAmpParam _ _ _
  | .hostModTimeG _ _ | .linkModTimeG _ _ _ | .pairModTimeG _
  | .devModTimeG _ _ | .chModTimeG | .targetModTimeG =>
      inferInstanceAs (IsProbabilityMeasure (gaussianReal 0 1))

/-- Raw sample space of hierarchical hyperparameters, regime switches, and modulating GPs. -/
abbrev HyperSpace (H : Type) (R : ℕ) := (c : HyperCoord H R) → c.Val

/-- Path-valued space of hierarchical hyperparameters, switch paths, and modulating GP paths. -/
abbrev HyperPaths (H : Type) (R : ℕ) := (c : HyperCoord H R) → c.PathVal

/-- Extract continuous/right-continuous paths from a raw `HyperSpace H R` outcome. -/
def extractHyperCoord : (c : HyperCoord H R) → c.Val → c.PathVal
  | .swHostCells _ | .swLinkCells _ _ | .swChannelCells | .swTargetCells => pausedPath
  | .hostModGP _ _ | .linkModGP _ _ _ | .pairModGP _ | .devModGP _ _ | .chModGP | .targetModGP =>
      stationaryPath 1 1
  | .xiGlobalNet | .xiHostNet _ | .xiHostOs _ | .xiPairRoute _ | .xiChannel
  | .pairBaseRttG _ | .pairSplitSpreadG _ | .hostNicScaleG _
  | .hostSkewScaleG _ | .hostWanderAmpG _ _ | .hostWanderTimeG _ _ | .hostOffsetScaleG _
  | .devHostCouplingG _ | .devSkewScaleG _ | .devWanderAmpG _ _ | .devWanderTimeG _ _
  | .devQuantStepG _ | .devReportTimeG _
  | .swHostRateG _ | .swLinkRateG _ _ | .swChannelRateG | .swTargetRateG
  | .hostRegimeParam _ _ _ | .devRegimeParam _ _ _ | .linkRegimeParam _ _ _ _
  | .chRegimeParam _ _ | .targetRegimeParam _ _
  | .devBiasParam _ _ _ | .linkMacHolParam _ _ _ _ | .linkBeaconPerG _ _
  | .linkBeaconAmpParam _ _ _
  | .hostModTimeG _ _ | .linkModTimeG _ _ _ | .pairModTimeG _
  | .devModTimeG _ _ | .chModTimeG | .targetModTimeG => id

def extractHyper (θ : HyperSpace H R) : HyperPaths H R := fun c => extractHyperCoord c (θ c)

/-- Product probability measure on `HyperSpace H R`. -/
def hyperMeasure : Measure (HyperSpace H R) := Measure.infinitePi hyperCoordLaw

instance isProbabilityMeasure_hyperMeasure :
    IsProbabilityMeasure (hyperMeasure (H := H) (R := R)) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi hyperCoordLaw))

/-! ## Factor 2: Conditional dynamic physical stochastic processes -/

/-- Coordinates of the conditional dynamic physical processes given `HyperSpace H R`. -/
inductive DynCoord (H : Type) (R : ℕ) where
  -- Latent pair directional split & per-host NIC TX/RX asymmetry innovations (gauge-invariant!)
  | pairSplitG (z : HostPair H)
  | hostNicSplitG (h : H)
  -- Independent physical playback-device startup staggers (decoupled from hostOffsetG)
  | devStartG (d : Fin R)
  -- Host & audio-device oscillator draws
  | hostOffsetG (h : H)
  | hostLogRateG (h : H)
  | hostWanderGP (h : H) (k : Fin 2)
  | devLogRateG (x : Option (Fin R))
  | devWanderGP (x : Option (Fin R)) (k : Fin 2)
  -- Audio device timestamp noise, quantization, callback jitter, and outliers
  | devReportGP (x : Option (Fin R))
  | devQuantU (x : Option (Fin R)) (b : ℕ)
  | devCbExp (x : Option (Fin R)) (b : ℕ)
  | devOutU (x : Option (Fin R)) (b : ℕ)
  | devOutJumpG (x : Option (Fin R)) (b : ℕ)
  -- Jitter redraw clocks & unit-exponential levels + route-jump process
  | txJitCount (h : H)
  | txJitExp (h : H) (n : ℤ)
  | rxJitCount (h : H)
  | rxJitExp (h : H) (n : ℤ)
  | ownJitCount (i j : H)
  | ownJitExp (i j : H) (n : ℤ)
  | pktJitExp (i j : H) (q : ℕ)
  | routeJumpCount (i j : H)
  | routeJumpExp (i j : H) (n : ℤ)
  -- Per-packet MAC retry triggers/backoffs and independent drop triggers
  | pktMacU (i j : H) (q : ℕ)
  | pktMacExp (i j : H) (q : ℕ)
  | pktDropU (i j : H) (q : ℕ)
  -- Per-regime unit-rate Exp(1) compound-Poisson pairs for all Cox episode families
  | hostPauseCells (h : H) (phase : Fin 2) (m : ℤ)
  | hostStormCells (h : H) (phase : Fin 2) (m : ℤ)
  | linkPauseCells (i j : H) (phase : Fin 2) (m : ℤ)
  | outageCells (i j : H) (phase : Fin 2) (m : ℤ)
  | stormLossCells (i j : H) (phase : Fin 2) (m : ℤ)
  | chStormCells (phase : Fin 2) (m : ℤ)
  -- Persistent multi-second driver timestamp-bias episodes, FIFO MAC HOL stalls, and beacon phase
  | devBiasCells (x : Option (Fin R)) (phase : Fin 2) (m : ℤ)
  | macHolCells (i j : H) (phase : Fin 2) (m : ℤ)
  | linkBeaconPhaseU (i j : H)

abbrev DynCoord.Val : DynCoord H R → Type
  | .hostWanderGP _ _ => ℝ≥0 → ℝ
  | .devWanderGP _ _ => ℝ≥0 → ℝ
  | .devReportGP _ => ℝ≥0 → ℝ
  | .txJitCount _ => Cells
  | .rxJitCount _ => Cells
  | .ownJitCount _ _ => Cells
  | .routeJumpCount _ _ => Cells
  | .hostPauseCells _ _ _ => Cells
  | .hostStormCells _ _ _ => Cells
  | .linkPauseCells _ _ _ _ => Cells
  | .outageCells _ _ _ _ => Cells
  | .stormLossCells _ _ _ _ => Cells
  | .chStormCells _ _ => Cells
  | .devBiasCells _ _ _ => Cells
  | .macHolCells _ _ _ _ => Cells
  | _ => ℝ

abbrev DynCoord.PathVal : DynCoord H R → Type
  | .hostWanderGP _ _ => Time → ℝ
  | .devWanderGP _ _ => Time → ℝ
  | .devReportGP _ => Time → ℝ
  | .txJitCount _ => Time → ℝ
  | .rxJitCount _ => Time → ℝ
  | .ownJitCount _ _ => Time → ℝ
  | .routeJumpCount _ _ => Time → ℝ
  | .hostPauseCells _ _ _ => Time → ℝ
  | .hostStormCells _ _ _ => Time → ℝ
  | .linkPauseCells _ _ _ _ => Time → ℝ
  | .outageCells _ _ _ _ => Time → ℝ
  | .stormLossCells _ _ _ _ => Time → ℝ
  | .chStormCells _ _ => Time → ℝ
  | .devBiasCells _ _ _ => Time → ℝ
  | .macHolCells _ _ _ _ => Time → ℝ
  | _ => ℝ

instance : (c : DynCoord H R) → MeasurableSpace c.Val
  | .hostWanderGP _ _ | .devWanderGP _ _ | .devReportGP _ =>
      inferInstanceAs (MeasurableSpace (ℝ≥0 → ℝ))
  | .txJitCount _ | .rxJitCount _ | .ownJitCount _ _ | .routeJumpCount _ _
  | .hostPauseCells _ _ _ | .hostStormCells _ _ _ | .linkPauseCells _ _ _ _
  | .outageCells _ _ _ _ | .stormLossCells _ _ _ _ | .chStormCells _ _
  | .devBiasCells _ _ _ | .macHolCells _ _ _ _ =>
      inferInstanceAs (MeasurableSpace Cells)
  | .pairSplitG _ | .hostNicSplitG _ | .devStartG _ | .hostOffsetG _ | .hostLogRateG _
  | .devLogRateG _ | .devQuantU _ _ | .devCbExp _ _ | .devOutU _ _ | .devOutJumpG _ _
  | .txJitExp _ _ | .rxJitExp _ _ | .ownJitExp _ _ _ | .pktJitExp _ _ _
  | .routeJumpExp _ _ _ | .pktMacU _ _ _ | .pktMacExp _ _ _ | .pktDropU _ _ _
  | .linkBeaconPhaseU _ _ =>
      inferInstanceAs (MeasurableSpace ℝ)

instance : (c : DynCoord H R) → MeasurableSpace c.PathVal
  | .hostWanderGP _ _ | .devWanderGP _ _ | .devReportGP _
  | .txJitCount _ | .rxJitCount _ | .ownJitCount _ _ | .routeJumpCount _ _
  | .hostPauseCells _ _ _ | .hostStormCells _ _ _ | .linkPauseCells _ _ _ _
  | .outageCells _ _ _ _ | .stormLossCells _ _ _ _ | .chStormCells _ _
  | .devBiasCells _ _ _ | .macHolCells _ _ _ _ =>
      inferInstanceAs (MeasurableSpace (Time → ℝ))
  | .pairSplitG _ | .hostNicSplitG _ | .devStartG _ | .hostOffsetG _ | .hostLogRateG _
  | .devLogRateG _ | .devQuantU _ _ | .devCbExp _ _ | .devOutU _ _ | .devOutJumpG _ _
  | .txJitExp _ _ | .rxJitExp _ _ | .ownJitExp _ _ _ | .pktJitExp _ _ _
  | .routeJumpExp _ _ _ | .pktMacU _ _ _ | .pktMacExp _ _ _ | .pktDropU _ _ _
  | .linkBeaconPhaseU _ _ =>
      inferInstanceAs (MeasurableSpace ℝ)

/-- Standard probability law on each coordinate of `DynCoord H R`. -/
def dynCoordLaw : (c : DynCoord H R) → Measure c.Val
  | .hostWanderGP _ _ | .devWanderGP _ _ | .devReportGP _ => stationaryLaw 1 1
  | .devQuantU _ _ | .devOutU _ _ | .pktMacU _ _ _ | .pktDropU _ _ _
  | .linkBeaconPhaseU _ _ => unitUniform
  | .devCbExp _ _ | .txJitExp _ _ | .rxJitExp _ _ | .ownJitExp _ _ _
  | .pktJitExp _ _ _ | .routeJumpExp _ _ _ | .pktMacExp _ _ _ => unitExp
  | .txJitCount _ | .rxJitCount _ | .ownJitCount _ _ | .routeJumpCount _ _ =>
      cellsLaw 1 (Measure.dirac 1)
  | .hostPauseCells _ _ _ | .hostStormCells _ _ _ | .linkPauseCells _ _ _ _
  | .outageCells _ _ _ _ | .stormLossCells _ _ _ _ | .chStormCells _ _
  | .devBiasCells _ _ _ | .macHolCells _ _ _ _ =>
      cellsLaw 1 unitExp
  | .pairSplitG _ | .hostNicSplitG _ | .devStartG _ | .hostOffsetG _ | .hostLogRateG _
  | .devLogRateG _ | .devOutJumpG _ _ => gaussianReal 0 1

instance : (c : DynCoord H R) → IsProbabilityMeasure (dynCoordLaw c)
  | .hostWanderGP _ _ | .devWanderGP _ _ | .devReportGP _ =>
      inferInstanceAs (IsProbabilityMeasure (stationaryLaw 1 1))
  | .devQuantU _ _ | .devOutU _ _ | .pktMacU _ _ _ | .pktDropU _ _ _
  | .linkBeaconPhaseU _ _ =>
      inferInstanceAs (IsProbabilityMeasure unitUniform)
  | .devCbExp _ _ | .txJitExp _ _ | .rxJitExp _ _ | .ownJitExp _ _ _
  | .pktJitExp _ _ _ | .routeJumpExp _ _ _ | .pktMacExp _ _ _ =>
      inferInstanceAs (IsProbabilityMeasure unitExp)
  | .txJitCount _ | .rxJitCount _ | .ownJitCount _ _ | .routeJumpCount _ _ =>
      inferInstanceAs (IsProbabilityMeasure (cellsLaw 1 (Measure.dirac (1 : ℝ))))
  | .hostPauseCells _ _ _ | .hostStormCells _ _ _ | .linkPauseCells _ _ _ _
  | .outageCells _ _ _ _ | .stormLossCells _ _ _ _ | .chStormCells _ _
  | .devBiasCells _ _ _ | .macHolCells _ _ _ _ =>
      inferInstanceAs (IsProbabilityMeasure (cellsLaw 1 unitExp))
  | .pairSplitG _ | .hostNicSplitG _ | .devStartG _ | .hostOffsetG _ | .hostLogRateG _
  | .devLogRateG _ | .devOutJumpG _ _ =>
      inferInstanceAs (IsProbabilityMeasure (gaussianReal 0 1))

/-- Raw sample space of conditional dynamic physical processes. -/
abbrev DynSpace (H : Type) (R : ℕ) := (c : DynCoord H R) → c.Val

/-- Path-valued space of conditional dynamic physical processes. -/
abbrev DynPaths (H : Type) (R : ℕ) := (c : DynCoord H R) → c.PathVal

/-- Extract continuous/right-continuous paths from a raw `DynSpace H R` outcome. -/
def extractDynCoord : (c : DynCoord H R) → c.Val → c.PathVal
  | .hostWanderGP _ _ | .devWanderGP _ _ | .devReportGP _ => stationaryPath 1 1
  | .txJitCount _ | .rxJitCount _ | .ownJitCount _ _ | .routeJumpCount _ _
  | .hostPauseCells _ _ _ | .hostStormCells _ _ _ | .linkPauseCells _ _ _ _
  | .outageCells _ _ _ _ | .stormLossCells _ _ _ _ | .chStormCells _ _
  | .devBiasCells _ _ _ | .macHolCells _ _ _ _ => pausedPath
  | .pairSplitG _ | .hostNicSplitG _ | .devStartG _ | .hostOffsetG _ | .hostLogRateG _
  | .devLogRateG _ | .devQuantU _ _ | .devCbExp _ _ | .devOutU _ _ | .devOutJumpG _ _
  | .txJitExp _ _ | .rxJitExp _ _ | .ownJitExp _ _ _ | .pktJitExp _ _ _
  | .routeJumpExp _ _ _ | .pktMacU _ _ _ | .pktMacExp _ _ _ | .pktDropU _ _ _
  | .linkBeaconPhaseU _ _ => id

def extractDyn (ω : DynSpace H R) : DynPaths H R := fun c => extractDynCoord c (ω c)

/-- Product probability measure on `DynSpace H R`. -/
def dynMeasure : Measure (DynSpace H R) := Measure.infinitePi dynCoordLaw

instance isProbabilityMeasure_dynMeasure : IsProbabilityMeasure (dynMeasure (H := H) (R := R)) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi dynCoordLaw))

/-- **The single canonical probability space of `UnifiedWorld`:** product of the hierarchical
hyperprior/switching/modulating-GP space and the conditional dynamic process space. -/
abbrev UnifiedSpace (H : Type) (R : ℕ) := HyperSpace H R × DynSpace H R

/-- **The single parameter-free probability measure of `UnifiedWorld`.** -/
def unifiedMeasure : Measure (UnifiedSpace H R) := hyperMeasure.prod dynMeasure

instance isProbabilityMeasure_unifiedMeasure :
    IsProbabilityMeasure (unifiedMeasure (H := H) (R := R)) :=
  inferInstanceAs (IsProbabilityMeasure (hyperMeasure.prod dynMeasure))

/-- Path-regularity predicate satisfied deterministically by `(extractHyper θ, extractDyn ω)` for
every outcome `(θ, ω) : UnifiedSpace H R`, and preserved under arbitrary real time/gauge shifts. -/
structure PathsRegular (θ : HyperPaths H R) (ω : DynPaths H R) : Prop where
  hostMod_cont : ∀ h idx, Continuous (θ (.hostModGP h idx))
  linkMod_cont : ∀ i j idx, Continuous (θ (.linkModGP i j idx))
  pairMod_cont : ∀ z, Continuous (θ (.pairModGP z))
  devMod_cont : ∀ x idx, Continuous (θ (.devModGP x idx))
  chMod_cont : Continuous (θ .chModGP)
  targetMod_cont : Continuous (θ .targetModGP)
  hostWander_cont : ∀ h k, Continuous (ω (.hostWanderGP h k))
  devWander_cont : ∀ x k, Continuous (ω (.devWanderGP x k))
  devReport_cont : ∀ x, Continuous (ω (.devReportGP x))
  swHost_zero : ∀ h, θ (.swHostCells h) 0 = 0
  swHost_mono : ∀ h, Monotone (θ (.swHostCells h))
  swLink_zero : ∀ i j, θ (.swLinkCells i j) 0 = 0
  swLink_mono : ∀ i j, Monotone (θ (.swLinkCells i j))
  swCh_zero : θ .swChannelCells 0 = 0
  swCh_mono : Monotone (θ .swChannelCells)
  swTarget_zero : θ .swTargetCells 0 = 0
  swTarget_mono : Monotone (θ .swTargetCells)
  txJit_zero : ∀ h, ω (.txJitCount h) 0 = 0
  txJit_mono : ∀ h, Monotone (ω (.txJitCount h))
  rxJit_zero : ∀ h, ω (.rxJitCount h) 0 = 0
  rxJit_mono : ∀ h, Monotone (ω (.rxJitCount h))
  ownJit_zero : ∀ i j, ω (.ownJitCount i j) 0 = 0
  ownJit_mono : ∀ i j, Monotone (ω (.ownJitCount i j))
  routeJmp_zero : ∀ i j, ω (.routeJumpCount i j) 0 = 0
  routeJmp_mono : ∀ i j, Monotone (ω (.routeJumpCount i j))
  hostPause_zero : ∀ h ph m, ω (.hostPauseCells h ph m) 0 = 0
  hostPause_mono : ∀ h ph m, Monotone (ω (.hostPauseCells h ph m))
  hostStorm_zero : ∀ h ph m, ω (.hostStormCells h ph m) 0 = 0
  hostStorm_mono : ∀ h ph m, Monotone (ω (.hostStormCells h ph m))
  linkPause_zero : ∀ i j ph m, ω (.linkPauseCells i j ph m) 0 = 0
  linkPause_mono : ∀ i j ph m, Monotone (ω (.linkPauseCells i j ph m))
  outage_zero : ∀ i j ph m, ω (.outageCells i j ph m) 0 = 0
  outage_mono : ∀ i j ph m, Monotone (ω (.outageCells i j ph m))
  stormLoss_zero : ∀ i j ph m, ω (.stormLossCells i j ph m) 0 = 0
  stormLoss_mono : ∀ i j ph m, Monotone (ω (.stormLossCells i j ph m))
  chStorm_zero : ∀ ph m, ω (.chStormCells ph m) 0 = 0
  chStorm_mono : ∀ ph m, Monotone (ω (.chStormCells ph m))
  devBias_zero : ∀ x ph m, ω (.devBiasCells x ph m) 0 = 0
  devBias_mono : ∀ x ph m, Monotone (ω (.devBiasCells x ph m))
  macHol_zero : ∀ i j ph m, ω (.macHolCells i j ph m) 0 = 0
  macHol_mono : ∀ i j ph m, Monotone (ω (.macHolCells i j ph m))

/-- Every raw outcome `(θ, ω) : UnifiedSpace H R` deterministically extracts a regular path
tuple. -/
theorem extractRegular (θ : HyperSpace H R) (ω : DynSpace H R) :
    PathsRegular (extractHyper θ) (extractDyn ω) where
  hostMod_cont _ _ := continuous_stationaryPath 1 1 _
  linkMod_cont _ _ _ := continuous_stationaryPath 1 1 _
  pairMod_cont _ := continuous_stationaryPath 1 1 _
  devMod_cont _ _ := continuous_stationaryPath 1 1 _
  chMod_cont := continuous_stationaryPath 1 1 _
  targetMod_cont := continuous_stationaryPath 1 1 _
  hostWander_cont _ _ := continuous_stationaryPath 1 1 _
  devWander_cont _ _ := continuous_stationaryPath 1 1 _
  devReport_cont _ := continuous_stationaryPath 1 1 _
  swHost_zero _ := pausedPath_zero _
  swHost_mono _ := pausedPath_monotone _
  swLink_zero _ _ := pausedPath_zero _
  swLink_mono _ _ := pausedPath_monotone _
  swCh_zero := pausedPath_zero _
  swCh_mono := pausedPath_monotone _
  swTarget_zero := pausedPath_zero _
  swTarget_mono := pausedPath_monotone _
  txJit_zero _ := pausedPath_zero _
  txJit_mono _ := pausedPath_monotone _
  rxJit_zero _ := pausedPath_zero _
  rxJit_mono _ := pausedPath_monotone _
  ownJit_zero _ _ := pausedPath_zero _
  ownJit_mono _ _ := pausedPath_monotone _
  routeJmp_zero _ _ := pausedPath_zero _
  routeJmp_mono _ _ := pausedPath_monotone _
  hostPause_zero _ _ _ := pausedPath_zero _
  hostPause_mono _ _ _ := pausedPath_monotone _
  hostStorm_zero _ _ _ := pausedPath_zero _
  hostStorm_mono _ _ _ := pausedPath_monotone _
  linkPause_zero _ _ _ _ := pausedPath_zero _
  linkPause_mono _ _ _ _ := pausedPath_monotone _
  outage_zero _ _ _ _ := pausedPath_zero _
  outage_mono _ _ _ _ := pausedPath_monotone _
  stormLoss_zero _ _ _ _ := pausedPath_zero _
  stormLoss_mono _ _ _ _ := pausedPath_monotone _
  chStorm_zero _ _ := pausedPath_zero _
  chStorm_mono _ _ := pausedPath_monotone _
  devBias_zero _ _ _ := pausedPath_zero _
  devBias_mono _ _ _ := pausedPath_monotone _
  macHol_zero _ _ _ _ := pausedPath_zero _
  macHol_mono _ _ _ _ := pausedPath_monotone _

/-! ## Extracting hierarchical hyperparameters and continuous-time stochastic processes -/

namespace PathSample

variable (θ : HyperPaths H R) (ω : DynPaths H R)

/-- Unconstrained Log-Normal transform `exp (μ + σ * g) > 0`. -/
def logNorm (μ σ g : ℝ) : ℝ := Real.exp (μ + σ * g)

theorem logNorm_pos (μ σ g : ℝ) : 0 < logNorm μ σ g := Real.exp_pos _

/-- Host driving physical audio device `x`. -/
def devHost (dep : Deployment H R) : Option (Fin R) → H
  | none => dep.sender
  | some r => dep.host r

/-- Macro latent wireless/medium impairment of host `h`, combining the shared deployment macro
field (`4/5`) and host-specific field (`3/5`) so marginal is `N(0, 1)` while all-wired, hybrid,
and all-Wi-Fi multi-host deployments each carry ~19–25% joint mass. -/
def xiNet (h : H) : ℝ := (4 / 5) * θ .xiGlobalNet + (3 / 5) * θ (.xiHostNet h)

/-- Macro latent OS preemption impairment of host `h`. -/
def xiOs (h : H) : ℝ := θ (.xiHostOs h)

/-- Macro latent shared-RF-channel contention. -/
def xiCh : ℝ := θ .xiChannel

/-- Pair wireless exposure `max (xiNet i) (xiNet j)`. -/
def xiPairNet (i j : H) : ℝ := max (xiNet θ i) (xiNet θ j)

/-- Macro latent routing/asymmetry factor of unordered pair `{i, j}`. -/
def xiPair [DecidableEq H] (i j : H) : ℝ :=
  if h : i = j then 0 else θ (.xiPairRoute (pairOf i j h))

/-- Symmetric minimum propagation round-trip floor `D_{0,ij} > 0` of pair `{i, j}` (calibrated so
wired LAN pairs have median ~0.33 ms, typical Wi-Fi ~3.7 ms, congested Wi-Fi ~15 ms). -/
def baseRtt [DecidableEq H] (i j : H) : ℝ :=
  if h : i = j then 1 / 10000
  else
    let z := pairOf i j h
    let drv := xiPairNet θ i j + (7 / 20) * θ (.xiPairRoute z)
    logNorm (Real.log (1 / 1000) + (7 / 5) * drv) (7 / 20) (θ (.pairBaseRttG z))

theorem baseRtt_pos [DecidableEq H] (i j : H) : 0 < baseRtt θ i j := by
  unfold baseRtt
  split_ifs
  · norm_num
  · exact logNorm_pos _ _ _

/-- Latent unimodal logit-Normal asymmetry spread `ν_{ij} ∈ (0, 9/10)` of unordered pair `{i, j}`
(never told to any solution; keeps `baseSplit` unimodal around `1/2`, giving wired LAN asymmetry
median ~4 μs and Wi-Fi ~0.25–1.6 ms). -/
def splitSpread [DecidableEq H] (i j : H) : ℝ :=
  if h : i = j then 1 / 10
  else
    let z := pairOf i j h
    let drv := xiPairNet θ i j + (2 / 5) * θ (.xiPairRoute z)
    (9 / 10) * sigmoid (-6 / 5 + (7 / 5) * drv + (3 / 10) * θ (.pairSplitSpreadG z))

theorem splitSpread_pos [DecidableEq H] (i j : H) : 0 < splitSpread θ i j := by
  unfold splitSpread
  split_ifs
  · norm_num
  · exact mul_pos (by norm_num) (sigmoid_pos _)

theorem splitSpread_lt_one [DecidableEq H] (i j : H) : splitSpread θ i j < 1 := by
  unfold splitSpread
  split_ifs with h
  · norm_num
  · have h1 := sigmoid_lt_one (-6 / 5 + 7 / 5 * (xiPairNet θ i j
      + 2 / 5 * θ (.xiPairRoute (pairOf i j h))) + 3 / 10 * θ (.pairSplitSpreadG (pairOf i j h)))
    linarith

/-- Latent directional split `s_{0,ij} ∈ (0, 1)` of pair `{i, j}`, satisfying
`baseSplit i j + baseSplit j i = 1` identically. -/
def baseSplit [DecidableEq H] (i j : H) : ℝ :=
  if h : i = j then 1 / 2
  else
    let z := pairOf i j h
    let eta := splitSpread θ i j * ω (.pairSplitG z)
    if (refOrientation H z).1 = (i, j) then sigmoid eta else sigmoid (-eta)

theorem baseSplit_pos [DecidableEq H] (i j : H) : 0 < baseSplit θ ω i j := by
  unfold baseSplit
  by_cases h : i = j
  · simp [h]
  · rw [dite_eq_right h]; dsimp only
    split_ifs <;> exact sigmoid_pos _

theorem baseSplit_lt_one [DecidableEq H] (i j : H) : baseSplit θ ω i j < 1 := by
  unfold baseSplit
  by_cases h : i = j
  · simp [h]; norm_num
  · rw [dite_eq_right h]; dsimp only
    split_ifs <;> exact sigmoid_lt_one _

theorem baseSplit_symm_add [DecidableEq H] (i j : H) :
    baseSplit θ ω i j + baseSplit θ ω j i = 1 := by
  by_cases h : i = j
  · subst h; simp [baseSplit]; norm_num
  · have hji : j ≠ i := Ne.symm h
    have hz : pairOf i j h = pairOf j i hji := Subtype.ext Sym2.eq_swap
    have hsp : splitSpread θ i j = splitSpread θ j i := by
      unfold splitSpread
      rw [dite_eq_right h, dite_eq_right hji]; dsimp only
      rw [hz]; simp only [xiPairNet, max_comm]
    unfold baseSplit
    rw [dite_eq_right h, dite_eq_right hji]; dsimp only
    rw [hz, hsp]
    rcases refOrientation_pairOf j i hji with hor | hor
    · have hne : (refOrientation H (pairOf j i hji)).1 ≠ (i, j) := by
        rw [hor]; intro he; exact h (Prod.ext_iff.mp he).2
      rw [ite_eq_right hne, ite_eq_left hor, add_comm]
      exact sigmoid_add_neg _
    · have hne : (refOrientation H (pairOf j i hji)).1 ≠ (j, i) := by
        rw [hor]; intro he; exact h (Prod.ext_iff.mp he).1
      rw [ite_eq_left hor, ite_eq_right hne]
      exact sigmoid_add_neg _

/-- Per-host NIC/driver TX/RX base floor scale `> 0` and TX/RX split capturing shared per-host
TX-vs-RX asymmetry across all links incident to host `h`. -/
def hostNicScale (h : H) : ℝ :=
  logNorm (Real.log (1 / 20000) + (1 / 2) * xiNet θ h) (2 / 5) (θ (.hostNicScaleG h))

def txNicBase (h : H) : ℝ := (1 / 2) * hostNicScale θ h * sigmoid ((1 / 2) * ω (.hostNicSplitG h))

def rxNicBase (h : H) : ℝ :=
  (1 / 2) * hostNicScale θ h * sigmoid (-(1 / 2) * ω (.hostNicSplitG h))

theorem txNicBase_pos (h : H) : 0 < txNicBase θ ω h :=
  mul_pos (mul_pos (by norm_num) (logNorm_pos _ _ _)) (sigmoid_pos _)

theorem rxNicBase_pos (h : H) : 0 < rxNicBase θ ω h :=
  mul_pos (mul_pos (by norm_num) (logNorm_pos _ _ _)) (sigmoid_pos _)

/-! ### Continuous $C^1$-smooth multi-scale Gaussian clocks (bounded in `±500 ppm`) -/

def hostSkewScale (h : H) : ℝ := logNorm (Real.log (3 / 200000)) (2 / 5) (θ (.hostSkewScaleG h))
def hostWanderAmp (h : H) (k : Fin 2) : ℝ :=
  logNorm (Real.log (1 / 200000)) (2 / 5) (θ (.hostWanderAmpG h k))
def hostWanderTime (h : H) (k : Fin 2) : ℝ :=
  logNorm (if k = 0 then Real.log 300 else Real.log 1200) (2 / 5) (θ (.hostWanderTimeG h k))
def hostOffsetScale (h : H) : ℝ := logNorm (Real.log 1000) (1 / 2) (θ (.hostOffsetScaleG h))

def devSkewScale (x : Option (Fin R)) : ℝ :=
  logNorm (Real.log (3 / 200000)) (2 / 5) (θ (.devSkewScaleG x))
def devWanderAmp (x : Option (Fin R)) (k : Fin 2) : ℝ :=
  logNorm (Real.log (1 / 200000)) (2 / 5) (θ (.devWanderAmpG x k))
def devWanderTime (x : Option (Fin R)) (k : Fin 2) : ℝ :=
  logNorm (if k = 0 then Real.log 300 else Real.log 1200) (2 / 5) (θ (.devWanderTimeG x k))

/-- Latent unconstrained log-rate of host `h`'s clock at true time `t`. -/
def rawHostLogRateAt (h : H) (t : Time) : ℝ :=
  hostSkewScale θ h * ω (.hostLogRateG h)
    + ∑ k : Fin 2, scaledBand (hostWanderAmp θ h k) (hostWanderTime θ h k) (ω (.hostWanderGP h k)) t

/-- Latent unconstrained own-oscillator log-rate of audio device `x` at true time `t`. -/
def ownDevLogRateAt (x : Option (Fin R)) (t : Time) : ℝ :=
  devSkewScale θ x * ω (.devLogRateG x)
    + ∑ k : Fin 2, scaledBand (devWanderAmp θ x k) (devWanderTime θ x k) (ω (.devWanderGP x k)) t

/-- Instantaneous log-rate of host `h`'s clock at true time `t`, smoothly saturated inside the
physical `±500 ppm` crystal/NTP tolerance (`(-maxClockLogRate, maxClockLogRate)`). -/
def hostLogRateAt (h : H) (t : Time) : ℝ :=
  clampLogRate (rawHostLogRateAt θ ω h t)

/-- Instantaneous log-rate of audio device `x`'s oscillator at true time `t`, smoothly blending
host-clock coupling `α ∈ (0, 1)` (`devHostCouplingG`) and independent oscillator wander, saturated
inside `(-maxClockLogRate, maxClockLogRate)`. -/
def devLogRateAt (dep : Deployment H R) (x : Option (Fin R)) (t : Time) : ℝ :=
  let α := sigmoid (θ (.devHostCouplingG x))
  clampLogRate (α * rawHostLogRateAt θ ω (devHost dep x) t + (1 - α) * ownDevLogRateAt θ ω x t)

theorem abs_hostLogRateAt_le (h : H) (t : Time) :
    |hostLogRateAt θ ω h t| ≤ maxClockLogRate :=
  abs_clampLogRate_le _

theorem abs_devLogRateAt_le (dep : Deployment H R) (x : Option (Fin R)) (t : Time) :
    |devLogRateAt θ ω dep x t| ≤ maxClockLogRate :=
  abs_clampLogRate_le _

theorem continuous_rawHostLogRateAt (hreg : PathsRegular θ ω) (h : H) :
    Continuous (rawHostLogRateAt θ ω h) := by
  unfold rawHostLogRateAt
  have hsum : Continuous fun t => ∑ k : Fin 2, scaledBand (hostWanderAmp θ h k)
      (hostWanderTime θ h k) (ω (.hostWanderGP h k)) t := by
    simp_rw [Fin.sum_univ_two]
    exact (continuous_scaledBand (logNorm_pos _ _ _).le (logNorm_pos _ _ _)
        (hreg.hostWander_cont h 0)).add
      (continuous_scaledBand (logNorm_pos _ _ _).le (logNorm_pos _ _ _)
        (hreg.hostWander_cont h 1))
  exact continuous_const.add hsum

theorem continuous_ownDevLogRateAt (hreg : PathsRegular θ ω) (x : Option (Fin R)) :
    Continuous (ownDevLogRateAt θ ω x) := by
  unfold ownDevLogRateAt
  have hsum : Continuous fun t => ∑ k : Fin 2, scaledBand (devWanderAmp θ x k)
      (devWanderTime θ x k) (ω (.devWanderGP x k)) t := by
    simp_rw [Fin.sum_univ_two]
    exact (continuous_scaledBand (logNorm_pos _ _ _).le (logNorm_pos _ _ _)
        (hreg.devWander_cont x 0)).add
      (continuous_scaledBand (logNorm_pos _ _ _).le (logNorm_pos _ _ _)
        (hreg.devWander_cont x 1))
  exact continuous_const.add hsum

theorem continuous_hostLogRateAt (hreg : PathsRegular θ ω) (h : H) :
    Continuous (hostLogRateAt θ ω h) :=
  continuous_clampLogRate.comp (continuous_rawHostLogRateAt θ ω hreg h)

theorem continuous_devLogRateAt (hreg : PathsRegular θ ω) (dep : Deployment H R)
    (x : Option (Fin R)) : Continuous (devLogRateAt θ ω dep x) := by
  unfold devLogRateAt
  exact continuous_clampLogRate.comp
    ((continuous_const.mul (continuous_rawHostLogRateAt θ ω hreg (devHost dep x))).add
      (continuous_const.mul (continuous_ownDevLogRateAt θ ω hreg x)))

/-- Reading of host `h`'s clock at true time `t`. -/
def hostReading (h : H) (t : Time) : ℝ :=
  hostOffsetScale θ h * ω (.hostOffsetG h) + clockAdvance (hostLogRateAt θ ω h) t

/-- Advance of audio device `x`'s oscillator from true time `0` to `t`. -/
def devReading (dep : Deployment H R) (x : Option (Fin R)) (t : Time) : ℝ :=
  clockAdvance (devLogRateAt θ ω dep x) t

theorem hostReading_strictMono (hreg : PathsRegular θ ω) (h : H) :
    StrictMono (hostReading θ ω h) := fun a b hab => by
  unfold hostReading
  have h1 := (clockAdvance_sub_bounds (continuous_hostLogRateAt θ ω hreg h)
    (abs_hostLogRateAt_le θ ω h) hab.le).1
  have hpos : 0 < Real.exp (-maxClockLogRate) * (b - a) :=
    mul_pos (Real.exp_pos _) (sub_pos.mpr hab)
  linarith

theorem hostReading_continuous (hreg : PathsRegular θ ω) (h : H) :
    Continuous (hostReading θ ω h) :=
  continuous_const.add (continuous_clockAdvance (continuous_hostLogRateAt θ ω hreg h))

/-- True time at which audio device `x`'s oscillator has advanced by `a` from `t₀`. -/
def devTimeOf (dep : Deployment H R) (x : Option (Fin R)) (t₀ : Time) (a : ℝ) : Time :=
  clockAdvanceTime (devLogRateAt θ ω dep x) (clockAdvance (devLogRateAt θ ω dep x) t₀ + a)

/-! ### Per-entity Poisson regime switching and continuous GP modulation -/

/-- Switch rate `lamSw > 0` (median 1 switch per 5 min, unconstrained Log-Normal hyperprior). -/
def hostSwRate (h : H) : ℝ := logNorm (Real.log (1 / 300)) 1 (θ (.swHostRateG h))
def linkSwRate (i j : H) : ℝ := logNorm (Real.log (1 / 300)) 1 (θ (.swLinkRateG i j))
def chSwRate : ℝ := logNorm (Real.log (1 / 300)) 1 (θ .swChannelRateG)
def targetSwRate : ℝ := logNorm (Real.log (1 / 600)) 1 (θ .swTargetRateG)

/-- Active regime index of each entity at true time `t`. -/
def hostRegime (h : H) (t : Time) : ℤ := regimeIdx (θ (.swHostCells h)) (hostSwRate θ h) t
def linkRegime (i j : H) (t : Time) : ℤ := regimeIdx (θ (.swLinkCells i j)) (linkSwRate θ i j) t
def chRegime (t : Time) : ℤ := regimeIdx (θ .swChannelCells) (chSwRate θ) t
def targetRegime (t : Time) : ℤ := regimeIdx (θ .swTargetCells) (targetSwRate θ) t

/-- Continuous-time modulating OU GP paths (time-rescaled to hyperprior timescales). -/
def hostGP (h : H) (idx : Fin 4) (t : Time) : ℝ :=
  θ (.hostModGP h idx) (t / logNorm (Real.log 120) (3 / 5) (θ (.hostModTimeG h idx)))

def linkGP (i j : H) (idx : Fin 7) (t : Time) : ℝ :=
  θ (.linkModGP i j idx) (t / logNorm (Real.log 120) (3 / 5) (θ (.linkModTimeG i j idx)))

def pairGP [DecidableEq H] (i j : H) (t : Time) : ℝ :=
  if h : i = j then 0
  else
    let z := pairOf i j h
    θ (.pairModGP z) (t / logNorm (Real.log 180) (3 / 5) (θ (.pairModTimeG z)))

def devGP (x : Option (Fin R)) (idx : Fin 3) (t : Time) : ℝ :=
  θ (.devModGP x idx) (t / logNorm (Real.log 120) (3 / 5) (θ (.devModTimeG x idx)))

def chGP (t : Time) : ℝ :=
  θ .chModGP (t / logNorm (Real.log 120) (3 / 5) (θ .chModTimeG))

def targetGP (t : Time) : ℝ :=
  let τ := logNorm (Real.log 180) (3 / 5) (θ .targetModTimeG)
  scaledBand 1 τ (θ .targetModGP) t

/-! ### GP-modulated regime-switched Cox episode processes (all loads `< 1` everywhere) -/

/-- Host blocking duty cycles (`0`: OS pause, `1`: host medium storm), strictly summing to `< 1/4`
at every time `t` and every outcome. -/
def hostBlockLoad (h : H) (m : ℤ) (t : Time) (k : Fin 2) : ℝ :=
  let a : Fin 2 → ℝ := fun j =>
    if j = 0 then
      (-7 + (3 / 2) * xiOs θ h + (2 / 5) * θ (.hostRegimeParam h 0 m))
        + sigmoid ((1 / 2) * θ (.hostRegimeParam h 1 m)) * Real.tanh (hostGP θ h 0 t)
    else
      (-65 / 10 + 2 * xiNet θ h + (2 / 5) * θ (.hostRegimeParam h 2 m))
        + sigmoid ((1 / 2) * θ (.hostRegimeParam h 3 m)) * Real.tanh (hostGP θ h 1 t)
  (1 / 4) * softmaxLoad a k

def hostPauseMean₁ (h : H) (m : ℤ) : ℝ :=
  logNorm (Real.log (2 / 1000) + (3 / 5) * xiOs θ h) (2 / 5) (θ (.hostRegimeParam h 4 m))
def hostPauseMean₂ (h : H) (m : ℤ) : ℝ :=
  logNorm (Real.log (12 / 1000) + (3 / 5) * xiOs θ h) (2 / 5) (θ (.hostRegimeParam h 5 m))
def hostPauseWeight (h : H) (m : ℤ) : ℝ :=
  sigmoid (3 / 2 + (1 / 2) * θ (.hostRegimeParam h 6 m))

def hostStormMean₁ (h : H) (m : ℤ) : ℝ :=
  logNorm (Real.log (20 / 1000) + (2 / 5) * xiNet θ h) (2 / 5) (θ (.hostRegimeParam h 7 m))
def hostStormMean₂ (h : H) (m : ℤ) : ℝ :=
  logNorm (Real.log (180 / 1000) + (2 / 5) * xiNet θ h) (2 / 5) (θ (.hostRegimeParam h 8 m))
def hostStormWeight (h : H) (m : ℤ) : ℝ :=
  sigmoid (3 / 2 - (1 / 3) * xiNet θ h + (1 / 2) * θ (.hostRegimeParam h 9 m))

/-- Regime-switched GP-modulated host OS scheduling pause work process. -/
def hostPaused (h : H) : Time → ℝ :=
  let r₁ : ℤ → Time → ℝ := fun m t =>
    let w := hostPauseWeight θ h m
    let μ := w * hostPauseMean₁ θ h m + (1 - w) * hostPauseMean₂ θ h m
    w * hostBlockLoad θ h m t 0 / μ
  let r₂ : ℤ → Time → ℝ := fun m t =>
    let w := hostPauseWeight θ h m
    let μ := w * hostPauseMean₁ θ h m + (1 - w) * hostPauseMean₂ θ h m
    (1 - w) * hostBlockLoad θ h m t 0 / μ
  switchedCox (θ (.swHostCells h)) (hostSwRate θ h) r₁ r₂
    (hostPauseMean₁ θ h) (hostPauseMean₂ θ h)
    (fun m => ω (.hostPauseCells h 0 m)) (fun m => ω (.hostPauseCells h 1 m))

/-- Regime-switched GP-modulated host shared-medium storm work process. -/
def mediumStorm (h : H) : Time → ℝ :=
  let r₁ : ℤ → Time → ℝ := fun m t =>
    let w := hostStormWeight θ h m
    let μ := w * hostStormMean₁ θ h m + (1 - w) * hostStormMean₂ θ h m
    w * hostBlockLoad θ h m t 1 / μ
  let r₂ : ℤ → Time → ℝ := fun m t =>
    let w := hostStormWeight θ h m
    let μ := w * hostStormMean₁ θ h m + (1 - w) * hostStormMean₂ θ h m
    (1 - w) * hostBlockLoad θ h m t 1 / μ
  switchedCox (θ (.swHostCells h)) (hostSwRate θ h) r₁ r₂
    (hostStormMean₁ θ h) (hostStormMean₂ θ h)
    (fun m => ω (.hostStormCells h 0 m)) (fun m => ω (.hostStormCells h 1 m))

/-- Directed-link blocking duty cycles (`0`: FIFO link pause, `1`: burst outage), strictly
summing to `< 1/4` at every time `t` and every outcome. -/
def linkBlockLoad (i j : H) (m : ℤ) (t : Time) (k : Fin 2) : ℝ :=
  let wn := xiPairNet θ i j
  let a : Fin 2 → ℝ := fun l =>
    if l = 0 then
      (-6 + (7 / 5) * wn + (2 / 5) * θ (.linkRegimeParam i j 0 m))
        + sigmoid ((1 / 2) * θ (.linkRegimeParam i j 1 m)) * Real.tanh (linkGP θ i j 0 t)
    else
      (-7 + 2 * wn + (2 / 5) * θ (.linkRegimeParam i j 2 m))
        + sigmoid ((1 / 2) * θ (.linkRegimeParam i j 3 m)) * Real.tanh (linkGP θ i j 1 t)
  (1 / 4) * softmaxLoad a k

def linkPauseMean₁ (i j : H) (m : ℤ) : ℝ :=
  logNorm (Real.log (10 / 1000) + (2 / 5) * xiPairNet θ i j) (2 / 5) (θ (.linkRegimeParam i j 4 m))
def linkPauseMean₂ (i j : H) (m : ℤ) : ℝ :=
  logNorm (Real.log (50 / 1000) + (2 / 5) * xiPairNet θ i j) (2 / 5) (θ (.linkRegimeParam i j 5 m))
def linkPauseWeight (i j : H) (m : ℤ) : ℝ :=
  sigmoid (3 / 2 + (1 / 2) * θ (.linkRegimeParam i j 6 m))

def outageMean₁ (i j : H) (m : ℤ) : ℝ :=
  logNorm (Real.log (30 / 1000) + (2 / 5) * xiPairNet θ i j) (2 / 5) (θ (.linkRegimeParam i j 7 m))
def outageMean₂ (i j : H) (m : ℤ) : ℝ :=
  logNorm (Real.log (220 / 1000) + (2 / 5) * xiPairNet θ i j) (2 / 5) (θ (.linkRegimeParam i j 8 m))
def outageWeight (i j : H) (m : ℤ) : ℝ :=
  sigmoid (3 / 2 - (1 / 3) * xiPairNet θ i j + (1 / 2) * θ (.linkRegimeParam i j 9 m))

/-- Regime-switched GP-modulated FIFO link pause work process. -/
def linkPaused (i j : H) : Time → ℝ :=
  let r₁ : ℤ → Time → ℝ := fun m t =>
    let w := linkPauseWeight θ i j m
    let μ := w * linkPauseMean₁ θ i j m + (1 - w) * linkPauseMean₂ θ i j m
    w * linkBlockLoad θ i j m t 0 / μ
  let r₂ : ℤ → Time → ℝ := fun m t =>
    let w := linkPauseWeight θ i j m
    let μ := w * linkPauseMean₁ θ i j m + (1 - w) * linkPauseMean₂ θ i j m
    (1 - w) * linkBlockLoad θ i j m t 0 / μ
  switchedCox (θ (.swLinkCells i j)) (linkSwRate θ i j) r₁ r₂
    (linkPauseMean₁ θ i j) (linkPauseMean₂ θ i j)
    (fun m => ω (.linkPauseCells i j 0 m)) (fun m => ω (.linkPauseCells i j 1 m))

/-- Regime-switched GP-modulated clustered burst-outage work process. -/
def outage (i j : H) : Time → ℝ :=
  let r₁ : ℤ → Time → ℝ := fun m t =>
    let w := outageWeight θ i j m
    let μ := w * outageMean₁ θ i j m + (1 - w) * outageMean₂ θ i j m
    w * linkBlockLoad θ i j m t 1 / μ
  let r₂ : ℤ → Time → ℝ := fun m t =>
    let w := outageWeight θ i j m
    let μ := w * outageMean₁ θ i j m + (1 - w) * outageMean₂ θ i j m
    (1 - w) * linkBlockLoad θ i j m t 1 / μ
  switchedCox (θ (.swLinkCells i j)) (linkSwRate θ i j) r₁ r₂
    (outageMean₁ θ i j) (outageMean₂ θ i j)
    (fun m => ω (.outageCells i j 0 m)) (fun m => ω (.outageCells i j 1 m))

/-- Regime-switched GP-modulated storm-gated burst-loss work process (load `< 1/2` everywhere). -/
def stormLoss (i j : H) : Time → ℝ :=
  let wn := xiPairNet θ i j
  let load : ℤ → Time → ℝ := fun m t =>
    (1 / 2) * sigmoid ((-11 / 2 + 2 * wn + (2 / 5) * θ (.linkRegimeParam i j 10 m))
      + sigmoid ((1 / 2) * θ (.linkRegimeParam i j 11 m)) * Real.tanh (linkGP θ i j 2 t))
  let d₁ : ℤ → ℝ := fun m => logNorm (Real.log (25 / 1000)) (2 / 5) (θ (.linkRegimeParam i j 12 m))
  let d₂ : ℤ → ℝ := fun m => logNorm (Real.log (60 / 1000)) (2 / 5) (θ (.linkRegimeParam i j 13 m))
  let w : ℤ → ℝ := fun m => sigmoid (3 / 2 + (1 / 2) * θ (.linkRegimeParam i j 14 m))
  let r₁ : ℤ → Time → ℝ := fun m t => w m * load m t / (w m * d₁ m + (1 - w m) * d₂ m)
  let r₂ : ℤ → Time → ℝ := fun m t => (1 - w m) * load m t / (w m * d₁ m + (1 - w m) * d₂ m)
  switchedCox (θ (.swLinkCells i j)) (linkSwRate θ i j) r₁ r₂ d₁ d₂
    (fun m => ω (.stormLossCells i j 0 m)) (fun m => ω (.stormLossCells i j 1 m))

/-- Regime-switched GP-modulated shared-RF-channel storm work process (load `< 1/4` everywhere). -/
def channelStorm : Time → ℝ :=
  let load : ℤ → Time → ℝ := fun m t =>
    (1 / 4) * sigmoid ((-6 + (9 / 5) * xiCh θ + (2 / 5) * θ (.chRegimeParam 0 m))
      + sigmoid ((1 / 2) * θ (.chRegimeParam 1 m)) * Real.tanh (chGP θ t))
  let d₁ : ℤ → ℝ := fun m =>
    logNorm (Real.log (45 / 1000) + (2 / 5) * xiCh θ) (2 / 5) (θ (.chRegimeParam 2 m))
  let d₂ : ℤ → ℝ := fun m =>
    logNorm (Real.log (350 / 1000) + (2 / 5) * xiCh θ) (2 / 5) (θ (.chRegimeParam 3 m))
  let w : ℤ → ℝ := fun m =>
    sigmoid (3 / 2 - (1 / 3) * xiCh θ + (1 / 2) * θ (.chRegimeParam 4 m))
  let r₁ : ℤ → Time → ℝ := fun m t => w m * load m t / (w m * d₁ m + (1 - w m) * d₂ m)
  let r₂ : ℤ → Time → ℝ := fun m t => (1 - w m) * load m t / (w m * d₁ m + (1 - w m) * d₂ m)
  switchedCox (θ .swChannelCells) (chSwRate θ) r₁ r₂ d₁ d₂
    (fun m => ω (.chStormCells 0 m)) (fun m => ω (.chStormCells 1 m))

/-- Regime-switched per-link FIFO MAC retry head-of-line blocking load (`< 1/4` everywhere,
negligible on wired LAN `xiPairNet ≈ 0`, active `5–30 ms` burst stalls on Wi-Fi). -/
def macHolLoad (i j : H) (m : ℤ) : ℝ :=
  (1 / 4) * sigmoid (-12 + 3 * xiPairNet θ i j + (2 / 5) * θ (.linkMacHolParam i j 0 m))

/-- Mean duration of a per-link FIFO MAC retry head-of-line stall (median `5 ms`). -/
def macHolMean (i j : H) (m : ℤ) : ℝ :=
  logNorm (Real.log (5 / 1000)) (3 / 5) (θ (.linkMacHolParam i j 1 m))

/-- Per-link continuous-time in-order FIFO MAC retry head-of-line blocking work process. -/
def macHolPaused (i j : H) : Time → ℝ :=
  let r : ℤ → Time → ℝ := fun m _ => macHolLoad θ i j m / (2 * macHolMean θ i j m)
  switchedCox (θ (.swLinkCells i j)) (linkSwRate θ i j) r r
    (macHolMean θ i j) (macHolMean θ i j)
    (fun m => ω (.macHolCells i j 0 m)) (fun m => ω (.macHolCells i j 1 m))

/-- Beacon power-save interval `T_b > 0` on link `(i, j)` (median `100 ms`, continuously covering
standard `102.4 ms` 802.11 TBTT beacon periods). -/
def beaconPeriod (i j : H) : ℝ :=
  logNorm (Real.log (1 / 10)) (1 / 5) (θ (.linkBeaconPerG i j))

/-- Power-save buffering duty amplitude `a_ps ∈ (0, 9/10)` on link `(i, j)` in regime `m`
(`< 1 µs` wait on wired LAN `xiPairNet = 0`, up to `~80 ms` sawtooth wakeups on Wi-Fi). -/
def beaconAmp (i j : H) (m : ℤ) : ℝ :=
  (9 / 10) * sigmoid (-12 + 4 * xiPairNet θ i j + (2 / 5) * θ (.linkBeaconAmpParam i j m))

/-- Beacon-aligned periodic power-save buffering wait on link `(i, j)` at link-frame time `t`:
nonnegative and strictly FIFO (`t ↦ t + beaconWait i j t` is strictly increasing within each
regime, compressing packets arriving during sleep into a beacon-aligned burst). -/
def beaconWait (i j : H) (t : Time) : ℝ :=
  let T_b := beaconPeriod θ i j
  let a_ps := beaconAmp θ i j (linkRegime θ i j t)
  a_ps * T_b * (1 - Int.fract (t / T_b + ω (.linkBeaconPhaseU i j)))

theorem beaconWait_nonneg (i j : H) (t : Time) : 0 ≤ beaconWait θ ω i j t := by
  unfold beaconWait beaconAmp beaconPeriod
  have h1 : 0 ≤ (9 / 10 : ℝ) * sigmoid (-12 + 4 * xiPairNet θ i j
      + (2 / 5) * θ (.linkBeaconAmpParam i j (linkRegime θ i j t))) :=
    mul_nonneg (by norm_num) (sigmoid_pos _).le
  have h2 : 0 ≤ logNorm (Real.log (1 / 10)) (1 / 5) (θ (.linkBeaconPerG i j)) :=
    (logNorm_pos _ _ _).le
  have h3 : 0 ≤ 1 - Int.fract (t / logNorm (Real.log (1 / 10)) (1 / 5) (θ (.linkBeaconPerG i j))
      + ω (.linkBeaconPhaseU i j)) := by
    linarith [Int.fract_lt_one (t / logNorm (Real.log (1 / 10)) (1 / 5) (θ (.linkBeaconPerG i j))
      + ω (.linkBeaconPhaseU i j))]
  exact mul_nonneg (mul_nonneg h1 h2) h3

/-- Persistent multi-second driver timestamp-bias episode load on device `x` (`< 1/4` everywhere,
`~4.2e-6` on clean OS `xiOs = 0`, active a.s. on long runs). -/
def devBiasLoad (dep : Deployment H R) (x : Option (Fin R)) (m : ℤ) : ℝ :=
  let h := devHost dep x
  (1 / 4) * sigmoid (-11 + (3 / 2) * xiOs θ h + (2 / 5) * θ (.devBiasParam x 0 m))

/-- Mean duration of a persistent driver timestamp-bias episode (median `2 s`, `0.5..10 s`). -/
def devBiasMean (x : Option (Fin R)) (m : ℤ) : ℝ :=
  logNorm (Real.log 2) (1 / 2) (θ (.devBiasParam x 1 m))

/-- Continuous-time Cox episode process governing persistent multi-second driver timestamp-bias
excursions on device `x`. -/
def devBiasEp (dep : Deployment H R) (x : Option (Fin R)) : Time → ℝ :=
  let h := devHost dep x
  let r : ℤ → Time → ℝ := fun m _ => devBiasLoad θ dep x m / (2 * devBiasMean θ x m)
  switchedCox (θ (.swHostCells h)) (hostSwRate θ h) r r
    (devBiasMean θ x) (devBiasMean θ x)
    (fun m => ω (.devBiasCells x 0 m)) (fun m => ω (.devBiasCells x 1 m))

/-- Signed persistent driver timestamp-bias step (median `±50 ms`, `[18 ms, 136 ms]` at `±2σ`)
active during `0 < backlog (devBiasEp θ ω dep x) t`, identically `0` outside episodes. -/
def devBiasStep (dep : Deployment H R) (x : Option (Fin R)) (t : Time) : ℝ :=
  let m := hostRegime θ (devHost dep x) t
  let amp := logNorm (Real.log (1 / 20)) (1 / 2) (θ (.devBiasParam x 2 m))
  let sgn : ℝ := if 0 ≤ θ (.devBiasParam x 3 m) then 1 else -1
  if 0 < backlog (devBiasEp θ ω dep x) t then sgn * amp else 0

/-! ### Dynamic link baseline, bounded-volatility jitter, MAC retries, storm couplings & drops -/

/-- Regime-dependent Poisson redraw rate for route/MCS shifts on `(i, j)`. -/
def routeJumpRate (i j : H) (m : ℤ) : ℝ :=
  logNorm (Real.log (1 / 120)) (4 / 5) (θ (.linkRegimeParam i j 17 m))

/-- Time-varying nonnegative dynamic baseline delay on `(i, j)` combining smooth pair-shared
RTT wander (in the shared sender/AP reference frame `ct` for exact host-time gauge symmetry),
directional asymmetry wander, and inhomogeneous-Poisson route/MCS shifts (via `cumIntensity`,
free of wall-clock teleportation across regime switches). -/
def dynBaseDelay [DecidableEq H] (i j : H) (rel ct : Time) : ℝ :=
  let m := linkRegime θ i j rel
  let wn := xiPairNet θ i j
  let pairAmp := logNorm (Real.log (4 / 100000) + (8 / 5) * wn) (7 / 20)
    (θ (.linkRegimeParam i j 15 m))
  let dirAmp := logNorm (Real.log (2 / 100000) + (8 / 5) * (wn + (3 / 10) * xiPair θ i j)) (7 / 20)
    (θ (.linkRegimeParam i j 16 m))
  let jmpScale := logNorm (Real.log (4 / 100000) + (8 / 5) * wn) (7 / 20)
    (θ (.linkRegimeParam i j 18 m))
  let jmpClk := cumIntensity (θ (.swLinkCells i j)) (linkSwRate θ i j) (routeJumpRate θ i j) rel
  let jmpIdx : ℤ := ⌊ω (.routeJumpCount i j) jmpClk⌋
  pairAmp * unitMod (pairGP θ i j ct) + dirAmp * unitMod (linkGP θ i j 3 rel)
    + jmpScale * max 0 (ω (.routeJumpExp i j jmpIdx))

theorem dynBaseDelay_nonneg [DecidableEq H] (i j : H) (rel ct : Time) :
    0 ≤ dynBaseDelay θ ω i j rel ct := by
  unfold dynBaseDelay
  have h1 := mul_nonneg (logNorm_pos (Real.log (4 / 100000) + 8 / 5 * xiPairNet θ i j) (7 / 20)
    (θ (.linkRegimeParam i j 15 (linkRegime θ i j rel)))).le (unitMod_pos (pairGP θ i j ct)).le
  have h2 := mul_nonneg (logNorm_pos (Real.log (2 / 100000)
      + 8 / 5 * (xiPairNet θ i j + 3 / 10 * xiPair θ i j)) (7 / 20)
    (θ (.linkRegimeParam i j 16 (linkRegime θ i j rel)))).le
    (unitMod_pos (linkGP θ i j 3 rel)).le
  have h3 := mul_nonneg (logNorm_pos (Real.log (4 / 100000) + 8 / 5 * xiPairNet θ i j) (7 / 20)
    (θ (.linkRegimeParam i j 18 (linkRegime θ i j rel)))).le
    (le_max_left (0 : ℝ) (ω (.routeJumpExp i j
      ⌊ω (.routeJumpCount i j) (cumIntensity (θ (.swLinkCells i j)) (linkSwRate θ i j)
        (routeJumpRate θ i j) rel)⌋)))
  linarith

def txJitRate (h : H) (m : ℤ) : ℝ :=
  logNorm (Real.log 10 + (1 / 2) * xiNet θ h) (2 / 5) (θ (.hostRegimeParam h 10 m))

def rxJitRate (h : H) (m : ℤ) : ℝ :=
  logNorm (Real.log 10 + (1 / 2) * xiNet θ h) (2 / 5) (θ (.hostRegimeParam h 13 m))

def ownJitRate (i j : H) (m : ℤ) : ℝ :=
  logNorm (Real.log 15 + (1 / 2) * xiPairNet θ i j) (2 / 5) (θ (.linkRegimeParam i j 19 m))

/-- Bounded-volatility shared outgoing TX jitter of host `h` (using `cumIntensity` redrawing). -/
def txJitter (h : H) (t : Time) : ℝ :=
  let m := hostRegime θ h t
  let scale := logNorm (Real.log (8 / 100000) + (8 / 5) * xiNet θ h) (7 / 20)
    (θ (.hostRegimeParam h 11 m))
  let vol := sigmoid (-1 / 2 + (1 / 2) * θ (.hostRegimeParam h 12 m))
  let clk := cumIntensity (θ (.swHostCells h)) (hostSwRate θ h) (txJitRate θ h) t
  let lvl := max 0 (ω (.txJitExp h ⌊ω (.txJitCount h) clk⌋))
  scale * Real.exp (vol * Real.tanh (hostGP θ h 2 t)) * lvl

/-- Bounded-volatility shared incoming RX jitter of host `h` (using `cumIntensity` redrawing). -/
def rxJitter (h : H) (t : Time) : ℝ :=
  let m := hostRegime θ h t
  let scale := logNorm (Real.log (8 / 100000) + (8 / 5) * xiNet θ h) (7 / 20)
    (θ (.hostRegimeParam h 14 m))
  let vol := sigmoid (-1 / 2 + (1 / 2) * θ (.hostRegimeParam h 15 m))
  let clk := cumIntensity (θ (.swHostCells h)) (hostSwRate θ h) (rxJitRate θ h) t
  let lvl := max 0 (ω (.rxJitExp h ⌊ω (.rxJitCount h) clk⌋))
  scale * Real.exp (vol * Real.tanh (hostGP θ h 3 t)) * lvl

/-- Bounded-volatility redrawn own-link jitter on `(i, j)` (using `cumIntensity` redrawing). -/
def ownJitter (i j : H) (t : Time) : ℝ :=
  let m := linkRegime θ i j t
  let wn := xiPairNet θ i j
  let scale := logNorm (Real.log (1 / 10000) + (8 / 5) * wn) (7 / 20)
    (θ (.linkRegimeParam i j 20 m))
  let vol := sigmoid (-1 / 2 + (1 / 2) * θ (.linkRegimeParam i j 21 m))
  let clk := cumIntensity (θ (.swLinkCells i j)) (linkSwRate θ i j) (ownJitRate θ i j) t
  let lvl := max 0 (ω (.ownJitExp i j ⌊ω (.ownJitCount i j) clk⌋))
  scale * Real.exp (vol * Real.tanh (linkGP θ i j 4 t)) * lvl

/-- Bounded-volatility i.i.d. per-packet jitter on `(i, j)` for message `q` at release `t`. -/
def pktJitter (i j : H) (t : Time) (q : ℕ) : ℝ :=
  let m := linkRegime θ i j t
  let wn := xiPairNet θ i j
  let scale := logNorm (Real.log (8 / 100000) + (8 / 5) * wn) (7 / 20)
    (θ (.linkRegimeParam i j 22 m))
  let vol := sigmoid (-1 / 2 + (1 / 2) * θ (.linkRegimeParam i j 23 m))
  scale * Real.exp (vol * Real.tanh (linkGP θ i j 5 t)) * max 0 (ω (.pktJitExp i j q))

theorem txJitter_nonneg (h : H) (t : Time) : 0 ≤ txJitter θ ω h t :=
  mul_nonneg (mul_nonneg (logNorm_pos _ _ _).le (Real.exp_pos _).le) (le_max_left _ _)

theorem rxJitter_nonneg (h : H) (t : Time) : 0 ≤ rxJitter θ ω h t :=
  mul_nonneg (mul_nonneg (logNorm_pos _ _ _).le (Real.exp_pos _).le) (le_max_left _ _)

theorem ownJitter_nonneg (i j : H) (t : Time) : 0 ≤ ownJitter θ ω i j t :=
  mul_nonneg (mul_nonneg (logNorm_pos _ _ _).le (Real.exp_pos _).le) (le_max_left _ _)

theorem pktJitter_nonneg (i j : H) (t : Time) (q : ℕ) : 0 ≤ pktJitter θ ω i j t q :=
  mul_nonneg (mul_nonneg (logNorm_pos _ _ _).le (Real.exp_pos _).le) (le_max_left _ _)

/-- Per-attempt MAC failure probability `p_mac ∈ (0, 3/5)` driving IEEE 802.11-style binary
exponential retry backoff AND retry-exhaustion drops (`u < p_mac ^ 5`), elevated during active
host/channel storms to couple late delivery with packet loss. -/
def macFailProb (i j : H) (rel ct sb chb : Time) : ℝ :=
  let m := linkRegime θ i j rel
  let wn := xiPairNet θ i j
  let stormBoost := (if 0 < sb then (1 : ℝ) else 0) + (if 0 < chb then (1 : ℝ) else 0)
  (3 / 5) * sigmoid ((-16 / 5 + 2 * wn + (1 / 2) * θ (.linkRegimeParam i j 28 m))
    + (1 / 2) * Real.tanh (linkGP θ i j 6 rel)
    + (1 / 3) * Real.tanh (chGP θ ct) + stormBoost)

def macRetrySlot (i j : H) (rel : Time) : ℝ :=
  let m := linkRegime θ i j rel
  logNorm (Real.log (5 / 10000) + (11 / 10) * xiPairNet θ i j) (7 / 20)
    (θ (.linkRegimeParam i j 29 m))

def macRetryDelay (i j : H) (rel ct sb chb : Time) (q : ℕ) : ℝ :=
  macRetryBackoff (macFailProb θ i j rel ct sb chb) (ω (.pktMacU i j q))
    * macRetrySlot θ i j rel * max 0 (ω (.pktMacExp i j q))

theorem macRetryDelay_nonneg (i j : H) (rel ct sb chb : Time) (q : ℕ) :
    0 ≤ macRetryDelay θ ω i j rel ct sb chb q :=
  mul_nonneg (mul_nonneg (macRetryBackoff_nonneg _ _) (logNorm_pos _ _ _).le) (le_max_left _ _)

/-- Time-varying positive host-medium storm delay coupling and jitter inflation factors
(shared across all outgoing links of host `i`). -/
def stormCouplingAt (i : H) (t : Time) : ℝ :=
  let m := hostRegime θ i t
  sigmoid (-5 / 2 + (5 / 2) * xiNet θ i + (2 / 5) * θ (.hostRegimeParam i 16 m))
    * Real.exp ((1 / 5) * Real.tanh (hostGP θ i 1 t))

def stormJitterFactorAt (i : H) (t : Time) : ℝ :=
  let m := hostRegime θ i t
  logNorm (-1 + (6 / 5) * xiNet θ i) (2 / 5) (θ (.hostRegimeParam i 17 m))
    * Real.exp ((1 / 5) * Real.tanh (hostGP θ i 1 t))

/-- Time-varying positive shared-channel storm delay coupling and jitter inflation factors
(evaluated in the shared sender/AP reference frame `ct` for exact gauge symmetry). -/
def channelCouplingAt (i j : H) (rel ct : Time) : ℝ :=
  let m := linkRegime θ i j rel
  sigmoid (-5 / 2 + (5 / 2) * xiPairNet θ i j + (2 / 5) * θ (.linkRegimeParam i j 24 m))
    * Real.exp ((1 / 5) * Real.tanh (chGP θ ct))

def channelJitterFactorAt (i j : H) (rel ct : Time) : ℝ :=
  let m := linkRegime θ i j rel
  logNorm (-1 + (6 / 5) * xiPairNet θ i j) (2 / 5) (θ (.linkRegimeParam i j 25 m))
    * Real.exp ((1 / 5) * Real.tanh (chGP θ ct))

/-- Dedicated time-varying GP-modulated independent per-packet drop probability `p_{ij}(t) ∈ (0, 1)`
(using dedicated indices `26, 27`, separate from `stormLoss` index `10`; wired LAN median ~3e-7). -/
def dropProbAt (i j : H) (t : Time) : ℝ :=
  let m := linkRegime θ i j t
  sigmoid ((-25 / 2 + 3 * xiPairNet θ i j + (4 / 5) * θ (.linkRegimeParam i j 26 m))
    + sigmoid ((1 / 2) * θ (.linkRegimeParam i j 27 m)) * Real.tanh (linkGP θ i j 6 t))

/-- Whether message `q` sent on `(i, j)` at true time `s` leaves, is released, accesses the
shared RF channel, is dropped (outage, MAC retry exhaustion, independent drop, or storm loss),
reaches `j`'s kernel, or is observed by `j`'s userspace. -/
def leaves (i : H) (s : Time) : Time := s + backlog (hostPaused θ ω i) s

def released (i j : H) (s : Time) : Time :=
  leaves θ ω i s + backlog (linkPaused θ ω i j) (leaves θ ω i s)

def channelTime [DecidableEq H] (dep : Deployment H R) (i : H) (s : Time) : Time :=
  leaves θ ω i s + baseSplit θ ω i dep.sender * baseRtt θ i dep.sender

def lost [DecidableEq H] (dep : Deployment H R) (i j : H) (s : Time) (q : ℕ) : Prop :=
  let lv := leaves θ ω i s
  let rel := released θ ω i j s
  let ct := channelTime θ ω dep i s
  let sb := backlog (mediumStorm θ ω i) lv
  let chb := backlog (channelStorm θ ω) ct
  0 < backlog (outage θ ω i j) rel
    ∨ ω (.pktMacU i j q) < macFailProb θ i j rel ct sb chb ^ 5
    ∨ ω (.pktDropU i j q) < dropProbAt θ i j rel
    ∨ ((0 < sb ∨ 0 < chb) ∧ 0 < backlog (stormLoss θ ω i j) lv)

def arrivesAtRx [DecidableEq H] (dep : Deployment H R) (i j : H) (s : Time) (q : ℕ) : Time :=
  let lv := leaves θ ω i s
  let rel := released θ ω i j s
  let hol := rel + backlog (macHolPaused θ ω i j) rel
  let tx := hol + beaconWait θ ω i j hol
  let ct := channelTime θ ω dep i s
  let sb := backlog (mediumStorm θ ω i) lv
  let chb := backlog (channelStorm θ ω) ct
  let jScale := 1 + (if 0 < sb then stormJitterFactorAt θ i lv else 0)
    + (if 0 < chb then channelJitterFactorAt θ i j rel ct else 0)
  tx + txNicBase θ ω i + stormCouplingAt θ i lv * sb + channelCouplingAt θ i j rel ct * chb
    + txJitter θ ω i lv + baseSplit θ ω i j * baseRtt θ i j + dynBaseDelay θ ω i j rel ct
    + macRetryDelay θ ω i j rel ct sb chb q
    + jScale * ownJitter θ ω i j rel + pktJitter θ ω i j rel q

def reaches [DecidableEq H] (dep : Deployment H R) (i j : H) (s : Time) (q : ℕ) : Time :=
  arrivesAtRx θ ω dep i j s q + rxNicBase θ ω j + rxJitter θ ω j (arrivesAtRx θ ω dep i j s q)

def observed [DecidableEq H] (dep : Deployment H R) (i j : H) (s : Time) (q : ℕ) : Time :=
  reaches θ ω dep i j s q + backlog (hostPaused θ ω j) (reaches θ ω dep i j s q)

theorem s_lt_reaches [DecidableEq H] (dep : Deployment H R) (i j : H) (s : Time) (q : ℕ) :
    s < reaches θ ω dep i j s q := by
  set lv := leaves θ ω i s
  set rel := released θ ω i j s
  set hol := rel + backlog (macHolPaused θ ω i j) rel
  set ct := channelTime θ ω dep i s
  set sb := backlog (mediumStorm θ ω i) lv
  set chb := backlog (channelStorm θ ω) ct
  have h1 : 0 ≤ backlog (hostPaused θ ω i) s := backlog_nonneg _ _
  have h2 : 0 ≤ backlog (linkPaused θ ω i j) lv := backlog_nonneg _ _
  have hhol : 0 ≤ backlog (macHolPaused θ ω i j) rel := backlog_nonneg _ _
  have hbc : 0 ≤ beaconWait θ ω i j hol := beaconWait_nonneg θ ω i j hol
  have htxb : 0 < txNicBase θ ω i := txNicBase_pos θ ω i
  have hrxb : 0 < rxNicBase θ ω j := rxNicBase_pos θ ω j
  have h3 : 0 ≤ stormCouplingAt θ i lv * sb :=
    mul_nonneg (mul_nonneg (sigmoid_pos _).le (Real.exp_pos _).le) (backlog_nonneg _ _)
  have h4 : 0 ≤ channelCouplingAt θ i j rel ct * chb :=
    mul_nonneg (mul_nonneg (sigmoid_pos _).le (Real.exp_pos _).le) (backlog_nonneg _ _)
  have h5 : 0 ≤ txJitter θ ω i lv := txJitter_nonneg θ ω i lv
  have h6 : 0 < baseSplit θ ω i j * baseRtt θ i j :=
    mul_pos (baseSplit_pos θ ω i j) (baseRtt_pos θ i j)
  have h7 : 0 ≤ dynBaseDelay θ ω i j rel ct := dynBaseDelay_nonneg θ ω i j rel ct
  have hmac : 0 ≤ macRetryDelay θ ω i j rel ct sb chb q :=
    macRetryDelay_nonneg θ ω i j rel ct sb chb q
  have hsc1 : 0 ≤ if 0 < sb then stormJitterFactorAt θ i lv else 0 := by
    split_ifs
    · exact mul_nonneg (logNorm_pos _ _ _).le (Real.exp_pos _).le
    · exact le_rfl
  have hsc2 : 0 ≤ if 0 < chb then channelJitterFactorAt θ i j rel ct else 0 := by
    split_ifs
    · exact mul_nonneg (logNorm_pos _ _ _).le (Real.exp_pos _).le
    · exact le_rfl
  have h8 : 0 ≤ (1 + (if 0 < sb then stormJitterFactorAt θ i lv else 0)
        + (if 0 < chb then channelJitterFactorAt θ i j rel ct else 0))
      * ownJitter θ ω i j rel :=
    mul_nonneg (by linarith) (ownJitter_nonneg θ ω i j rel)
  have h9 : 0 ≤ pktJitter θ ω i j rel q := pktJitter_nonneg θ ω i j rel q
  have h10 : 0 ≤ rxJitter θ ω j (arrivesAtRx θ ω dep i j s q) := rxJitter_nonneg θ ω j _
  have hre : reaches θ ω dep i j s q
      = s + backlog (hostPaused θ ω i) s + backlog (linkPaused θ ω i j) lv
        + backlog (macHolPaused θ ω i j) rel + beaconWait θ ω i j hol
        + txNicBase θ ω i + stormCouplingAt θ i lv * sb + channelCouplingAt θ i j rel ct * chb
        + txJitter θ ω i lv + baseSplit θ ω i j * baseRtt θ i j + dynBaseDelay θ ω i j rel ct
        + macRetryDelay θ ω i j rel ct sb chb q
        + (1 + (if 0 < sb then stormJitterFactorAt θ i lv else 0)
          + (if 0 < chb then channelJitterFactorAt θ i j rel ct else 0))
          * ownJitter θ ω i j rel
        + pktJitter θ ω i j rel q + rxNicBase θ ω j
        + rxJitter θ ω j (arrivesAtRx θ ω dep i j s q) := by
    unfold reaches arrivesAtRx; rfl
  rw [hre]
  linarith

theorem reaches_le_observed [DecidableEq H] (dep : Deployment H R) (i j : H) (s : Time) (q : ℕ) :
    reaches θ ω dep i j s q ≤ observed θ ω dep i j s q :=
  le_add_of_nonneg_right (backlog_nonneg _ _)

/-! ### Audio device processes and bounded-volatility time-varying target latency -/

/-- Bounded-volatility callback handling jitter of device `x` on block `b` at time `t`. -/
def devCbJitter (dep : Deployment H R) (x : Option (Fin R)) (b : ℕ) (t : Time) : ℝ :=
  let h := devHost dep x
  let m := hostRegime θ h t
  let scale := logNorm (Real.log (1 / 10000) + (1 / 2) * xiOs θ h) (2 / 5)
    (θ (.devRegimeParam x 0 m))
  let vol := sigmoid (-1 / 2 + (1 / 2) * θ (.devRegimeParam x 1 m))
  scale * Real.exp (vol * Real.tanh (devGP θ x 0 t)) * max 0 (ω (.devCbExp x b))

theorem devCbJitter_nonneg (dep : Deployment H R) (x : Option (Fin R)) (b : ℕ) (t : Time) :
    0 ≤ devCbJitter θ ω dep x b t :=
  mul_nonneg (mul_nonneg (logNorm_pos _ _ _).le (Real.exp_pos _).le) (le_max_left _ _)

/-- Combined hardware timestamp report error on device `x`, block `b`, true time `t`:
bounded-volatility correlated OU GP (with seconds-scale persistent driver timescale
`devReportTimeG`) + phase-locked bounded quantization (`devQuantU x 0` initial hardware phase) +
OS-stress-coupled sparse Cox outliers (probability strictly `< 1/2` everywhere) + signed
pause-coupled bias. All moments finite. -/
def devTotalReportErr (dep : Deployment H R) (x : Option (Fin R)) (b : ℕ) (t q : Time) : ℝ :=
  let h := devHost dep x
  let m := hostRegime θ h t
  let repStd := logNorm (Real.log (1 / 10000)) (2 / 5) (θ (.devRegimeParam x 2 m))
  let repVol := sigmoid (-1 / 2 + (1 / 2) * θ (.devRegimeParam x 3 m))
  let repTime := logNorm (Real.log 2) (3 / 5) (θ (.devReportTimeG x))
  let gpErr := repStd * Real.exp (repVol * Real.tanh (devGP θ x 1 t))
    * ω (.devReportGP x) (t / repTime)
  let qStep := logNorm (Real.log (1 / 2000)) (1 / 2) (θ (.devQuantStepG x))
  let qErr := qStep * (Int.fract (t / qStep + ω (.devQuantU x 0)) - 1 / 2)
  let outProb := (1 / 2) * sigmoid ((-5 + (2 / 5) * xiOs θ h
    + (3 / 10) * θ (.devRegimeParam x 4 m)) + (1 / 2) * Real.tanh (devGP θ x 2 t))
  let outAmp := logNorm (Real.log 1) (3 / 5) (θ (.devRegimeParam x 5 m))
  let outErr := if ω (.devOutU x b) < outProb then outAmp * ω (.devOutJumpG x b) else 0
  let pBias := logNorm (Real.log (1 / 200) + (3 / 5) * xiOs θ h) (2 / 5)
    (θ (.devRegimeParam x 6 m)) * Real.tanh (θ (.devRegimeParam x 7 m))
  gpErr + qErr + outErr + pBias * backlog (hostPaused θ ω h) q + devBiasStep θ ω dep x t

/-- Piecewise-constant regime-switched lip-sync target latency process `L*(t) > 0`
(discrete configuration/video-path jumps at independent Poisson regime switches; all moments
finite). -/
def targetLatencyAt (t : Time) : ℝ :=
  let m := targetRegime θ t
  logNorm (Real.log (1 / 20)) (7 / 20) (θ (.targetRegimeParam 0 m))

theorem targetLatencyAt_pos (t : Time) : 0 < targetLatencyAt θ t :=
  logNorm_pos _ _ _

/-! ## Deterministic `World H R` construction (decoupled device startup staggers) -/

/-- Physical start time of playback device `d = dep.device r`: drawn around true time `0` with
realistic standard deviation `250 ms` (`1 / 4 s`), independent across physical DACs and completely
decoupled from `hostOffset`. -/
def devStartTime (d : Fin R) : Time := (1 / 4) * ω (.devStartG d)

/-- Capture true time of frame `n` (frame 0 captured at true time `0`). -/
def captureAt (dep : Deployment H R) (n : ℕ) : Time :=
  devTimeOf θ ω dep none 0 ((n : ℝ) / dep.rate)

/-- Playback true time of output sample `k` of speaker `r` (starting at `devStartTime`). -/
def outAt (dep : Deployment H R) (r : Fin R) (k : ℕ) : Time :=
  devTimeOf θ ω dep (some (dep.device r)) (devStartTime ω (dep.device r)) ((k : ℝ) / dep.rate)

/-- Nominal device request time of playback block `b` of speaker `r`. -/
def requestAt (dep : Deployment H R) (r : Fin R) (b : ℕ) : Time :=
  devTimeOf θ ω dep (some (dep.device r)) (devStartTime ω (dep.device r))
    (((b * dep.devBlockSize (some (dep.device r)) : ℕ) : ℝ) / dep.rate - dep.speakerLead r)

private theorem clockAdvanceTime_strictMono_dev (hreg : PathsRegular θ ω) (dep : Deployment H R)
    (x : Option (Fin R)) : StrictMono (clockAdvanceTime (devLogRateAt θ ω dep x)) :=
  clockAdvanceTime_strictMono (continuous_devLogRateAt θ ω hreg dep x)
    (clockAdvance_surjective (continuous_devLogRateAt θ ω hreg dep x)
      (clockAdvance_tendsto_atTop_of_bdd (continuous_devLogRateAt θ ω hreg dep x)
        (abs_devLogRateAt_le θ ω dep x))
      (clockAdvance_tendsto_atBot_of_bdd (continuous_devLogRateAt θ ω hreg dep x)
        (abs_devLogRateAt_le θ ω dep x)))

theorem captureAt_strictMono (hreg : PathsRegular θ ω) (dep : Deployment H R) :
    StrictMono (captureAt θ ω dep) := by
  intro a b hab
  refine clockAdvanceTime_strictMono_dev θ ω hreg dep none ?_
  have hlt : (a : ℝ) / dep.rate < (b : ℝ) / dep.rate :=
    div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) dep.rate_pos
  linarith

theorem outAt_strictMono (hreg : PathsRegular θ ω) (dep : Deployment H R) (r : Fin R) :
    StrictMono (outAt θ ω dep r) := by
  intro a b hab
  refine clockAdvanceTime_strictMono_dev θ ω hreg dep (some (dep.device r)) ?_
  have hlt : (a : ℝ) / dep.rate < (b : ℝ) / dep.rate :=
    div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) dep.rate_pos
  linarith

/-- Pre-pause FIFO handover time of capture block `b`. -/
def capturePrePause (dep : Deployment H R) (b : ℕ) : Time :=
  fifoMax (fun b' =>
    let lastCap := captureAt θ ω dep ((b' + 1) * dep.devBlockSize none - 1)
    lastCap + devCbJitter θ ω dep none b' lastCap) b

/-- Pre-pause FIFO request time of playback block `b` of speaker `r`. -/
def speakerPrePause (dep : Deployment H R) (r : Fin R) (b : ℕ) : Time :=
  fifoMax (fun b' =>
    let req := requestAt θ ω dep r b'
    req + devCbJitter θ ω dep (some (dep.device r)) b' req) b

/-- Delivery outcome of message `q` sent on `(i, j)` at true time `s`. -/
def delivery [DecidableEq H] (dep : Deployment H R) (i j : H) (s : Time) (q : ℕ) : Option Time := by
  classical
  exact if lost θ ω dep i j s q then none else some (observed θ ω dep i j s q)

/-- **The concrete `World H R` built from a regular path tuple `(θ, ω)` of `UnifiedWorld`.** -/
def buildWorld [DecidableEq H] (hreg : PathsRegular θ ω) (dep : Deployment H R) : World H R where
  rate := dep.rate
  rate_pos := dep.rate_pos
  sender := dep.sender
  host := dep.host
  hosts := dep.hosts_covered
  clock h :=
    { read := hostReading θ ω h
      strictMono := hostReading_strictMono θ ω hreg h
      continuous := hostReading_continuous θ ω hreg h }
  source :=
    { capture := captureAt θ ω dep
      capture_strictMono := captureAt_strictMono θ ω hreg dep
      first := fun b => b * dep.devBlockSize none
      first_zero := zero_mul _
      first_strictMono := fun _ _ hab => mul_lt_mul_of_pos_right hab (dep.devBlockSize_pos none)
      handed := fun b => handledAt (hostPaused θ ω dep.sender) (capturePrePause θ ω dep b)
      handed_mono := (handledAt_mono (switchedCox_tame ..) (switchedCox_monotone ..)).comp
        (fifoMax_mono _)
      handed_after := fun b => by
        have h1 : captureAt θ ω dep ((b + 1) * dep.devBlockSize none - 1)
            ≤ capturePrePause θ ω dep b := by
          unfold capturePrePause
          refine le_trans ?_ (le_fifoMax _ b)
          exact le_add_of_nonneg_right (devCbJitter_nonneg θ ω dep none b _)
        exact h1.trans (le_handledAt (switchedCox_tame ..) (switchedCox_monotone ..) _)
      reported := fun b =>
        let t0 := captureAt θ ω dep (b * dep.devBlockSize none)
        let q := capturePrePause θ ω dep b
        hostReading θ ω dep.sender t0 + devTotalReportErr θ ω dep none b t0 q
      kept := fun b => by
        classical
        exact decide (handledAt (hostPaused θ ω dep.sender) (capturePrePause θ ω dep b)
          < captureAt θ ω dep ((b + dep.captureBuffer) * dep.devBlockSize none)) }
  speaker r :=
    { out := outAt θ ω dep r
      out_strictMono := outAt_strictMono θ ω hreg dep r
      first := fun b => b * dep.devBlockSize (some (dep.device r))
      first_zero := zero_mul _
      first_strictMono := fun _ _ hab =>
        mul_lt_mul_of_pos_right hab (dep.devBlockSize_pos (some (dep.device r)))
      asked := fun b => handledAt (hostPaused θ ω (dep.host r)) (speakerPrePause θ ω dep r b)
      asked_mono := (handledAt_mono (switchedCox_tame ..) (switchedCox_monotone ..)).comp
        (fifoMax_mono _)
      reported := fun b =>
        let t0 := outAt θ ω dep r (b * dep.devBlockSize (some (dep.device r)))
        let q := speakerPrePause θ ω dep r b
        hostReading θ ω (dep.host r) t0
          + devTotalReportErr θ ω dep (some (dep.device r)) b t0 q }
  network :=
    { deliver := delivery θ ω dep
      reach := reaches θ ω dep
      reach_mem := fun i j s q a ha => by
        unfold delivery at ha
        by_cases hl : lost θ ω dep i j s q
        · simp [hl] at ha
        · simp only [hl, ↓reduceIte, Option.some.injEq] at ha
          rw [← ha]
          exact ⟨s_lt_reaches θ ω dep i j s q, reaches_le_observed θ ω dep i j s q⟩ }
  target n := targetLatencyAt θ (captureAt θ ω dep n)

end PathSample

/-! ## Top-level unified model law, comparison class, and optimality -/

/-- **The concrete `World H R` built from raw outcome `(θ, ω)` of `UnifiedWorld`.** -/
def Sample.buildWorld [DecidableEq H] (θ : HyperSpace H R) (ω : DynSpace H R)
    (dep : Deployment H R) : World H R :=
  PathSample.buildWorld (extractHyper θ) (extractDyn ω) (extractRegular θ ω) dep

/-- **The unified world map** for deployment `dep : Deployment H R`. -/
def unifiedWorld [DecidableEq H] (dep : Deployment H R) (p : UnifiedSpace H R) : World H R :=
  Sample.buildWorld p.1 p.2 dep

/-- **The compared class of coded solutions under `UnifiedWorld`** for deployment `dep`:
measurable cost and accrued cost on `UnifiedSpace H R`, speed bound `u`, network budget
`(dep.messages, dep.frames)`, and direct audio-frame/symbol delivery on sender-incident links
(with unrestricted peer-to-peer timing and control messages). -/
structure UnifiedCompared [DecidableEq H] (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) (Msg : Type) (τ : CodedSolution H R Msg) : Prop where
  measurableCost : Measurable fun p : UnifiedSpace H R => τ.cost (unifiedWorld dep p) lookahead c
  measurableAccrued : ∀ T : Time,
    Measurable fun p : UnifiedSpace H R =>
      (unifiedWorld dep p).accruedCost (τ.plays (unifiedWorld dep p) lookahead) c T
  withinStep : ∀ᵐ p ∂unifiedMeasure, τ.WithinStep (unifiedWorld dep p) lookahead u
  withinBudget : ∀ᵐ p ∂unifiedMeasure,
    τ.WithinBudget (unifiedWorld dep p) lookahead dep.messages dep.frames
  carriesFrames : τ.CarriesFramesOn fun h dst => h = dep.sender ∨ dst = dep.sender

/-- **Single-model Bayes optimality under `UnifiedWorld`:** solution `σ` belongs to
`UnifiedCompared` and its average expected cost exceeds the least expected cost of no compared
coded solution `τ` by more than `ε`. -/
def UnifiedOptimalWithin [DecidableEq H] (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) (ε : ℝ≥0∞) {Msg : Type} (σ : CodedSolution H R Msg) : Prop :=
  UnifiedCompared dep lookahead c u Msg σ ∧
    ∀ (Msg' : Type) (τ : CodedSolution H R Msg'), UnifiedCompared dep lookahead c u Msg' τ →
      σ.avgExpectedCost unifiedMeasure (unifiedWorld dep) lookahead c
        ≤ τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) lookahead c + ε

/-- **Per-hyperparameter conditional optimality under `UnifiedWorld`:** for almost every
hyperparameter/switching/GP draw `θ` (or on any measurable deployment-regime slice `S`), `σ`
achieves conditional expected cost within `ε θ` of every compared coded solution `τ` under the
conditional dynamic measure `dynMeasure` (preventing solutions from sacrificing low-mass regimes
such as quiet wired LANs). -/
def UnifiedConditionalOptimalWithin [DecidableEq H] (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u : ℝ) (S : Set (HyperSpace H R)) (ε : HyperSpace H R → ℝ≥0∞)
    {Msg : Type} (σ : CodedSolution H R Msg) : Prop :=
  UnifiedCompared dep lookahead c u Msg σ ∧
    ∀ (Msg' : Type) (τ : CodedSolution H R Msg'), UnifiedCompared dep lookahead c u Msg' τ →
      ∀ᵐ θ ∂hyperMeasure, θ ∈ S →
        σ.avgExpectedCost dynMeasure (fun ω => Sample.buildWorld θ ω dep) lookahead c
          ≤ τ.leastExpectedCost dynMeasure (fun ω => Sample.buildWorld θ ω dep) lookahead c + ε θ

/-- **Exact Fubini disintegration of expected cost on `UnifiedWorld`:** integrates the conditional
expected cost over `dynMeasure` against the hierarchical hyperprior/switching/GP measure
`hyperMeasure`. -/
theorem unified_expectedCost_eq_lintegral [DecidableEq H] (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) {Msg : Type} (τ : CodedSolution H R Msg)
    (hm : Measurable fun p : UnifiedSpace H R => τ.cost (unifiedWorld dep p) lookahead c) :
    τ.expectedCost unifiedMeasure (unifiedWorld dep) lookahead c
      = ∫⁻ θ, τ.expectedCost dynMeasure (fun ω => Sample.buildWorld θ ω dep) lookahead c
          ∂hyperMeasure := by
  unfold CodedSolution.expectedCost unifiedMeasure unifiedWorld
  exact MeasureTheory.lintegral_prod _ hm.aemeasurable

/-- **Exact Fubini disintegration of accrued cost at horizon `T` on `UnifiedWorld`.** -/
theorem unified_accrued_eq_lintegral [DecidableEq H] (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (T : Time) {Msg : Type} (τ : CodedSolution H R Msg)
    (hm : Measurable fun p : UnifiedSpace H R =>
      (unifiedWorld dep p).accruedCost (τ.plays (unifiedWorld dep p) lookahead) c T) :
    ∫⁻ p, (unifiedWorld dep p).accruedCost (τ.plays (unifiedWorld dep p) lookahead) c T
        ∂unifiedMeasure
      = ∫⁻ θ, (∫⁻ ω, (Sample.buildWorld θ ω dep).accruedCost
          (τ.plays (Sample.buildWorld θ ω dep) lookahead) c T ∂dynMeasure) ∂hyperMeasure := by
  unfold unifiedMeasure unifiedWorld
  exact MeasureTheory.lintegral_prod _ hm.aemeasurable

/-- **Disintegration lower bound for `expectedCost` on `UnifiedWorld`:** if `floor θ` bounds
`τ.expectedCost` conditionally under `dynMeasure` for a.e. `θ : HyperSpace H R`, then
`∫⁻ θ, floor θ ∂hyperMeasure` bounds `τ.expectedCost` on `UnifiedWorld`. -/
theorem unified_lintegral_le_expectedCost [DecidableEq H] (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) {Msg : Type} (τ : CodedSolution H R Msg)
    (hm : Measurable fun p : UnifiedSpace H R => τ.cost (unifiedWorld dep p) lookahead c)
    {floor : HyperSpace H R → ℝ≥0∞}
    (hfl : ∀ᵐ θ ∂hyperMeasure,
      floor θ ≤ τ.expectedCost dynMeasure (fun ω => Sample.buildWorld θ ω dep) lookahead c) :
    ∫⁻ θ, floor θ ∂hyperMeasure
      ≤ τ.expectedCost unifiedMeasure (unifiedWorld dep) lookahead c := by
  rw [unified_expectedCost_eq_lintegral dep lookahead c τ hm]
  exact lintegral_mono_ae hfl

/-- **Disintegration lower bound for `leastExpectedCost` on `UnifiedWorld`:** given bounded
measurable horizon observables `obs n` pathwise bounded by `accruedCost (T n) / T n + e n`
(with `limsup e = 0`), if `floor θ` bounds `liminf_n ∫⁻ ω, obs n (θ, ω) ∂dynMeasure` for a.e.
`θ : HyperSpace H R`, then `∫⁻ θ, floor θ ∂hyperMeasure` bounds BOTH `expectedCost` and
`avgExpectedCost` (`leastExpectedCost`) on `UnifiedWorld`. -/
theorem unified_lintegral_le_leastExpectedCost [DecidableEq H] (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) {Msg : Type} (τ : CodedSolution H R Msg)
    {T : ℕ → ℝ} (hT : Tendsto T atTop atTop)
    {obs : ℕ → UnifiedSpace H R → ℝ≥0∞} (hmobs : ∀ n, Measurable (obs n))
    {M : ℝ≥0∞} (hM : M ≠ ⊤) (hbdd : ∀ n p, obs n p ≤ M)
    {e : ℕ → ℝ≥0∞} (he : limsup e atTop = 0)
    (hpath : ∀ᵐ p ∂unifiedMeasure, ∀ n,
      obs n p ≤ (unifiedWorld dep p).accruedCost (τ.plays (unifiedWorld dep p) lookahead) c (T n)
        / ENNReal.ofReal (T n) + e n)
    {floor : HyperSpace H R → ℝ≥0∞}
    (hfl : ∀ᵐ θ ∂hyperMeasure,
      floor θ ≤ liminf (fun n => ∫⁻ ω, obs n (θ, ω) ∂dynMeasure) atTop) :
    ∫⁻ θ, floor θ ∂hyperMeasure
      ≤ τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) lookahead c := by
  have h1 : ∫⁻ θ, floor θ ∂hyperMeasure
      ≤ liminf (fun n => ∫⁻ θ, (∫⁻ ω, obs n (θ, ω) ∂dynMeasure) ∂hyperMeasure) atTop :=
    (lintegral_mono_ae hfl).trans
      (lintegral_liminf_le fun n => Measurable.lintegral_prod_right (hmobs n))
  have h2 : (fun n => ∫⁻ θ, (∫⁻ ω, obs n (θ, ω) ∂dynMeasure) ∂hyperMeasure)
      = fun n => ∫⁻ p, obs n p ∂unifiedMeasure :=
    funext fun n => (MeasureTheory.lintegral_prod _ (hmobs n).aemeasurable).symm
  rw [h2] at h1
  have h3 : liminf (fun n => ∫⁻ p, obs n p ∂unifiedMeasure) atTop
      ≤ limsup (fun n => ∫⁻ p, obs n p ∂unifiedMeasure) atTop :=
    liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)
  have h4 := τ.limsup_lintegral_le_leastExpectedCost (P := unifiedMeasure)
    (world := unifiedWorld dep) (lookahead := lookahead) (c := c) hT hM hbdd hpath
  rw [he, add_zero] at h4
  exact h1.trans (h3.trans h4)

end Unisono.Spec.UnifiedWorld
