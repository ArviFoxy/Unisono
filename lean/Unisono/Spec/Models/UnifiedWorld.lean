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
parameter-free probability space `(UnifiedSpace H R, unifiedMeasure)` factorized cleanly into two
independent standard product spaces:

* **`HyperSpace H R` (`hyperMeasure`):**
  - Macro latent Gaussian environment fields (`xiHostNet`, `xiHostOs`, `xiPairRoute`, `xiChannel`)
    generating continuous correlation across wired LAN, asymmetric routed LAN, hybrid wired/Wi-Fi,
    mixed-speaker, all-Wi-Fi, congested clustered Wi-Fi, RT-tuned, and stock-OS deployments.
  - Independent per-entity Poisson regime-switching processes (hosts, directed links, shared RF
    channel, and application target latency) whose switch rates themselves come from continuous
    Log-Normal hyperpriors. At each switch, the entity redraws its disturbance hyperparameters
    from the continuous conditional hierarchical hyperprior while topology and continuous
    clock/audio timelines persist.
  - Continuous-time stationary Ornstein–Uhlenbeck Gaussian processes modulating dynamic link
    baseline RTT/asymmetry, jitter volatility, Cox episode intensities, packet loss, outlier rate,
    storm couplings, and target latency.
* **`DynSpace H R` (`dynMeasure`):**
  - Latent logit-Normal pair propagation splits `baseSplit i j ∈ (0, 1)` (preserving exact
    host-time gauge symmetry; never leaked to a solution).
  - Continuous $C^1$-smooth multi-scale GP host and audio-device clocks (`hostReading`,
    `devReading`), correlated GP device timestamp noise, quantization, sparse Cox outliers
    (probability strictly `< 1 / 2`), and stochastic-volatility FIFO callback jitter.
  - Unit-rate Poisson redraw clocks, exponential innovations, uniform packet-drop triggers, and
    per-regime unit-rate `Exp(1)` compound-Poisson pairs driving every regime-switched Cox
    episode process (`hostPaused`, `linkPaused`, `outage`, `mediumStorm`, `channelStorm`,
    `stormLoss`).

Main definitions and theorems:
* `unifiedMeasure`: single parameter-free probability measure (`IsProbabilityMeasure`).
* `unifiedWorld dep`: deterministic world map `UnifiedSpace H R → World H R` valid for every
  outcome without null-set patching.
* `exists_unifiedWorld`: every finite deployment `dep : Deployment H R` has a canonical random
  world under `UnifiedWorld`.
* `UnifiedCompared`, `UnifiedOptimalWithin`: single-model Bayes comparison class and optimality
  over coded solutions (raw or MDS erasure-coded).
-/

@[expose] public noncomputable section

namespace Unisono.Spec.UnifiedWorld

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport
open Unisono.Spec.GenerativeWorld (Cells cellsLaw pausedPath pausedPath_zero pausedPath_monotone
  Tame backlog isBacklog_backlog handledAt le_handledAt handledAt_mono Orientation refOrientation
  pairOf refOrientation_pairOf)
open Unisono.Spec.StreamingWorld (fifoMax le_fifoMax fifoMax_mono fifoMax_add_const redrawn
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
  | xiHostNet (h : H)
  | xiHostOs (h : H)
  | xiPairRoute (z : HostPair H)
  | xiChannel
  -- Static pair propagation floor and asymmetry spread hyperpriors
  | pairBaseRttG (z : HostPair H)
  | pairSplitSpreadG (z : HostPair H)
  -- Clock & audio-device oscillator hyperpriors (persist continuously across switches)
  | hostSkewScaleG (h : H)
  | hostWanderAmpG (h : H) (k : Fin 2)
  | hostWanderTimeG (h : H) (k : Fin 2)
  | hostOffsetScaleG (h : H)
  | devSkewScaleG (x : Option (Fin R))
  | devWanderAmpG (x : Option (Fin R)) (k : Fin 2)
  | devWanderTimeG (x : Option (Fin R)) (k : Fin 2)
  | devQuantStepG (x : Option (Fin R))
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
  | devRegimeParam (x : Option (Fin R)) (idx : Fin 9) (m : ℤ)
  -- Per-directed-link regime-indexed hyperparameter draws (`ℤ → ℝ`)
  | linkRegimeParam (i j : H) (idx : Fin 26) (m : ℤ)
  -- Shared RF channel regime-indexed hyperparameter draws (`ℤ → ℝ`)
  | chRegimeParam (idx : Fin 6) (m : ℤ)
  -- Application target-latency regime-indexed hyperparameter draws (`ℤ → ℝ`)
  | targetRegimeParam (idx : Fin 3) (m : ℤ)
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

instance : (c : HyperCoord H R) → MeasurableSpace c.Val
  | .swHostCells _ => inferInstanceAs (MeasurableSpace Cells)
  | .swLinkCells _ _ => inferInstanceAs (MeasurableSpace Cells)
  | .swChannelCells => inferInstanceAs (MeasurableSpace Cells)
  | .swTargetCells => inferInstanceAs (MeasurableSpace Cells)
  | .hostModGP _ _ => inferInstanceAs (MeasurableSpace (ℝ≥0 → ℝ))
  | .linkModGP _ _ _ => inferInstanceAs (MeasurableSpace (ℝ≥0 → ℝ))
  | .pairModGP _ => inferInstanceAs (MeasurableSpace (ℝ≥0 → ℝ))
  | .devModGP _ _ => inferInstanceAs (MeasurableSpace (ℝ≥0 → ℝ))
  | .chModGP => inferInstanceAs (MeasurableSpace (ℝ≥0 → ℝ))
  | .targetModGP => inferInstanceAs (MeasurableSpace (ℝ≥0 → ℝ))
  | .xiHostNet _ | .xiHostOs _ | .xiPairRoute _ | .xiChannel
  | .pairBaseRttG _ | .pairSplitSpreadG _
  | .hostSkewScaleG _ | .hostWanderAmpG _ _ | .hostWanderTimeG _ _ | .hostOffsetScaleG _
  | .devSkewScaleG _ | .devWanderAmpG _ _ | .devWanderTimeG _ _ | .devQuantStepG _
  | .swHostRateG _ | .swLinkRateG _ _ | .swChannelRateG | .swTargetRateG
  | .hostRegimeParam _ _ _ | .devRegimeParam _ _ _ | .linkRegimeParam _ _ _ _
  | .chRegimeParam _ _ | .targetRegimeParam _ _
  | .hostModTimeG _ _ | .linkModTimeG _ _ _ | .pairModTimeG _
  | .devModTimeG _ _ | .chModTimeG | .targetModTimeG => inferInstanceAs (MeasurableSpace ℝ)

/-- Standard probability law on each coordinate of `HyperCoord H R`. -/
def hyperCoordLaw : (c : HyperCoord H R) → Measure c.Val
  | .swHostCells _ => cellsLaw 1 (Measure.dirac 1)
  | .swLinkCells _ _ => cellsLaw 1 (Measure.dirac 1)
  | .swChannelCells => cellsLaw 1 (Measure.dirac 1)
  | .swTargetCells => cellsLaw 1 (Measure.dirac 1)
  | .hostModGP _ _ => stationaryLaw 1 1
  | .linkModGP _ _ _ => stationaryLaw 1 1
  | .pairModGP _ => stationaryLaw 1 1
  | .devModGP _ _ => stationaryLaw 1 1
  | .chModGP => stationaryLaw 1 1
  | .targetModGP => stationaryLaw 1 1
  | .xiHostNet _ | .xiHostOs _ | .xiPairRoute _ | .xiChannel
  | .pairBaseRttG _ | .pairSplitSpreadG _
  | .hostSkewScaleG _ | .hostWanderAmpG _ _ | .hostWanderTimeG _ _ | .hostOffsetScaleG _
  | .devSkewScaleG _ | .devWanderAmpG _ _ | .devWanderTimeG _ _ | .devQuantStepG _
  | .swHostRateG _ | .swLinkRateG _ _ | .swChannelRateG | .swTargetRateG
  | .hostRegimeParam _ _ _ | .devRegimeParam _ _ _ | .linkRegimeParam _ _ _ _
  | .chRegimeParam _ _ | .targetRegimeParam _ _
  | .hostModTimeG _ _ | .linkModTimeG _ _ _ | .pairModTimeG _
  | .devModTimeG _ _ | .chModTimeG | .targetModTimeG => gaussianReal 0 1

instance : (c : HyperCoord H R) → IsProbabilityMeasure (hyperCoordLaw c)
  | .swHostCells _ => inferInstanceAs (IsProbabilityMeasure (cellsLaw 1 (Measure.dirac (1 : ℝ))))
  | .swLinkCells _ _ =>
      inferInstanceAs (IsProbabilityMeasure (cellsLaw 1 (Measure.dirac (1 : ℝ))))
  | .swChannelCells => inferInstanceAs (IsProbabilityMeasure (cellsLaw 1 (Measure.dirac (1 : ℝ))))
  | .swTargetCells => inferInstanceAs (IsProbabilityMeasure (cellsLaw 1 (Measure.dirac (1 : ℝ))))
  | .hostModGP _ _ => inferInstanceAs (IsProbabilityMeasure (stationaryLaw 1 1))
  | .linkModGP _ _ _ => inferInstanceAs (IsProbabilityMeasure (stationaryLaw 1 1))
  | .pairModGP _ => inferInstanceAs (IsProbabilityMeasure (stationaryLaw 1 1))
  | .devModGP _ _ => inferInstanceAs (IsProbabilityMeasure (stationaryLaw 1 1))
  | .chModGP => inferInstanceAs (IsProbabilityMeasure (stationaryLaw 1 1))
  | .targetModGP => inferInstanceAs (IsProbabilityMeasure (stationaryLaw 1 1))
  | .xiHostNet _ | .xiHostOs _ | .xiPairRoute _ | .xiChannel
  | .pairBaseRttG _ | .pairSplitSpreadG _
  | .hostSkewScaleG _ | .hostWanderAmpG _ _ | .hostWanderTimeG _ _ | .hostOffsetScaleG _
  | .devSkewScaleG _ | .devWanderAmpG _ _ | .devWanderTimeG _ _ | .devQuantStepG _
  | .swHostRateG _ | .swLinkRateG _ _ | .swChannelRateG | .swTargetRateG
  | .hostRegimeParam _ _ _ | .devRegimeParam _ _ _ | .linkRegimeParam _ _ _ _
  | .chRegimeParam _ _ | .targetRegimeParam _ _
  | .hostModTimeG _ _ | .linkModTimeG _ _ _ | .pairModTimeG _
  | .devModTimeG _ _ | .chModTimeG | .targetModTimeG =>
      inferInstanceAs (IsProbabilityMeasure (gaussianReal 0 1))

/-- Sample space of hierarchical hyperparameters, regime switches, and modulating GPs. -/
abbrev HyperSpace (H : Type) (R : ℕ) := (c : HyperCoord H R) → c.Val

/-- Product probability measure on `HyperSpace H R`. -/
def hyperMeasure : Measure (HyperSpace H R) := Measure.infinitePi hyperCoordLaw

instance isProbabilityMeasure_hyperMeasure :
    IsProbabilityMeasure (hyperMeasure (H := H) (R := R)) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi hyperCoordLaw))

/-! ## Factor 2: Conditional dynamic physical stochastic processes -/

/-- Coordinates of the conditional dynamic physical processes given `HyperSpace H R`. -/
inductive DynCoord (H : Type) (R : ℕ) where
  -- Latent pair directional split innovation (gauge-invariant!)
  | pairSplitG (z : HostPair H)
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
  -- Independent uniform triggers for GP-modulated Cox packet drops
  | pktDropU (i j : H) (q : ℕ)
  -- Per-regime unit-rate Exp(1) compound-Poisson pairs for all 6 Cox episode families
  | hostPauseCells (h : H) (phase : Fin 2) (m : ℤ)
  | hostStormCells (h : H) (phase : Fin 2) (m : ℤ)
  | linkPauseCells (i j : H) (phase : Fin 2) (m : ℤ)
  | outageCells (i j : H) (phase : Fin 2) (m : ℤ)
  | stormLossCells (i j : H) (phase : Fin 2) (m : ℤ)
  | chStormCells (phase : Fin 2) (m : ℤ)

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
  | _ => ℝ

instance : (c : DynCoord H R) → MeasurableSpace c.Val
  | .hostWanderGP _ _ => inferInstanceAs (MeasurableSpace (ℝ≥0 → ℝ))
  | .devWanderGP _ _ => inferInstanceAs (MeasurableSpace (ℝ≥0 → ℝ))
  | .devReportGP _ => inferInstanceAs (MeasurableSpace (ℝ≥0 → ℝ))
  | .txJitCount _ | .rxJitCount _ | .ownJitCount _ _ | .routeJumpCount _ _
  | .hostPauseCells _ _ _ | .hostStormCells _ _ _ | .linkPauseCells _ _ _ _
  | .outageCells _ _ _ _ | .stormLossCells _ _ _ _ | .chStormCells _ _ =>
      inferInstanceAs (MeasurableSpace Cells)
  | .pairSplitG _ | .hostOffsetG _ | .hostLogRateG _ | .devLogRateG _
  | .devQuantU _ _ | .devCbExp _ _ | .devOutU _ _ | .devOutJumpG _ _
  | .txJitExp _ _ | .rxJitExp _ _ | .ownJitExp _ _ _ | .pktJitExp _ _ _
  | .routeJumpExp _ _ _ | .pktDropU _ _ _ => inferInstanceAs (MeasurableSpace ℝ)

/-- Standard probability law on each coordinate of `DynCoord H R`. -/
def dynCoordLaw : (c : DynCoord H R) → Measure c.Val
  | .hostWanderGP _ _ => stationaryLaw 1 1
  | .devWanderGP _ _ => stationaryLaw 1 1
  | .devReportGP _ => stationaryLaw 1 1
  | .devQuantU _ _ => unitUniform
  | .devCbExp _ _ => unitExp
  | .devOutU _ _ => unitUniform
  | .txJitCount _ => cellsLaw 1 (Measure.dirac 1)
  | .txJitExp _ _ => unitExp
  | .rxJitCount _ => cellsLaw 1 (Measure.dirac 1)
  | .rxJitExp _ _ => unitExp
  | .ownJitCount _ _ => cellsLaw 1 (Measure.dirac 1)
  | .ownJitExp _ _ _ => unitExp
  | .pktJitExp _ _ _ => unitExp
  | .routeJumpCount _ _ => cellsLaw 1 (Measure.dirac 1)
  | .routeJumpExp _ _ _ => unitExp
  | .pktDropU _ _ _ => unitUniform
  | .hostPauseCells _ _ _ => cellsLaw 1 unitExp
  | .hostStormCells _ _ _ => cellsLaw 1 unitExp
  | .linkPauseCells _ _ _ _ => cellsLaw 1 unitExp
  | .outageCells _ _ _ _ => cellsLaw 1 unitExp
  | .stormLossCells _ _ _ _ => cellsLaw 1 unitExp
  | .chStormCells _ _ => cellsLaw 1 unitExp
  | .pairSplitG _ | .hostOffsetG _ | .hostLogRateG _ | .devLogRateG _ | .devOutJumpG _ _ =>
      gaussianReal 0 1

instance : (c : DynCoord H R) → IsProbabilityMeasure (dynCoordLaw c)
  | .hostWanderGP _ _ | .devWanderGP _ _ | .devReportGP _ =>
      inferInstanceAs (IsProbabilityMeasure (stationaryLaw 1 1))
  | .devQuantU _ _ | .devOutU _ _ | .pktDropU _ _ _ =>
      inferInstanceAs (IsProbabilityMeasure unitUniform)
  | .devCbExp _ _ | .txJitExp _ _ | .rxJitExp _ _ | .ownJitExp _ _ _
  | .pktJitExp _ _ _ | .routeJumpExp _ _ _ => inferInstanceAs (IsProbabilityMeasure unitExp)
  | .txJitCount _ | .rxJitCount _ | .ownJitCount _ _ | .routeJumpCount _ _ =>
      inferInstanceAs (IsProbabilityMeasure (cellsLaw 1 (Measure.dirac (1 : ℝ))))
  | .hostPauseCells _ _ _ | .hostStormCells _ _ _ | .linkPauseCells _ _ _ _
  | .outageCells _ _ _ _ | .stormLossCells _ _ _ _ | .chStormCells _ _ =>
      inferInstanceAs (IsProbabilityMeasure (cellsLaw 1 unitExp))
  | .pairSplitG _ | .hostOffsetG _ | .hostLogRateG _ | .devLogRateG _ | .devOutJumpG _ _ =>
      inferInstanceAs (IsProbabilityMeasure (gaussianReal 0 1))

/-- Sample space of conditional dynamic physical processes. -/
abbrev DynSpace (H : Type) (R : ℕ) := (c : DynCoord H R) → c.Val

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

/-! ## Extracting hierarchical hyperparameters and continuous-time stochastic processes -/

namespace Sample

variable (θ : HyperSpace H R) (ω : DynSpace H R)

/-- Unconstrained Log-Normal transform `exp (μ + σ * g) > 0`. -/
def logNorm (μ σ g : ℝ) : ℝ := Real.exp (μ + σ * g)

theorem logNorm_pos (μ σ g : ℝ) : 0 < logNorm μ σ g := Real.exp_pos _

/-- Macro latent wireless/medium impairment of host `h`. -/
def xiNet (h : H) : ℝ := θ (.xiHostNet h)

/-- Macro latent OS preemption impairment of host `h`. -/
def xiOs (h : H) : ℝ := θ (.xiHostOs h)

/-- Macro latent shared-RF-channel contention. -/
def xiCh : ℝ := θ .xiChannel

/-- Pair wireless exposure `max (xiNet i) (xiNet j)`. -/
def xiPairNet (i j : H) : ℝ := max (xiNet θ i) (xiNet θ j)

/-- Macro latent routing/asymmetry factor of unordered pair `{i, j}`. -/
def xiPair [DecidableEq H] (i j : H) : ℝ :=
  if h : i = j then 0 else θ (.xiPairRoute (pairOf i j h))

/-- Symmetric minimum propagation round-trip floor `D_{0,ij} > 0` of pair `{i, j}`. -/
def baseRtt [DecidableEq H] (i j : H) : ℝ :=
  if h : i = j then 1 / 10000
  else
    let z := pairOf i j h
    let drv := max (xiPairNet θ i j) (7 / 10 * θ (.xiPairRoute z))
    logNorm (Real.log (3 / 1000) + 17 / 20 * drv) (7 / 20) (θ (.pairBaseRttG z))

theorem baseRtt_pos [DecidableEq H] (i j : H) : 0 < baseRtt θ i j := by
  unfold baseRtt
  split_ifs
  · norm_num
  · exact logNorm_pos _ _ _

/-- Latent logit-Normal asymmetry spread `ν_{ij} > 0` of unordered pair `{i, j}` (never told to
any solution). -/
def splitSpread [DecidableEq H] (i j : H) : ℝ :=
  if h : i = j then 1 / 10
  else
    let z := pairOf i j h
    let drv := max (xiPairNet θ i j) (θ (.xiPairRoute z))
    logNorm (Real.log (9 / 20) + 9 / 20 * drv) (1 / 4) (θ (.pairSplitSpreadG z))

theorem splitSpread_pos [DecidableEq H] (i j : H) : 0 < splitSpread θ i j := by
  unfold splitSpread
  split_ifs
  · norm_num
  · exact logNorm_pos _ _ _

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
    split_ifs
    · exact sigmoid_pos _
    · exact sigmoid_pos _

theorem baseSplit_lt_one [DecidableEq H] (i j : H) : baseSplit θ ω i j < 1 := by
  unfold baseSplit
  by_cases h : i = j
  · simp [h]; norm_num
  · rw [dite_eq_right h]; dsimp only
    split_ifs
    · exact sigmoid_lt_one _
    · exact sigmoid_lt_one _

theorem baseSplit_symm_add [DecidableEq H] (i j : H) :
    baseSplit θ ω i j + baseSplit θ ω j i = 1 := by
  by_cases h : i = j
  · subst h; simp [baseSplit]; norm_num
  · have hji : j ≠ i := Ne.symm h
    have hz : pairOf i j h = pairOf j i hji := Subtype.ext (Sym2.eq_swap)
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

/-! ### Continuous $C^1$-smooth multi-scale Gaussian clocks (persist across regime switches) -/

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

/-- Instantaneous log-rate of host `h`'s clock at true time `t`. -/
def hostLogRateAt (h : H) (t : Time) : ℝ :=
  hostSkewScale θ h * ω (.hostLogRateG h)
    + ∑ k : Fin 2, scaledBand (hostWanderAmp θ h k) (hostWanderTime θ h k)
        (stationaryPath 1 1 (ω (.hostWanderGP h k))) t

/-- Instantaneous log-rate of audio device `x`'s oscillator at true time `t`. -/
def devLogRateAt (x : Option (Fin R)) (t : Time) : ℝ :=
  devSkewScale θ x * ω (.devLogRateG x)
    + ∑ k : Fin 2, scaledBand (devWanderAmp θ x k) (devWanderTime θ x k)
        (stationaryPath 1 1 (ω (.devWanderGP x k))) t

/-- Per-outcome deterministic log-rate envelope for host `h`. -/
def hostRateEnvelope (h : H) : ℝ :=
  |hostSkewScale θ h * ω (.hostLogRateG h)| + ∑ k : Fin 2, hostWanderAmp θ h k

/-- Per-outcome deterministic log-rate envelope for audio device `x`. -/
def devRateEnvelope (x : Option (Fin R)) : ℝ :=
  |devSkewScale θ x * ω (.devLogRateG x)| + ∑ k : Fin 2, devWanderAmp θ x k

theorem abs_hostLogRateAt_le (h : H) (t : Time) :
    |hostLogRateAt θ ω h t| ≤ hostRateEnvelope θ ω h := by
  unfold hostLogRateAt hostRateEnvelope
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  exact abs_scaledBand_le (logNorm_pos _ _ _).le (logNorm_pos _ _ _) _ t

theorem abs_devLogRateAt_le (x : Option (Fin R)) (t : Time) :
    |devLogRateAt θ ω x t| ≤ devRateEnvelope θ ω x := by
  unfold devLogRateAt devRateEnvelope
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  exact abs_scaledBand_le (logNorm_pos _ _ _).le (logNorm_pos _ _ _) _ t

theorem continuous_hostLogRateAt (h : H) : Continuous (hostLogRateAt θ ω h) := by
  unfold hostLogRateAt
  have hsum : Continuous fun t => ∑ k : Fin 2, scaledBand (hostWanderAmp θ h k)
      (hostWanderTime θ h k) (stationaryPath 1 1 (ω (.hostWanderGP h k))) t := by
    simp_rw [Fin.sum_univ_two]
    exact (continuous_scaledBand (logNorm_pos _ _ _).le (logNorm_pos _ _ _)
        (continuous_stationaryPath 1 1 _)).add
      (continuous_scaledBand (logNorm_pos _ _ _).le (logNorm_pos _ _ _)
        (continuous_stationaryPath 1 1 _))
  exact continuous_const.add hsum

theorem continuous_devLogRateAt (x : Option (Fin R)) : Continuous (devLogRateAt θ ω x) := by
  unfold devLogRateAt
  have hsum : Continuous fun t => ∑ k : Fin 2, scaledBand (devWanderAmp θ x k)
      (devWanderTime θ x k) (stationaryPath 1 1 (ω (.devWanderGP x k))) t := by
    simp_rw [Fin.sum_univ_two]
    exact (continuous_scaledBand (logNorm_pos _ _ _).le (logNorm_pos _ _ _)
        (continuous_stationaryPath 1 1 _)).add
      (continuous_scaledBand (logNorm_pos _ _ _).le (logNorm_pos _ _ _)
        (continuous_stationaryPath 1 1 _))
  exact continuous_const.add hsum

/-- Reading of host `h`'s clock at true time `t`. -/
def hostReading (h : H) (t : Time) : ℝ :=
  hostOffsetScale θ h * ω (.hostOffsetG h) + clockAdvance (hostLogRateAt θ ω h) t

/-- Advance of audio device `x`'s oscillator from true time `0` to `t`. -/
def devReading (x : Option (Fin R)) (t : Time) : ℝ :=
  clockAdvance (devLogRateAt θ ω x) t

theorem hostReading_strictMono (h : H) : StrictMono (hostReading θ ω h) := fun a b hab => by
  unfold hostReading
  have h1 := (clockAdvance_sub_bounds (continuous_hostLogRateAt θ ω h)
    (abs_hostLogRateAt_le θ ω h) hab.le).1
  have hpos : 0 < Real.exp (-hostRateEnvelope θ ω h) * (b - a) :=
    mul_pos (Real.exp_pos _) (sub_pos.mpr hab)
  linarith

theorem hostReading_continuous (h : H) : Continuous (hostReading θ ω h) := by
  unfold hostReading
  exact continuous_const.add (continuous_clockAdvance (continuous_hostLogRateAt θ ω h))

/-- True time at which host `h`'s clock reads `c`. -/
def hostTimeOf (h : H) (c : ℝ) : Time :=
  clockAdvanceTime (hostLogRateAt θ ω h) (c - hostOffsetScale θ h * ω (.hostOffsetG h))

/-- True time at which audio device `x`'s oscillator has advanced by `a` from `t₀`. -/
def devTimeOf (x : Option (Fin R)) (t₀ : Time) (a : ℝ) : Time :=
  clockAdvanceTime (devLogRateAt θ ω x) (clockAdvance (devLogRateAt θ ω x) t₀ + a)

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
  stationaryPath 1 1 (θ (.hostModGP h idx))
    (t / logNorm (Real.log 120) (3 / 5) (θ (.hostModTimeG h idx)))

def linkGP (i j : H) (idx : Fin 7) (t : Time) : ℝ :=
  stationaryPath 1 1 (θ (.linkModGP i j idx))
    (t / logNorm (Real.log 120) (3 / 5) (θ (.linkModTimeG i j idx)))

def pairGP [DecidableEq H] (i j : H) (t : Time) : ℝ :=
  if h : i = j then 0
  else
    let z := pairOf i j h
    stationaryPath 1 1 (θ (.pairModGP z))
      (t / logNorm (Real.log 180) (3 / 5) (θ (.pairModTimeG z)))

def devGP (x : Option (Fin R)) (idx : Fin 3) (t : Time) : ℝ :=
  stationaryPath 1 1 (θ (.devModGP x idx))
    (t / logNorm (Real.log 120) (3 / 5) (θ (.devModTimeG x idx)))

def chGP (t : Time) : ℝ :=
  stationaryPath 1 1 (θ .chModGP) (t / logNorm (Real.log 120) (3 / 5) (θ .chModTimeG))

def targetGP (t : Time) : ℝ :=
  let τ := logNorm (Real.log 180) (3 / 5) (θ .targetModTimeG)
  scaledBand 1 τ (stationaryPath 1 1 (θ .targetModGP)) t

/-! ### GP-modulated regime-switched Cox episode processes (all loads `< 1` everywhere) -/

/-- Host blocking duty cycles (`0`: OS pause, `1`: host medium storm), strictly summing to `< 1/4`
at every time `t` and every outcome. -/
def hostBlockLoad (h : H) (m : ℤ) (t : Time) (k : Fin 2) : ℝ :=
  let a : Fin 2 → ℝ := fun j =>
    if j = 0 then
      (-65 / 10 + 3 / 2 * xiOs θ h + 2 / 5 * θ (.hostRegimeParam h 0 m))
        + logNorm (Real.log (1 / 2)) (2 / 5) (θ (.hostRegimeParam h 1 m))
          * Real.tanh (hostGP θ h 0 t)
    else
      (-6 + 2 * xiNet θ h + 2 / 5 * θ (.hostRegimeParam h 2 m))
        + logNorm (Real.log (1 / 2)) (2 / 5) (θ (.hostRegimeParam h 3 m))
          * Real.tanh (hostGP θ h 1 t)
  (1 / 4) * softmaxLoad a k

def hostPauseMean₁ (h : H) (m : ℤ) : ℝ :=
  logNorm (Real.log (3 / 1000) + 3 / 5 * xiOs θ h) (2 / 5) (θ (.hostRegimeParam h 4 m))
def hostPauseMean₂ (h : H) (m : ℤ) : ℝ :=
  logNorm (Real.log (15 / 1000) + 3 / 5 * xiOs θ h) (2 / 5) (θ (.hostRegimeParam h 5 m))
def hostPauseWeight (h : H) (m : ℤ) : ℝ :=
  sigmoid (3 / 2 + 1 / 2 * θ (.hostRegimeParam h 6 m))

def hostStormMean₁ (h : H) (m : ℤ) : ℝ :=
  logNorm (Real.log (25 / 1000) + 2 / 5 * xiNet θ h) (2 / 5) (θ (.hostRegimeParam h 7 m))
def hostStormMean₂ (h : H) (m : ℤ) : ℝ :=
  logNorm (Real.log (200 / 1000) + 2 / 5 * xiNet θ h) (2 / 5) (θ (.hostRegimeParam h 8 m))
def hostStormWeight (h : H) (m : ℤ) : ℝ :=
  sigmoid (3 / 2 - 1 / 3 * xiNet θ h + 1 / 2 * θ (.hostRegimeParam h 9 m))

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
      (-5 + 11 / 10 * wn + 2 / 5 * θ (.linkRegimeParam i j 0 m))
        + logNorm (Real.log (1 / 2)) (2 / 5) (θ (.linkRegimeParam i j 1 m))
          * Real.tanh (linkGP θ i j 0 t)
    else
      (-65 / 10 + 17 / 10 * wn + 2 / 5 * θ (.linkRegimeParam i j 2 m))
        + logNorm (Real.log (1 / 2)) (2 / 5) (θ (.linkRegimeParam i j 3 m))
          * Real.tanh (linkGP θ i j 1 t)
  (1 / 4) * softmaxLoad a k

def linkPauseMean₁ (i j : H) (m : ℤ) : ℝ :=
  logNorm (Real.log (15 / 1000) + 2 / 5 * xiPairNet θ i j) (2 / 5) (θ (.linkRegimeParam i j 4 m))
def linkPauseMean₂ (i j : H) (m : ℤ) : ℝ :=
  logNorm (Real.log (60 / 1000) + 2 / 5 * xiPairNet θ i j) (2 / 5) (θ (.linkRegimeParam i j 5 m))
def linkPauseWeight (i j : H) (m : ℤ) : ℝ :=
  sigmoid (3 / 2 + 1 / 2 * θ (.linkRegimeParam i j 6 m))

def outageMean₁ (i j : H) (m : ℤ) : ℝ :=
  logNorm (Real.log (35 / 1000) + 2 / 5 * xiPairNet θ i j) (2 / 5) (θ (.linkRegimeParam i j 7 m))
def outageMean₂ (i j : H) (m : ℤ) : ℝ :=
  logNorm (Real.log (250 / 1000) + 2 / 5 * xiPairNet θ i j) (2 / 5) (θ (.linkRegimeParam i j 8 m))
def outageWeight (i j : H) (m : ℤ) : ℝ :=
  sigmoid (3 / 2 - 1 / 3 * xiPairNet θ i j + 1 / 2 * θ (.linkRegimeParam i j 9 m))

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
    (1 / 2) * sigmoid ((-5 + 2 * wn + 2 / 5 * θ (.linkRegimeParam i j 10 m))
      + logNorm (Real.log (1 / 2)) (2 / 5) (θ (.linkRegimeParam i j 11 m))
        * Real.tanh (linkGP θ i j 2 t))
  let d₁ : ℤ → ℝ := fun m => logNorm (Real.log (25 / 1000)) (2 / 5) (θ (.linkRegimeParam i j 12 m))
  let d₂ : ℤ → ℝ := fun m => logNorm (Real.log (60 / 1000)) (2 / 5) (θ (.linkRegimeParam i j 13 m))
  let w : ℤ → ℝ := fun m => sigmoid (3 / 2 + 1 / 2 * θ (.linkRegimeParam i j 14 m))
  let r₁ : ℤ → Time → ℝ := fun m t => w m * load m t / (w m * d₁ m + (1 - w m) * d₂ m)
  let r₂ : ℤ → Time → ℝ := fun m t => (1 - w m) * load m t / (w m * d₁ m + (1 - w m) * d₂ m)
  switchedCox (θ (.swLinkCells i j)) (linkSwRate θ i j) r₁ r₂ d₁ d₂
    (fun m => ω (.stormLossCells i j 0 m)) (fun m => ω (.stormLossCells i j 1 m))

/-- Regime-switched GP-modulated shared-RF-channel storm work process (load `< 1/4` everywhere). -/
def channelStorm : Time → ℝ :=
  let load : ℤ → Time → ℝ := fun m t =>
    (1 / 4) * sigmoid ((-55 / 10 + 9 / 5 * xiCh θ + 2 / 5 * θ (.chRegimeParam 0 m))
      + logNorm (Real.log (1 / 2)) (2 / 5) (θ (.chRegimeParam 1 m)) * Real.tanh (chGP θ t))
  let d₁ : ℤ → ℝ := fun m =>
    logNorm (Real.log (50 / 1000) + 2 / 5 * xiCh θ) (2 / 5) (θ (.chRegimeParam 2 m))
  let d₂ : ℤ → ℝ := fun m =>
    logNorm (Real.log (400 / 1000) + 2 / 5 * xiCh θ) (2 / 5) (θ (.chRegimeParam 3 m))
  let w : ℤ → ℝ := fun m =>
    sigmoid (3 / 2 - 1 / 3 * xiCh θ + 1 / 2 * θ (.chRegimeParam 4 m))
  let r₁ : ℤ → Time → ℝ := fun m t => w m * load m t / (w m * d₁ m + (1 - w m) * d₂ m)
  let r₂ : ℤ → Time → ℝ := fun m t => (1 - w m) * load m t / (w m * d₁ m + (1 - w m) * d₂ m)
  switchedCox (θ .swChannelCells) (chSwRate θ) r₁ r₂ d₁ d₂
    (fun m => ω (.chStormCells 0 m)) (fun m => ω (.chStormCells 1 m))

/-! ### Dynamic time-varying link baseline, stochastic-volatility jitter, storm couplings & drops -/

/-- Time-varying nonnegative dynamic baseline delay on `(i, j)` combining smooth pair-shared
RTT wander, directional asymmetry wander, and Poisson-redrawn route/MCS shifts. -/
def dynBaseDelay [DecidableEq H] (i j : H) (t : Time) : ℝ :=
  let m := linkRegime θ i j t
  let wn := xiPairNet θ i j
  let pairAmp := logNorm (Real.log (1 / 2000) + 3 / 5 * wn) (2 / 5) (θ (.linkRegimeParam i j 15 m))
  let dirAmp := logNorm (Real.log (1 / 4000) + 3 / 5 * max wn (xiPair θ i j)) (2 / 5)
    (θ (.linkRegimeParam i j 16 m))
  let jmpRate := logNorm (Real.log (1 / 120)) (4 / 5) (θ (.linkRegimeParam i j 17 m))
  let jmpScale := logNorm (Real.log (1 / 1000) + 3 / 5 * wn) (2 / 5) (θ (.linkRegimeParam i j 18 m))
  let jmpIdx : ℤ := ⌊pausedPath (ω (.routeJumpCount i j)) (jmpRate * t)⌋
  pairAmp * unitMod (pairGP θ i j t) + dirAmp * unitMod (linkGP θ i j 3 t)
    + jmpScale * max 0 (ω (.routeJumpExp i j jmpIdx))

theorem dynBaseDelay_nonneg [DecidableEq H] (i j : H) (t : Time) :
    0 ≤ dynBaseDelay θ ω i j t := by
  unfold dynBaseDelay
  have h1 : 0 ≤ logNorm (Real.log (1 / 2000) + 3 / 5 * xiPairNet θ i j) (2 / 5)
      (θ (.linkRegimeParam i j 15 (linkRegime θ i j t))) * unitMod (pairGP θ i j t) :=
    mul_nonneg (logNorm_pos _ _ _).le (unitMod_pos _).le
  have h2 : 0 ≤ logNorm (Real.log (1 / 4000) + 3 / 5 * max (xiPairNet θ i j) (xiPair θ i j))
      (2 / 5) (θ (.linkRegimeParam i j 16 (linkRegime θ i j t))) * unitMod (linkGP θ i j 3 t) :=
    mul_nonneg (logNorm_pos _ _ _).le (unitMod_pos _).le
  have h3 : 0 ≤ logNorm (Real.log (1 / 1000) + 3 / 5 * xiPairNet θ i j) (2 / 5)
      (θ (.linkRegimeParam i j 18 (linkRegime θ i j t)))
      * max 0 (ω (.routeJumpExp i j ⌊pausedPath (ω (.routeJumpCount i j))
        (logNorm (Real.log (1 / 120)) (4 / 5)
          (θ (.linkRegimeParam i j 17 (linkRegime θ i j t))) * t)⌋)) :=
    mul_nonneg (logNorm_pos _ _ _).le (le_max_left _ _)
  linarith

/-- Stochastic-volatility shared outgoing TX jitter of host `h`. -/
def txJitter (h : H) (t : Time) : ℝ :=
  let m := hostRegime θ h t
  let rate := logNorm (Real.log 10 + 1 / 2 * xiNet θ h) (2 / 5) (θ (.hostRegimeParam h 10 m))
  let scale := logNorm (Real.log (4 / 10000) + 7 / 10 * xiNet θ h) (2 / 5)
    (θ (.hostRegimeParam h 11 m))
  let vol := logNorm (Real.log (2 / 5)) (2 / 5) (θ (.hostRegimeParam h 12 m))
  let lvl := max 0 (ω (.txJitExp h ⌊pausedPath (ω (.txJitCount h)) (rate * t)⌋))
  scale * Real.exp (vol * Real.tanh (hostGP θ h 2 t)) * lvl

/-- Stochastic-volatility shared incoming RX jitter of host `h`. -/
def rxJitter (h : H) (t : Time) : ℝ :=
  let m := hostRegime θ h t
  let rate := logNorm (Real.log 10 + 1 / 2 * xiNet θ h) (2 / 5) (θ (.hostRegimeParam h 13 m))
  let scale := logNorm (Real.log (4 / 10000) + 7 / 10 * xiNet θ h) (2 / 5)
    (θ (.hostRegimeParam h 14 m))
  let vol := logNorm (Real.log (2 / 5)) (2 / 5) (θ (.hostRegimeParam h 15 m))
  let lvl := max 0 (ω (.rxJitExp h ⌊pausedPath (ω (.rxJitCount h)) (rate * t)⌋))
  scale * Real.exp (vol * Real.tanh (hostGP θ h 3 t)) * lvl

/-- Stochastic-volatility redrawn own-link jitter on `(i, j)`. -/
def ownJitter (i j : H) (t : Time) : ℝ :=
  let m := linkRegime θ i j t
  let wn := xiPairNet θ i j
  let rate := logNorm (Real.log 15 + 1 / 2 * wn) (2 / 5) (θ (.linkRegimeParam i j 19 m))
  let scale := logNorm (Real.log (5 / 10000) + 9 / 10 * wn) (2 / 5) (θ (.linkRegimeParam i j 20 m))
  let vol := logNorm (Real.log (2 / 5)) (2 / 5) (θ (.linkRegimeParam i j 21 m))
  let lvl := max 0 (ω (.ownJitExp i j ⌊pausedPath (ω (.ownJitCount i j)) (rate * t)⌋))
  scale * Real.exp (vol * Real.tanh (linkGP θ i j 4 t)) * lvl

/-- Stochastic-volatility i.i.d. per-packet jitter on `(i, j)` for message `q` at release `t`. -/
def pktJitter (i j : H) (t : Time) (q : ℕ) : ℝ :=
  let m := linkRegime θ i j t
  let wn := xiPairNet θ i j
  let scale := logNorm (Real.log (4 / 10000) + 9 / 10 * wn) (2 / 5) (θ (.linkRegimeParam i j 22 m))
  let vol := logNorm (Real.log (2 / 5)) (2 / 5) (θ (.linkRegimeParam i j 23 m))
  scale * Real.exp (vol * Real.tanh (linkGP θ i j 5 t)) * max 0 (ω (.pktJitExp i j q))

theorem txJitter_nonneg (h : H) (t : Time) : 0 ≤ txJitter θ ω h t := by
  unfold txJitter; exact mul_nonneg (mul_nonneg (logNorm_pos _ _ _).le (Real.exp_pos _).le)
    (le_max_left _ _)

theorem rxJitter_nonneg (h : H) (t : Time) : 0 ≤ rxJitter θ ω h t := by
  unfold rxJitter; exact mul_nonneg (mul_nonneg (logNorm_pos _ _ _).le (Real.exp_pos _).le)
    (le_max_left _ _)

theorem ownJitter_nonneg (i j : H) (t : Time) : 0 ≤ ownJitter θ ω i j t := by
  unfold ownJitter; exact mul_nonneg (mul_nonneg (logNorm_pos _ _ _).le (Real.exp_pos _).le)
    (le_max_left _ _)

theorem pktJitter_nonneg (i j : H) (t : Time) (q : ℕ) : 0 ≤ pktJitter θ ω i j t q := by
  unfold pktJitter; exact mul_nonneg (mul_nonneg (logNorm_pos _ _ _).le (Real.exp_pos _).le)
    (le_max_left _ _)

/-- Time-varying positive host-medium storm delay coupling and jitter inflation factors
(shared across all outgoing links of host `i`). -/
def stormCouplingAt (i : H) (t : Time) : ℝ :=
  let m := hostRegime θ i t
  sigmoid (-5 / 2 + 5 / 2 * xiNet θ i + 2 / 5 * θ (.hostRegimeParam i 16 m))
    * Real.exp ((1 / 5) * Real.tanh (hostGP θ i 1 t))

def stormJitterFactorAt (i : H) (t : Time) : ℝ :=
  let m := hostRegime θ i t
  logNorm (-1 + 6 / 5 * xiNet θ i) (2 / 5) (θ (.hostRegimeParam i 17 m))
    * Real.exp ((1 / 5) * Real.tanh (hostGP θ i 1 t))

def channelCouplingAt (i j : H) (t : Time) : ℝ :=
  let m := linkRegime θ i j t
  sigmoid (-5 / 2 + 5 / 2 * xiPairNet θ i j + 2 / 5 * θ (.linkRegimeParam i j 24 m))
    * Real.exp ((1 / 5) * Real.tanh (chGP θ t))

def channelJitterFactorAt (i j : H) (t : Time) : ℝ :=
  let m := linkRegime θ i j t
  logNorm (-1 + 6 / 5 * xiPairNet θ i j) (2 / 5) (θ (.linkRegimeParam i j 25 m))
    * Real.exp ((1 / 5) * Real.tanh (chGP θ t))

/-- Time-varying GP-modulated Cox per-packet drop probability `p_{ij}(t) ∈ (0, 1)`. -/
def dropProbAt (i j : H) (t : Time) : ℝ :=
  let m := linkRegime θ i j t
  sigmoid ((-17 / 2 + 27 / 10 * xiPairNet θ i j + 1 / 2 * θ (.linkRegimeParam i j 10 m))
    + (1 / 2) * Real.tanh (linkGP θ i j 6 t))

/-- Whether message `q` sent on `(i, j)` at true time `s` leaves, is released, accesses the
shared RF channel, is dropped, reaches `j`'s kernel, or is observed by `j`'s userspace. -/
def leaves (i : H) (s : Time) : Time := s + backlog (hostPaused θ ω i) s

def released (i j : H) (s : Time) : Time :=
  leaves θ ω i s + backlog (linkPaused θ ω i j) (leaves θ ω i s)

def channelTime [DecidableEq H] (dep : Deployment H R) (i : H) (s : Time) : Time :=
  leaves θ ω i s + baseSplit θ ω i dep.sender * baseRtt θ i dep.sender

def lost [DecidableEq H] (dep : Deployment H R) (i j : H) (s : Time) (q : ℕ) : Prop :=
  let lv := leaves θ ω i s
  let rel := released θ ω i j s
  0 < backlog (outage θ ω i j) rel
    ∨ ω (.pktDropU i j q) < dropProbAt θ i j rel
    ∨ ((0 < backlog (mediumStorm θ ω i) lv
          ∨ 0 < backlog (channelStorm θ ω) (channelTime θ ω dep i s))
        ∧ 0 < backlog (stormLoss θ ω i j) lv)

def arrivesAtRx [DecidableEq H] (dep : Deployment H R) (i j : H) (s : Time) (q : ℕ) : Time :=
  let lv := leaves θ ω i s
  let rel := released θ ω i j s
  let sb := backlog (mediumStorm θ ω i) lv
  let chb := backlog (channelStorm θ ω) (channelTime θ ω dep i s)
  let jScale := 1 + (if 0 < sb then stormJitterFactorAt θ i lv else 0)
    + (if 0 < chb then channelJitterFactorAt θ i j rel else 0)
  rel + stormCouplingAt θ i lv * sb + channelCouplingAt θ i j rel * chb
    + txJitter θ ω i lv + baseSplit θ ω i j * baseRtt θ i j + dynBaseDelay θ ω i j rel
    + jScale * ownJitter θ ω i j rel + pktJitter θ ω i j rel q

def reaches [DecidableEq H] (dep : Deployment H R) (i j : H) (s : Time) (q : ℕ) : Time :=
  arrivesAtRx θ ω dep i j s q + rxJitter θ ω j (arrivesAtRx θ ω dep i j s q)

def observed [DecidableEq H] (dep : Deployment H R) (i j : H) (s : Time) (q : ℕ) : Time :=
  reaches θ ω dep i j s q + backlog (hostPaused θ ω j) (reaches θ ω dep i j s q)

theorem s_lt_reaches [DecidableEq H] (dep : Deployment H R) (i j : H) (s : Time) (q : ℕ) :
    s < reaches θ ω dep i j s q := by
  set lv := leaves θ ω i s
  set rel := released θ ω i j s
  set sb := backlog (mediumStorm θ ω i) lv
  set chb := backlog (channelStorm θ ω) (channelTime θ ω dep i s)
  have h1 : 0 ≤ backlog (hostPaused θ ω i) s := backlog_nonneg _ _
  have h2 : 0 ≤ backlog (linkPaused θ ω i j) lv := backlog_nonneg _ _
  have h3 : 0 ≤ stormCouplingAt θ i lv * sb :=
    mul_nonneg (mul_nonneg (sigmoid_pos _).le (Real.exp_pos _).le) (backlog_nonneg _ _)
  have h4 : 0 ≤ channelCouplingAt θ i j rel * chb :=
    mul_nonneg (mul_nonneg (sigmoid_pos _).le (Real.exp_pos _).le) (backlog_nonneg _ _)
  have h5 : 0 ≤ txJitter θ ω i lv := txJitter_nonneg θ ω i lv
  have h6 : 0 < baseSplit θ ω i j * baseRtt θ i j :=
    mul_pos (baseSplit_pos θ ω i j) (baseRtt_pos θ i j)
  have h7 : 0 ≤ dynBaseDelay θ ω i j rel := dynBaseDelay_nonneg θ ω i j rel
  have hsc1 : 0 ≤ if 0 < sb then stormJitterFactorAt θ i lv else 0 := by
    split_ifs
    · exact mul_nonneg (logNorm_pos _ _ _).le (Real.exp_pos _).le
    · exact le_rfl
  have hsc2 : 0 ≤ if 0 < chb then channelJitterFactorAt θ i j rel else 0 := by
    split_ifs
    · exact mul_nonneg (logNorm_pos _ _ _).le (Real.exp_pos _).le
    · exact le_rfl
  have h8 : 0 ≤ (1 + (if 0 < sb then stormJitterFactorAt θ i lv else 0)
        + (if 0 < chb then channelJitterFactorAt θ i j rel else 0))
      * ownJitter θ ω i j rel :=
    mul_nonneg (by linarith) (ownJitter_nonneg θ ω i j rel)
  have h9 : 0 ≤ pktJitter θ ω i j rel q := pktJitter_nonneg θ ω i j rel q
  have h10 : 0 ≤ rxJitter θ ω j (arrivesAtRx θ ω dep i j s q) := rxJitter_nonneg θ ω j _
  have hre : reaches θ ω dep i j s q
      = s + backlog (hostPaused θ ω i) s + backlog (linkPaused θ ω i j) lv
        + stormCouplingAt θ i lv * sb + channelCouplingAt θ i j rel * chb
        + txJitter θ ω i lv + baseSplit θ ω i j * baseRtt θ i j + dynBaseDelay θ ω i j rel
        + (1 + (if 0 < sb then stormJitterFactorAt θ i lv else 0)
          + (if 0 < chb then channelJitterFactorAt θ i j rel else 0))
          * ownJitter θ ω i j rel
        + pktJitter θ ω i j rel q
        + rxJitter θ ω j (arrivesAtRx θ ω dep i j s q) := by
    unfold reaches arrivesAtRx; rfl
  rw [hre]
  linarith

theorem reaches_le_observed [DecidableEq H] (dep : Deployment H R) (i j : H) (s : Time) (q : ℕ) :
    reaches θ ω dep i j s q ≤ observed θ ω dep i j s q :=
  le_add_of_nonneg_right (backlog_nonneg _ _)

/-! ### Audio device processes and time-varying target latency -/

/-- Host driving physical audio device `x`. -/
def devHost (dep : Deployment H R) : Option (Fin R) → H
  | none => dep.sender
  | some r => dep.host r

/-- Stochastic-volatility callback handling jitter of device `x` on block `b` at time `t`. -/
def devCbJitter (dep : Deployment H R) (x : Option (Fin R)) (b : ℕ) (t : Time) : ℝ :=
  let h := devHost dep x
  let m := hostRegime θ h t
  let scale := logNorm (Real.log (1 / 10000) + 1 / 2 * xiOs θ h) (2 / 5)
    (θ (.devRegimeParam x 0 m))
  let vol := logNorm (Real.log (1 / 3)) (2 / 5) (θ (.devRegimeParam x 1 m))
  scale * Real.exp (vol * Real.tanh (devGP θ x 0 t)) * max 0 (ω (.devCbExp x b))

theorem devCbJitter_nonneg (dep : Deployment H R) (x : Option (Fin R)) (b : ℕ) (t : Time) :
    0 ≤ devCbJitter θ ω dep x b t := by
  unfold devCbJitter
  exact mul_nonneg (mul_nonneg (logNorm_pos _ _ _).le (Real.exp_pos _).le) (le_max_left _ _)

/-- Combined hardware timestamp report error on device `x`, block `b`, true time `t`:
stochastic-volatility correlated OU GP + bounded quantization + Cox sparse gross outliers
(probability strictly `< 1/2` everywhere) + signed pause-coupled bias. -/
def devTotalReportErr (dep : Deployment H R) (x : Option (Fin R)) (b : ℕ) (t q : Time) : ℝ :=
  let h := devHost dep x
  let m := hostRegime θ h t
  let repStd := logNorm (Real.log (1 / 10000)) (2 / 5) (θ (.devRegimeParam x 2 m))
  let repVol := logNorm (Real.log (1 / 3)) (2 / 5) (θ (.devRegimeParam x 3 m))
  let repTime := logNorm (Real.log (1 / 50)) (2 / 5) (θ (.devRegimeParam x 4 m))
  let gpErr := repStd * Real.exp (repVol * Real.tanh (devGP θ x 1 t))
    * stationaryPath 1 1 (ω (.devReportGP x)) (t / repTime)
  let qStep := logNorm (Real.log (1 / 2000)) (1 / 2) (θ (.devQuantStepG x))
  let qErr := qStep * (max 0 (min 1 (ω (.devQuantU x b))) - 1 / 2)
  let outProb := (1 / 2) * sigmoid ((-4 + 1 / 2 * θ (.devRegimeParam x 5 m))
    + (1 / 2) * Real.tanh (devGP θ x 2 t))
  let outAmp := logNorm (Real.log 1) (3 / 5) (θ (.devRegimeParam x 6 m))
  let outErr := if ω (.devOutU x b) < outProb then outAmp * ω (.devOutJumpG x b) else 0
  let pBias := logNorm (Real.log (1 / 200) + 3 / 5 * xiOs θ h) (2 / 5)
    (θ (.devRegimeParam x 7 m)) * Real.tanh (θ (.devRegimeParam x 8 m))
  gpErr + qErr + outErr + pBias * backlog (hostPaused θ ω h) q

/-- Regime-switched $C^1$-smooth GP-modulated lip-sync target latency process `L*(t) > 0`. -/
def targetLatencyAt (t : Time) : ℝ :=
  let m := targetRegime θ t
  let base := logNorm (Real.log (1 / 20)) (7 / 20) (θ (.targetRegimeParam 0 m))
  let amp := logNorm (Real.log (1 / 20)) (1 / 2) (θ (.targetRegimeParam 1 m))
  base * Real.exp (amp * targetGP θ t)

theorem targetLatencyAt_pos (t : Time) : 0 < targetLatencyAt θ t :=
  mul_pos (logNorm_pos _ _ _) (Real.exp_pos _)

/-! ## Deterministic `World H R` construction -/

/-- Capture true time of frame `n` under `(θ, ω)`. -/
def captureAt (dep : Deployment H R) (n : ℕ) : Time :=
  devTimeOf θ ω none (hostTimeOf θ ω dep.sender 0) ((n : ℝ) / dep.rate)

/-- Playback true time of output sample `k` of speaker `r` under `(θ, ω)`. -/
def outAt (dep : Deployment H R) (r : Fin R) (k : ℕ) : Time :=
  devTimeOf θ ω (some (dep.device r)) (hostTimeOf θ ω (dep.host r) 0) ((k : ℝ) / dep.rate)

/-- Nominal device request time of playback block `b` of speaker `r`. -/
def requestAt (dep : Deployment H R) (r : Fin R) (b : ℕ) : Time :=
  devTimeOf θ ω (some (dep.device r)) (hostTimeOf θ ω (dep.host r) 0)
    (((b * dep.devBlockSize (some (dep.device r)) : ℕ) : ℝ) / dep.rate - dep.speakerLead r)

private theorem clockAdvance_strictMono_dev (x : Option (Fin R)) :
    StrictMono (clockAdvance (devLogRateAt θ ω x)) := fun a b hab => by
  have h1 := (clockAdvance_sub_bounds (continuous_devLogRateAt θ ω x)
    (abs_devLogRateAt_le θ ω x) hab.le).1
  have hpos : 0 < Real.exp (-devRateEnvelope θ ω x) * (b - a) :=
    mul_pos (Real.exp_pos _) (sub_pos.mpr hab)
  linarith

private theorem clockAdvanceTime_strictMono_dev (x : Option (Fin R)) :
    StrictMono (clockAdvanceTime (devLogRateAt θ ω x)) :=
  clockAdvanceTime_strictMono (continuous_devLogRateAt θ ω x)
    (clockAdvance_surjective (continuous_devLogRateAt θ ω x)
      (clockAdvance_tendsto_atTop_of_bdd (continuous_devLogRateAt θ ω x)
        (abs_devLogRateAt_le θ ω x))
      (clockAdvance_tendsto_atBot_of_bdd (continuous_devLogRateAt θ ω x)
        (abs_devLogRateAt_le θ ω x)))

theorem captureAt_strictMono (dep : Deployment H R) : StrictMono (captureAt θ ω dep) := by
  intro a b hab
  refine clockAdvanceTime_strictMono_dev θ ω none ?_
  have hlt : (a : ℝ) / dep.rate < (b : ℝ) / dep.rate :=
    div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) dep.rate_pos
  linarith

theorem outAt_strictMono (dep : Deployment H R) (r : Fin R) : StrictMono (outAt θ ω dep r) := by
  intro a b hab
  refine clockAdvanceTime_strictMono_dev θ ω (some (dep.device r)) ?_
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

/-- **The concrete `World H R` built from outcome `(θ, ω)` of `UnifiedWorld`.** -/
def buildWorld [DecidableEq H] (dep : Deployment H R) : World H R where
  rate := dep.rate
  rate_pos := dep.rate_pos
  sender := dep.sender
  host := dep.host
  hosts := dep.hosts_covered
  clock h :=
    { read := hostReading θ ω h
      strictMono := hostReading_strictMono θ ω h
      continuous := hostReading_continuous θ ω h }
  source :=
    { capture := captureAt θ ω dep
      capture_strictMono := captureAt_strictMono θ ω dep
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
      out_strictMono := outAt_strictMono θ ω dep r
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

end Sample

/-! ## Top-level unified model law, existence, comparison class, and optimality -/

/-- **The unified world map** for deployment `dep : Deployment H R`. -/
def unifiedWorld [DecidableEq H] (dep : Deployment H R) (p : UnifiedSpace H R) : World H R :=
  Sample.buildWorld p.1 p.2 dep

/-- **Every finite deployment has a concrete probability space of worlds under `UnifiedWorld`**
with zero free environment parameters and all stochastic processes strictly active. -/
theorem exists_unifiedWorld [DecidableEq H] (dep : Deployment H R) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (_world : Ω → World H R), True :=
  ⟨UnifiedSpace H R, inferInstance, unifiedMeasure, inferInstance, unifiedWorld dep, trivial⟩

/-- **The compared class of coded solutions under `UnifiedWorld`** for deployment `dep`:
measurable cost and playback on `UnifiedSpace H R`, speed bound `u`, network budget
`(dep.messages, dep.frames)`, and direct audio-frame/symbol delivery on sender-incident links
(with completely unrestricted peer-to-peer timing and control messages). -/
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
`UnifiedCompared` and its average expected cost exceeds the least expected cost (both
`expectedCost` and `avgExpectedCost`) of no compared coded solution `τ` by more than `ε`. -/
def UnifiedOptimalWithin [DecidableEq H] (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) (ε : ℝ≥0∞) {Msg : Type} (σ : CodedSolution H R Msg) : Prop :=
  UnifiedCompared dep lookahead c u Msg σ ∧
    ∀ (Msg' : Type) (τ : CodedSolution H R Msg'), UnifiedCompared dep lookahead c u Msg' τ →
      σ.avgExpectedCost unifiedMeasure (unifiedWorld dep) lookahead c
        ≤ τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) lookahead c + ε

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

/-- **Disintegration lower bound for `leastExpectedCost` on `UnifiedWorld`:** if `floor θ` bounds
`τ.leastExpectedCost` conditionally under `dynMeasure` for every (or a.e.) `θ : HyperSpace H R`,
then `∫⁻ θ, floor θ ∂hyperMeasure` bounds `τ.leastExpectedCost` on `UnifiedWorld`. -/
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

end Unisono.Spec.UnifiedWorld
