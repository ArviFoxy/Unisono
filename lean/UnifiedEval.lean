/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
import Unisono.Spec.Models.UnifiedWorldKernel
import Unisono.Solutions.Adaptive.UnifiedBoundKernel
import Unisono.Solutions.Adaptive.UnifiedAlgKernel

/-!
# Canonical Native Lean Simulator and Bound Evaluator (`unified-eval`)

Single-source-of-truth executable evaluator for `UnifiedWorld`, the **exact** Lean algorithm
(`UnifiedAlgKernel.stepHost`), and the re-architected renewal-reward + sync concentration bounds:
1. Imports `UnifiedWorldKernel`, `UnifiedBoundKernel`, and `UnifiedAlgKernel` directly at
   `K = Float` (zero duplicated model constants, zero duplicated algorithm code, zero duplicated
   bound formulas, zero Python placeholders).
2. Evaluates `U_cert`, `F_cert`, and per-objective `U_cert / F_cert` across 10 macro cells and
   full-prior Monte Carlo draws over `unifiedMeasure`, for multiple parametric weight profiles.
3. Simulates a full discrete-event 3-host `CodedTransport` run of `UnifiedWorld` executing
   `UnifiedAlgKernel.stepHost` directly (arbitrary `±500 s` host clock offsets, OU clock wander,
   regime-switched 2-phase Cox queues, beacons, MAC backoff/drops, MDS-FEC, ARQ, device report
   noise, continuous two-half-window sync, Empirical-Bayes + ERM, synced-clock hard deadline)
   vs. a clairvoyant oracle, scoring all 6 canonical `Objectives.lean` costs.
-/

open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel

/-! ## Deterministic PRNG (`SplitMix64` / `xoshiro256**`) -/

structure Rng where
  s : UInt64

def Rng.nextU64 (r : Rng) : UInt64 × Rng :=
  let s1 := r.s + 0x9e3779b97f4a7c15
  let z0 := (s1 ^^^ (s1 >>> 30)) * 0xbf58476d1ce4e5b9
  let z1 := (z0 ^^^ (z0 >>> 27)) * 0x94d049bb133111eb
  (z1 ^^^ (z1 >>> 31), ⟨s1⟩)

def Rng.nextUniform (r : Rng) : Float × Rng :=
  let (u, r1) := r.nextU64
  -- 53 bits in (0, 1)
  let x := ((u >>> 11).toNat.toFloat + 0.5) / 9007199254740992.0
  (x, r1)

def Rng.nextNormal (r : Rng) : Float × Rng :=
  let (u1, r1) := r.nextUniform
  let (u2, r2) := r1.nextUniform
  let mag := Float.sqrt (-2.0 * Float.log (if u1 < 1e-300 then 1e-300 else u1))
  (mag * Float.cos (6.283185307179586 * u2), r2)

def Rng.nextExp (r : Rng) (mean : Float) : Float × Rng :=
  let (u, r1) := r.nextUniform
  (-mean * Float.log (if u < 1e-300 then 1e-300 else u), r1)

def Rng.nextPoisson (r : Rng) (lam : Float) : Nat × Rng :=
  if lam ≤ 0.0 then (0, r)
  else if lam > 30.0 then
    let (z, r1) := r.nextNormal
    let v := lam + Float.sqrt lam * z + 0.5
    (if v ≤ 0.0 then 0 else v.toUInt64.toNat, r1)
  else
    let lim := Float.exp (-lam)
    let rec go (rem k : Nat) (p : Float) (st : Rng) : Nat × Rng :=
      match rem with
      | 0 => (k, st)
      | rem' + 1 =>
          let (u, st1) := st.nextUniform
          let p1 := p * u
          if p1 ≤ lim then (k, st1) else go rem' (k + 1) p1 st1
    go 200 0 1.0 r

/-! ## Exact Full-Prior Sampling of a `RegimeCell Float` -/

/-- Sample one full hyperparameter + regime draw from `unifiedMeasure` (matching every coordinate
law in `UnifiedWorld.lean`), optionally clamping macro coordinates `(xiNet, xiOs, xiCh)` when
evaluating a fixed macro cell. -/
def sampleRegimeCell (r : Rng) (fixMacro : Option (Float × Float × Float)) (gpHi : Bool) :
    RegimeCell Float × Rng :=
  let (gGlob, r) := r.nextNormal
  let (gNetS, r) := r.nextNormal
  let (gNetR, r) := r.nextNormal
  let (gOsS, r) := r.nextNormal
  let (gOsR, r) := r.nextNormal
  let (gCh, r) := r.nextNormal
  let (xiNetS, xiNetR, xiOsS, xiOsR, xiCh) := match fixMacro with
    | some (wn, xo, xc) => (wn, wn, xo, xo, xc)
    | none => (xiNetK gGlob gNetS, xiNetK gGlob gNetR, gOsS, gOsR, gCh)
  let wn := if xiNetS ≤ xiNetR then xiNetR else xiNetS
  let (xiPair, r) := r.nextNormal
  let (gRtt, r) := r.nextNormal
  let (gSp, r) := r.nextNormal
  let (gSplit, r) := r.nextNormal
  let (gNicS, r) := r.nextNormal
  let (gNicR, r) := r.nextNormal
  let (gNicSpS, r) := r.nextNormal
  let (gNicSpR, r) := r.nextNormal
  let (gSkew, r) := r.nextNormal
  let (gWand, r) := r.nextNormal
  let (hp0S, r) := r.nextNormal; let (hp1S, r) := r.nextNormal
  let (hp2S, r) := r.nextNormal; let (hp3S, r) := r.nextNormal
  let (hp4S, r) := r.nextNormal; let (hp5S, r) := r.nextNormal; let (hp6S, r) := r.nextNormal
  let (hp7S, r) := r.nextNormal; let (hp8S, r) := r.nextNormal; let (hp9S, r) := r.nextNormal
  let (hp10S, r) := r.nextNormal; let (hp11S, r) := r.nextNormal; let (hp16S, r) := r.nextNormal
  let (hp0R, r) := r.nextNormal; let (hp1R, r) := r.nextNormal
  let (hp2R, r) := r.nextNormal; let (hp3R, r) := r.nextNormal
  let (hp4R, r) := r.nextNormal; let (hp5R, r) := r.nextNormal; let (hp6R, r) := r.nextNormal
  let (hp14R, r) := r.nextNormal
  let (lp0, r) := r.nextNormal; let (lp1, r) := r.nextNormal
  let (lp2, r) := r.nextNormal; let (lp3, r) := r.nextNormal
  let (lp4, r) := r.nextNormal; let (lp5, r) := r.nextNormal; let (lp6, r) := r.nextNormal
  let (lp7, r) := r.nextNormal; let (lp8, r) := r.nextNormal; let (lp9, r) := r.nextNormal
  let (lp10, r) := r.nextNormal; let (lp11, r) := r.nextNormal
  let (lp12, r) := r.nextNormal; let (lp13, r) := r.nextNormal; let (lp14, r) := r.nextNormal
  let (lp15, r) := r.nextNormal; let (lp16, r) := r.nextNormal
  let (lp17, r) := r.nextNormal; let (lp18, r) := r.nextNormal
  let (lp19, r) := r.nextNormal; let (lp20, r) := r.nextNormal
  let (lp22, r) := r.nextNormal; let (lp24, r) := r.nextNormal
  let (lp26, r) := r.nextNormal; let (lp27, r) := r.nextNormal
  let (lp28, r) := r.nextNormal; let (lp29, r) := r.nextNormal
  let (cp0, r) := r.nextNormal; let (cp1, r) := r.nextNormal
  let (cp2, r) := r.nextNormal; let (cp3, r) := r.nextNormal; let (cp4, r) := r.nextNormal
  let (mh0, r) := r.nextNormal; let (mh1, r) := r.nextNormal
  let (bPer, r) := r.nextNormal; let (bAmp, r) := r.nextNormal
  let (dCb, r) := r.nextNormal; let (dRep, r) := r.nextNormal
  let (dQ, r) := r.nextNormal; let (dOut, r) := r.nextNormal; let (dBias, r) := r.nextNormal
  let (tP, r) := r.nextNormal
  let (swH, r) := r.nextNormal; let (swL, r) := r.nextNormal
  let (gp0, r) := r.nextNormal; let (gp1, r) := r.nextNormal
  let (gp2, r) := r.nextNormal; let (gpCh, r) := r.nextNormal
  let gv (g : Float) : Float := if gpHi then 10.0 else g -- tanh(10) = 1.0 upper envelope
  let bRtt := baseRttK wn xiPair gRtt
  let sp := splitSpreadK wn xiPair gSp
  let nicS := hostNicScaleK xiNetS gNicS
  let nicR := hostNicScaleK xiNetR gNicR
  let rc : RegimeCell Float :=
    { xiNetS := xiNetS, xiNetR := xiNetR, xiOsS := xiOsS, xiOsR := xiOsR
      xiCh := xiCh, xiPair := xiPair
      baseRtt := bRtt, splitSpread := sp, baseSplit := sigmoidK (sp * gSplit)
      nicScaleS := nicS, nicScaleR := nicR
      txNicS := txNicBaseK nicS gNicSpS, rxNicS := rxNicBaseK nicS gNicSpS
      txNicR := txNicBaseK nicR gNicSpR, rxNicR := rxNicBaseK nicR gNicSpR
      hostSkewStd := skewScaleK gSkew, hostWanderAmp := wanderAmpK gWand
      hostPauseRhoS := hostBlockLoadK xiOsS xiNetS hp0S hp1S hp2S hp3S (gv gp0) (gv gp1) false
      hostPauseM1S := hostPauseMean1K xiOsS hp4S, hostPauseM2S := hostPauseMean2K xiOsS hp5S
      hostPauseWS := hostPauseWeightK hp6S
      hostPauseRhoR := hostBlockLoadK xiOsR xiNetR hp0R hp1R hp2R hp3R (gv gp0) (gv gp1) false
      hostPauseM1R := hostPauseMean1K xiOsR hp4R, hostPauseM2R := hostPauseMean2K xiOsR hp5R
      hostPauseWR := hostPauseWeightK hp6R
      medStormRhoS := hostBlockLoadK xiOsS xiNetS hp0S hp1S hp2S hp3S (gv gp0) (gv gp1) true
      medStormM1S := hostStormMean1K xiNetS hp7S, medStormM2S := hostStormMean2K xiNetS hp8S
      medStormWS := hostStormWeightK xiNetS hp9S
      stormCoupS := stormCouplingK xiNetS hp16S (gv gp1)
      linkPauseRho := linkBlockLoadK wn lp0 lp1 lp2 lp3 (gv gp0) (gv gp1) false
      linkPauseM1 := linkPauseMean1K wn lp4, linkPauseM2 := linkPauseMean2K wn lp5
      linkPauseW := linkPauseWeightK lp6
      outageRho := linkBlockLoadK wn lp0 lp1 lp2 lp3 (gv gp0) (gv gp1) true
      outageM1 := outageMean1K wn lp7, outageM2 := outageMean2K wn lp8
      outageW := outageWeightK wn lp9
      stormLossRho := stormLossLoadK wn lp10 lp11 (gv gp2)
      stormLossM1 := stormLossMean1K lp12, stormLossM2 := stormLossMean2K lp13
      stormLossW := stormLossWeightK lp14
      chStormRho := channelStormLoadK xiCh cp0 cp1 (gv gpCh)
      chStormM1 := channelStormMean1K xiCh cp2, chStormM2 := channelStormMean2K xiCh cp3
      chStormW := channelStormWeightK xiCh cp4
      chCoup := channelCouplingK wn lp24 (gv gpCh)
      macHolRho := macHolLoadK wn mh0, macHolM := macHolMeanK mh1
      beaconPer := beaconPeriodK bPer, beaconAmp := beaconAmpK wn bAmp
      dynPairAmp := dynBasePairAmpK wn lp15, dynDirAmp := dynBaseDirAmpK wn xiPair lp16
      dynJmpScale := dynBaseJmpScaleK wn lp18, routeJmpRate := routeJumpRateK lp17
      txJitScaleS := txJitScaleK xiNetS hp11S, rxJitScaleR := txJitScaleK xiNetR hp14R
      ownJitScale := ownJitScaleK wn lp20, pktJitScale := pktJitScaleK wn lp22
      txJitRateS := txJitRateK xiNetS hp10S, ownJitRate := ownJitRateK wn lp19
      macFailQuiet := macFailProbK wn lp28 (gv gp2) (gv gpCh) 0.0
      macRetrySlot := macRetrySlotK wn lp29
      dropProb := dropProbK wn lp26 lp27 (gv gp2)
      devCbScaleR := devCbScaleK xiOsR dCb
      devRepStd := devRepStdK dRep, devQuantStep := devQuantStepK dQ
      devOutProbR := devOutProbK xiOsR dOut (gv gp2)
      devBiasRhoR := devBiasLoadK xiOsR dBias
      targetLat := targetLatencyK tP
      swRateHost := swRateHostK swH, swRateLink := swRateHostK swL
      swRateCh := swRateHostK swH, swRateTarget := swRateTargetK swL }
  (rc, r)

/-! ## Faithful `UnifiedWorld` Discrete-Event Block Simulator (`K = Float`) -/

/-- State of one 2-phase hyperexponential Cox backlog process `Q(t)`. -/
structure CoxQueue where
  q : Float
  rho : Float
  w : Float
  m1 : Float
  m2 : Float

def CoxQueue.step (cq : CoxQueue) (dt : Float) (r : Rng) : CoxQueue × Rng :=
  let meanD := cq.w * cq.m1 + (1.0 - cq.w) * cq.m2
  let r1 := cq.w * cq.rho / meanD
  let r2 := (1.0 - cq.w) * cq.rho / meanD
  let (n1, r) := r.nextPoisson (r1 * dt)
  let (n2, r) := r.nextPoisson (r2 * dt)
  let rec addExp (k : Nat) (m acc : Float) (st : Rng) : Float × Rng :=
    match k with
    | 0 => (acc, st)
    | k' + 1 =>
        let (x, st1) := st.nextExp m
        addExp k' m (acc + x) st1
  let (w1, r) := addExp n1 cq.m1 0.0 r
  let (w2, r) := addExp n2 cq.m2 0.0 r
  let q1 := cq.q - dt + w1 + w2
  ({ cq with q := if q1 < 0.0 then 0.0 else q1 }, r)

/-- Result of simulating one `UnifiedWorld` run (6 canonical objectives for both the clairvoyant
oracle and the upgraded continuous-sync + hard-deadline + newsvendor-ERM candidate policy). -/
structure SimResult where
  oracle : CostVec Float
  candidate : CostVec Float
  candSyncRms : Float
  candLevel : Float

/-- Snapshot of dynamic regime-switched state during a full `UnifiedWorld` simulation. -/
def redrawRegime (rc : RegimeCell Float) (r : Rng) (swH swL swC swT : Bool) :
    RegimeCell Float × Rng :=
  let wn := if rc.xiNetS ≤ rc.xiNetR then rc.xiNetR else rc.xiNetS
  let (rc1, r) := if swH then
    let (hp0S, r) := r.nextNormal; let (hp1S, r) := r.nextNormal
    let (hp2S, r) := r.nextNormal; let (hp3S, r) := r.nextNormal
    let (hp4S, r) := r.nextNormal; let (hp5S, r) := r.nextNormal; let (hp6S, r) := r.nextNormal
    let (hp7S, r) := r.nextNormal; let (hp8S, r) := r.nextNormal; let (hp9S, r) := r.nextNormal
    let (hp0R, r) := r.nextNormal; let (hp1R, r) := r.nextNormal
    let (hp2R, r) := r.nextNormal; let (hp3R, r) := r.nextNormal
    let (hp4R, r) := r.nextNormal; let (hp5R, r) := r.nextNormal; let (hp6R, r) := r.nextNormal
    let (hp11S, r) := r.nextNormal; let (hp14R, r) := r.nextNormal; let (hp16S, r) := r.nextNormal
    let (dCb, r) := r.nextNormal; let (dRep, r) := r.nextNormal; let (dOut, r) := r.nextNormal
    ({ rc with
        hostPauseRhoS := hostBlockLoadK rc.xiOsS rc.xiNetS hp0S hp1S hp2S hp3S 0.0 0.0 false
        hostPauseM1S := hostPauseMean1K rc.xiOsS hp4S, hostPauseM2S := hostPauseMean2K rc.xiOsS hp5S
        hostPauseWS := hostPauseWeightK hp6S
        hostPauseRhoR := hostBlockLoadK rc.xiOsR rc.xiNetR hp0R hp1R hp2R hp3R 0.0 0.0 false
        hostPauseM1R := hostPauseMean1K rc.xiOsR hp4R, hostPauseM2R := hostPauseMean2K rc.xiOsR hp5R
        hostPauseWR := hostPauseWeightK hp6R
        medStormRhoS := hostBlockLoadK rc.xiOsS rc.xiNetS hp0S hp1S hp2S hp3S 0.0 0.0 true
        medStormM1S := hostStormMean1K rc.xiNetS hp7S, medStormM2S := hostStormMean2K rc.xiNetS hp8S
        medStormWS := hostStormWeightK rc.xiNetS hp9S
        stormCoupS := stormCouplingK rc.xiNetS hp16S 0.0
        txJitScaleS := txJitScaleK rc.xiNetS hp11S, rxJitScaleR := txJitScaleK rc.xiNetR hp14R
        devCbScaleR := devCbScaleK rc.xiOsR dCb, devRepStd := devRepStdK dRep
        devOutProbR := devOutProbK rc.xiOsR dOut 0.0 }, r)
  else (rc, r)
  let (rc2, r) := if swL then
    let (lp0, r) := r.nextNormal; let (lp1, r) := r.nextNormal
    let (lp2, r) := r.nextNormal; let (lp3, r) := r.nextNormal
    let (lp4, r) := r.nextNormal; let (lp5, r) := r.nextNormal; let (lp6, r) := r.nextNormal
    let (lp7, r) := r.nextNormal; let (lp8, r) := r.nextNormal; let (lp9, r) := r.nextNormal
    let (lp20, r) := r.nextNormal; let (lp22, r) := r.nextNormal
    let (lp26, r) := r.nextNormal; let (lp27, r) := r.nextNormal
    let (lp28, r) := r.nextNormal; let (lp29, r) := r.nextNormal
    ({ rc1 with
        linkPauseRho := linkBlockLoadK wn lp0 lp1 lp2 lp3 0.0 0.0 false
        linkPauseM1 := linkPauseMean1K wn lp4, linkPauseM2 := linkPauseMean2K wn lp5
        linkPauseW := linkPauseWeightK lp6
        outageRho := linkBlockLoadK wn lp0 lp1 lp2 lp3 0.0 0.0 true
        outageM1 := outageMean1K wn lp7, outageM2 := outageMean2K wn lp8
        outageW := outageWeightK wn lp9
        ownJitScale := ownJitScaleK wn lp20, pktJitScale := pktJitScaleK wn lp22
        dropProb := dropProbK wn lp26 lp27 0.0
        macFailQuiet := macFailProbK wn lp28 0.0 0.0 0.0
        macRetrySlot := macRetrySlotK wn lp29 }, r)
  else (rc1, r)
  let (rc3, r) := if swC then
    let (cp0, r) := r.nextNormal; let (cp1, r) := r.nextNormal
    let (cp2, r) := r.nextNormal; let (cp3, r) := r.nextNormal; let (cp4, r) := r.nextNormal
    ({ rc2 with
        chStormRho := channelStormLoadK rc.xiCh cp0 cp1 0.0
        chStormM1 := channelStormMean1K rc.xiCh cp2, chStormM2 := channelStormMean2K rc.xiCh cp3
        chStormW := channelStormWeightK rc.xiCh cp4 }, r)
  else (rc2, r)
  let (rc4, r) := if swT then
    let (tP, r) := r.nextNormal
    ({ rc3 with targetLat := targetLatencyK tP }, r)
  else (rc3, r)
  (rc4, r)

/-- An in-flight network message scheduled to arrive at true time `tArr`. -/
structure InFlightMsg where
  tArr : Float
  src : Fin 3
  dst : Fin 3
  msg : AlgMsg (Fin 3) 2 Float
  sym? : Option (Nat × Nat)

/-- Track received MDS-FEC symbols per coding group at one receiver, returning newly recovered
source frame indices exactly per `CodedTransport.FecGroup.recovered`. -/
def fecRecordSymbol (fecK capBlock : Nat) (groups : Array (Nat × List Nat))
    (g s : Nat) : Array (Nat × List Nat) × List Nat :=
  let blockFrames (b : Nat) : List Nat :=
    (List.range capBlock).map fun j => b * capBlock + j
  let groupFrames (gid : Nat) : List Nat :=
    (List.range (fecK * capBlock)).map fun j => gid * fecK * capBlock + j
  match groups.findIdx? fun e => e.1 == g with
  | some idx =>
      let (_, syms) := groups[idx]!
      if syms.contains s then (groups, [])
      else
        let syms1 := s :: syms
        let groups1 := groups.set! idx (g, syms1)
        if syms.length < fecK && fecK ≤ syms1.length then
          (groups1, groupFrames g)
        else if s < fecK then
          (groups1, blockFrames (g * fecK + s))
        else (groups1, [])
  | none =>
      let groups1 :=
        let gPush := groups.push (g, [s])
        if gPush.size > 64 then gPush.extract (gPush.size - 64) gPush.size else gPush
      if fecK ≤ 1 then (groups1, groupFrames g)
      else if s < fecK then (groups1, blockFrames (g * fecK + s))
      else (groups1, [])

/-- Simulate a 3-host, 2-remote-speaker `UnifiedWorld` discrete-event run of `nBlocks` 5 ms blocks
executing the **EXACT `UnifiedAlgKernel.stepHost`** on every host (`Fin 3`), WITH live Poisson
regime switching, arbitrary `±500 s` host clock offsets (testing 100% gauge invariance), OU clock
wander, real `AlgMsg` wire packets + MDS-FEC + ARQ, and device report noise, scoring all 6
canonical `Objectives.lean` costs vs. a clairvoyant regime-aware oracle. -/
def simulateCell (dep : EvalDep Float) (w : EvalWeights Float) (tkn : TightKnobs Float)
    (rc0 : RegimeCell Float) (nBlocks : Nat) (r0 : Rng) : SimResult × Rng :=
  let cfg : AlgConfig (Fin 3) 2 Float :=
    { rate := dep.rate, sender := 0
      host := fun r => if r.val == 0 then 1 else 2
      device := fun r => r
      messages := 2000, frames := 500000
      devBlockSize := fun _ => dep.outBlock
      capBuffer := dep.capBuffer
      speakerLead := fun _ => dep.speakerLead }
  let params := deriveParams cfg dep.lookahead w tkn
  let kn := tkn.toEvalKnobs params.tick
  let dt := dep.outBlock.toFloat / dep.rate
  let (Lstar0, _) := optimalLevelGrid dep w kn rc0 false
  let rc := rc0
  -- True hidden host clock offsets (±500 s!) & skews for sender (0) and remote speakers (1, 2)
  let (offG0, r) := r0.nextNormal
  let (offG1, r) := r.nextNormal
  let (offG2, r) := r.nextNormal
  let initClk0 := 500.0 * offG0
  let initClk1 := 500.0 * offG1
  let initClk2 := 500.0 * offG2
  let (sk0, r) := r.nextNormal
  let (sk1, r) := r.nextNormal
  let (sk2, r) := r.nextNormal
  let r0s := clampLogRateK (rc.hostSkewStd * sk0)
  let r1s := clampLogRateK (rc.hostSkewStd * sk1)
  let r2s := clampLogRateK (rc.hostSkewStd * sk2)
  let (gs1, r) := r.nextNormal
  let (gs2, r) := r.nextNormal
  let sp1 := sigmoidK (rc.splitSpread * gs1)
  let sp2 := sigmoidK (rc.splitSpread * gs2)
  let fwd1 := sp1 * rc.baseRtt + rc.txNicS + rc.rxNicR
  let bwd1 := (1.0 - sp1) * rc.baseRtt + rc.txNicR + rc.rxNicS
  let fwd2 := sp2 * rc.baseRtt + rc.txNicS + rc.rxNicR
  let bwd2 := (1.0 - sp2) * rc.baseRtt + rc.txNicR + rc.rxNicS
  let (bph1, r) := r.nextUniform
  let (bph2, r) := r.nextUniform
  let qHostS : CoxQueue := ⟨0.0, rc.hostPauseRhoS, rc.hostPauseWS, rc.hostPauseM1S, rc.hostPauseM2S⟩
  let qHost1 : CoxQueue := ⟨0.0, rc.hostPauseRhoR, rc.hostPauseWR, rc.hostPauseM1R, rc.hostPauseM2R⟩
  let qHost2 : CoxQueue := ⟨0.0, rc.hostPauseRhoR, rc.hostPauseWR, rc.hostPauseM1R, rc.hostPauseM2R⟩
  let qMedS  : CoxQueue := ⟨0.0, rc.medStormRhoS, rc.medStormWS, rc.medStormM1S, rc.medStormM2S⟩
  let qCh    : CoxQueue := ⟨0.0, rc.chStormRho, rc.chStormW, rc.chStormM1, rc.chStormM2⟩
  let qLp1   : CoxQueue := ⟨0.0, rc.linkPauseRho, rc.linkPauseW, rc.linkPauseM1, rc.linkPauseM2⟩
  let qLp2   : CoxQueue := ⟨0.0, rc.linkPauseRho, rc.linkPauseW, rc.linkPauseM1, rc.linkPauseM2⟩
  let qOut1  : CoxQueue := ⟨0.0, rc.outageRho, rc.outageW, rc.outageM1, rc.outageM2⟩
  let qOut2  : CoxQueue := ⟨0.0, rc.outageRho, rc.outageW, rc.outageM1, rc.outageM2⟩
  let qHol1  : CoxQueue := ⟨0.0, rc.macHolRho, 0.5, rc.macHolM, rc.macHolM⟩
  let qHol2  : CoxQueue := ⟨0.0, rc.macHolRho, 0.5, rc.macHolM, rc.macHolM⟩
  let warm := 1200
  let capD := dep.capBlock.toFloat / dep.rate
  let phiW := Float.exp (-dt / 300.0)
  let sigW := Float.sqrt (1.0 - phiW * phiW)
  Id.run do
    let mut stR := r
    let mut curRc := rc0
    let mut Lstar := Lstar0
    let mut qHS := qHostS; let mut qH1 := qHost1; let mut qH2 := qHost2
    let mut qMS := qMedS; let mut qC := qCh
    let mut qL1 := qLp1; let mut qL2 := qLp2
    let mut qO1 := qOut1; let mut qO2 := qOut2
    let mut qM1 := qHol1; let mut qM2 := qHol2
    let mut wand0 := 0.0; let mut wand1 := 0.0; let mut wand2 := 0.0
    let mut clk0 := initClk0; let mut clk1 := initClk1; let mut clk2 := initClk2
    let mut rate0 := Float.exp r0s; let mut rate1 := Float.exp r1s; let mut rate2 := Float.exp r2s
    -- Exact Lean `AlgState` per host + scheduled timer readings + FEC tables + in-flight queue
    let mut stH0 : AlgState (Fin 3) 2 Float := AlgState.init tkn.latGrid
    let mut stH1 : AlgState (Fin 3) 2 Float := AlgState.init tkn.latGrid
    let mut stH2 : AlgState (Fin 3) 2 Float := AlgState.init tkn.latGrid
    let mut tmr0 : Option Float := none
    let mut tmr1 : Option Float := none
    let mut tmr2 : Option Float := none
    let mut fec1 : Array (Nat × List Nat) := #[]
    let mut fec2 : Array (Nat × List Nat) := #[]
    let mut inFlight : Array InFlightMsg := #[]
    -- Objective accumulators (oracle vs EXACT `UnifiedAlgKernel` candidate)
    let mut prevOr1 := false; let mut prevOr2 := false
    let mut orMiss := 0.0; let mut orDisc := 0.0
    let mut orLat := 0.0; let mut orTrk := 0.0
    let mut prevPlay1 : Option (Nat × Float) := none
    let mut prevPlay2 : Option (Nat × Float) := none
    let mut prevSpd1 : Option Float := none
    let mut prevSpd2 : Option Float := none
    let mut caMissSamps : Float := 0.0; let mut caDiscCnt : Float := 0.0
    let mut caRoughSum : Float := 0.0
    let mut caLatSum : Float := 0.0; let mut caTrkSum : Float := 0.0
    let mut caSyncSum : Float := 0.0; let mut syncErrSqSum : Float := 0.0
    let mut measBlks : Nat := 0
    for i in [:warm + nBlocks] do
      let t := i.toFloat * dt
      -- Live Poisson regime switches every 100 blocks (0.5 s granularity)
      if i > warm && i % 100 == 0 then
        let swDt := 100.0 * dt
        let (uH, st1) := stR.nextUniform; stR := st1
        let (uL, st1) := stR.nextUniform; stR := st1
        let (uC, st1) := stR.nextUniform; stR := st1
        let (uT, st1) := stR.nextUniform; stR := st1
        let swH := uH < 1.0 - Float.exp (-curRc.swRateHost * swDt)
        let swL := uL < 1.0 - Float.exp (-curRc.swRateLink * swDt)
        let swC := uC < 1.0 - Float.exp (-curRc.swRateCh * swDt)
        let swT := uT < 1.0 - Float.exp (-curRc.swRateTarget * swDt)
        if swH || swL || swC || swT then
          let (rcNew, st1) := redrawRegime curRc stR swH swL swC swT
          curRc := rcNew; stR := st1
          qHS := { qHS with rho := curRc.hostPauseRhoS, w := curRc.hostPauseWS
                            m1 := curRc.hostPauseM1S, m2 := curRc.hostPauseM2S }
          qH1 := { qH1 with rho := curRc.hostPauseRhoR, w := curRc.hostPauseWR
                            m1 := curRc.hostPauseM1R, m2 := curRc.hostPauseM2R }
          qH2 := { qH2 with rho := curRc.hostPauseRhoR, w := curRc.hostPauseWR
                            m1 := curRc.hostPauseM1R, m2 := curRc.hostPauseM2R }
          qMS := { qMS with rho := curRc.medStormRhoS, w := curRc.medStormWS
                            m1 := curRc.medStormM1S, m2 := curRc.medStormM2S }
          qC  := { qC  with rho := curRc.chStormRho, w := curRc.chStormW
                            m1 := curRc.chStormM1, m2 := curRc.chStormM2 }
          qL1 := { qL1 with rho := curRc.linkPauseRho, w := curRc.linkPauseW
                            m1 := curRc.linkPauseM1, m2 := curRc.linkPauseM2 }
          qL2 := { qL2 with rho := curRc.linkPauseRho, w := curRc.linkPauseW
                            m1 := curRc.linkPauseM1, m2 := curRc.linkPauseM2 }
          qO1 := { qO1 with rho := curRc.outageRho, w := curRc.outageW
                            m1 := curRc.outageM1, m2 := curRc.outageM2 }
          qO2 := { qO2 with rho := curRc.outageRho, w := curRc.outageW
                            m1 := curRc.outageM1, m2 := curRc.outageM2 }
          Lstar := (optimalLevelGrid dep w kn curRc false).1
      -- Smooth OU clock wander update
      let (z0, st1) := stR.nextNormal; stR := st1
      let (z1, st1) := stR.nextNormal; stR := st1
      let (z2, st1) := stR.nextNormal; stR := st1
      wand0 := phiW * wand0 + sigW * z0
      wand1 := phiW * wand1 + sigW * z1
      wand2 := phiW * wand2 + sigW * z2
      let lr0 := clampLogRateK (r0s + curRc.hostWanderAmp * Float.tanh wand0)
      let lr1 := clampLogRateK (r1s + curRc.hostWanderAmp * Float.tanh wand1)
      let lr2 := clampLogRateK (r2s + curRc.hostWanderAmp * Float.tanh wand2)
      rate0 := Float.exp lr0; rate1 := Float.exp lr1; rate2 := Float.exp lr2
      clk0 := clk0 + rate0 * dt
      clk1 := clk1 + rate1 * dt
      clk2 := clk2 + rate2 * dt
      let jitTot := curRc.pktJitScale + curRc.ownJitScale + curRc.txJitScaleS + curRc.rxJitScaleR
      let pMac1 := curRc.macFailQuiet
      let pMac5 := pMac1 * pMac1 * pMac1 * pMac1 * pMac1
      let (qHS', st1) := qHS.step dt stR; qHS := qHS'; stR := st1
      let (qH1', st1) := qH1.step dt stR; qH1 := qH1'; stR := st1
      let (qH2', st1) := qH2.step dt stR; qH2 := qH2'; stR := st1
      let (qMS', st1) := qMS.step dt stR; qMS := qMS'; stR := st1
      let (qC',  st1) := qC.step dt stR;  qC  := qC';  stR := st1
      let (qL1', st1) := qL1.step dt stR; qL1 := qL1'; stR := st1
      let (qL2', st1) := qL2.step dt stR; qL2 := qL2'; stR := st1
      let (qO1', st1) := qO1.step dt stR; qO1 := qO1'; stR := st1
      let (qO2', st1) := qO2.step dt stR; qO2 := qO2'; stR := st1
      let (qM1', st1) := qM1.step dt stR; qM1 := qM1'; stR := st1
      let (qM2', st1) := qM2.step dt stR; qM2 := qM2'; stR := st1
      let bcn1 := curRc.beaconAmp * curRc.beaconPer *
        (1.0 - WorldScalar.fract (t / curRc.beaconPer + bph1))
      let bcn2 := curRc.beaconAmp * curRc.beaconPer *
        (1.0 - WorldScalar.fract (t / curRc.beaconPer + bph2))
      -- Helper: transmit outbound `sends` from `src` over `UnifiedWorld` links at true time `tSend`
      let enqueueSends (tSend : Float) (src : Fin 3)
          (sends : List (Fin 3 × AlgMsg (Fin 3) 2 Float × Option (Nat × Nat)))
          (q : Array InFlightMsg) (rng : Rng) : Array InFlightMsg × Rng :=
        Id.run do
          let mut qOut := q
          let mut rg := rng
          for (dst, msg, sym?) in sends do
            if src == dst then continue
            let isLink1 := (src == 0 && dst == 1) || (src == 1 && dst == 0)
            let isLink2 := (src == 0 && dst == 2) || (src == 2 && dst == 0)
            let isFwd := src == 0
            let qOutL := if isLink1 then qO1.q else if isLink2 then qO2.q else 0.5 * (qO1.q + qO2.q)
            let (uD, rg1) := rg.nextUniform; rg := rg1
            let (uM, rg1) := rg.nextUniform; rg := rg1
            let dropped := qOutL > 0.0 || uD < curRc.dropProb || uM < pMac5
            if !dropped then
              let (pj, rg1) := rg.nextExp jitTot; rg := rg1
              let (mE, rg1) := rg.nextExp curRc.macRetrySlot; rg := rg1
              let macD := macRetryBackoffK pMac1 uM * mE
              let baseD :=
                if isLink1 then (if isFwd then fwd1 else bwd1)
                else if isLink2 then (if isFwd then fwd2 else bwd2)
                else curRc.baseRtt * 0.5
              let qSrc := if src == 0 then qHS.q else if src == 1 then qH1.q else qH2.q
              let qDst := if dst == 0 then qHS.q else if dst == 1 then qH1.q else qH2.q
              let qLp := if isLink1 then qL1.q else if isLink2 then qL2.q else 0.0
              let qHol := if isLink1 then qM1.q else if isLink2 then qM2.q else 0.0
              let bcn := if isLink1 then bcn1 else if isLink2 then bcn2 else 0.0
              let dTot := baseD + qSrc + qDst + qLp + qHol
                + curRc.stormCoupS * qMS.q + curRc.chCoup * qC.q + bcn + pj + macD
              qOut := qOut.push ⟨tSend + dTot, src, dst, msg, sym?⟩
          (qOut, rg)
      -- 1. Deliver all in-flight network messages arriving in `(t - dt, t]`
      let mut stillInFlight : Array InFlightMsg := #[]
      let mut newlySent : Array (Float × Fin 3 ×
          List (Fin 3 × AlgMsg (Fin 3) 2 Float × Option (Nat × Nat))) := #[]
      for m in inFlight do
        if m.tArr ≤ t then
          let dtBack := t - m.tArr
          let readAt :=
            if m.dst == 0 then clk0 - rate0 * dtBack
            else if m.dst == 1 then clk1 - rate1 * dtBack
            else clk2 - rate2 * dtBack
          let mut brought : List Nat := []
          if let some (g, s) := m.sym? then
            if m.dst == 1 then
              let (f1', fr) := fecRecordSymbol params.fecK cfg.capBlock fec1 g s
              fec1 := f1'; brought := fr
            else if m.dst == 2 then
              let (f2', fr) := fecRecordSymbol params.fecK cfg.capBlock fec2 g s
              fec2 := f2'; brought := fr
          let ev : AlgEvent (Fin 3) 2 Float :=
            ⟨readAt, .received m.src m.msg brought readAt⟩
          if m.dst == 0 then
            let (st', act) := stepHost cfg params 0 stH0 ev
            stH0 := st'
            if let some nt := act.timers.head? then tmr0 := some nt
            if !act.sends.isEmpty then newlySent := newlySent.push (m.tArr, 0, act.sends)
          else if m.dst == 1 then
            let (st', act) := stepHost cfg params 1 stH1 ev
            stH1 := st'
            if let some nt := act.timers.head? then tmr1 := some nt
            if !act.sends.isEmpty then newlySent := newlySent.push (m.tArr, 1, act.sends)
          else
            let (st', act) := stepHost cfg params 2 stH2 ev
            stH2 := st'
            if let some nt := act.timers.head? then tmr2 := some nt
            if !act.sends.isEmpty then newlySent := newlySent.push (m.tArr, 2, act.sends)
        else
          stillInFlight := stillInFlight.push m
      inFlight := stillInFlight
      for (ts, src, ss) in newlySent do
        let (q', rg') := enqueueSends ts src ss inFlight stR
        inFlight := q'; stR := rg'
      -- 2. Fire due host timers (`tmr_h ≤ clk_h`) at exact true firing time `tFire`
      if let some tr := tmr0 then
        if tr ≤ clk0 then
          let tFire := t - (clk0 - tr) / rate0
          let (st', act) := stepHost cfg params 0 stH0 ⟨tr, .timer⟩
          stH0 := st'; tmr0 := act.timers.head?
          let (q', rg') := enqueueSends tFire 0 act.sends inFlight stR
          inFlight := q'; stR := rg'
      if let some tr := tmr1 then
        if tr ≤ clk1 then
          let tFire := t - (clk1 - tr) / rate1
          let (st', act) := stepHost cfg params 1 stH1 ⟨tr, .timer⟩
          stH1 := st'; tmr1 := act.timers.head?
          let (q', rg') := enqueueSends tFire 1 act.sends inFlight stR
          inFlight := q'; stR := rg'
      if let some tr := tmr2 then
        if tr ≤ clk2 then
          let tFire := t - (clk2 - tr) / rate2
          let (st', act) := stepHost cfg params 2 stH2 ⟨tr, .timer⟩
          stH2 := st'; tmr2 := act.timers.head?
          let (q', rg') := enqueueSends tFire 2 act.sends inFlight stR
          inFlight := q'; stR := rg'
      -- 3. Capture handover on sender (host 0)
      let (zDev0, st1) := stR.nextNormal; stR := st1
      let devNoise := curRc.devQuantStep * 0.5 + curRc.devRepStd
      let capFrames : List (Nat × Float) :=
        if qHS.q < dep.capBuffer.toFloat * capD then
          (List.range dep.capBlock).map fun j => (i * dep.capBlock + j, curRc.targetLat)
        else []
      let capRep := clk0 - capD + devNoise * zDev0
      let (st0', act0) := stepHost cfg params 0 stH0 ⟨clk0, .handed capFrames capRep⟩
      stH0 := st0'
      if let some nt := act0.timers.head? then tmr0 := some nt
      let (q', rg') := enqueueSends t 0 act0.sends inFlight stR
      inFlight := q'; stR := rg'
      -- 4. Speaker playback callbacks on remote hosts 1 (r=0) and 2 (r=1)
      let (zDev1, st1) := stR.nextNormal; stR := st1
      let (zDev2, st1) := stR.nextNormal; stR := st1
      let (cb1, st1) := stR.nextExp curRc.devCbScaleR; stR := st1
      let (cb2, st1) := stR.nextExp curRc.devCbScaleR; stR := st1
      let xrun1 := qH1.q + cb1 >= dep.speakerLead
      let xrun2 := qH2.q + cb2 >= dep.speakerLead
      let outs := (List.range dep.outBlock).map fun j => i * dep.outBlock + j
      let mut plays1 : List (Nat × Float) := []
      if !xrun1 then
        let rep1 := clk1 + dep.speakerLead + devNoise * zDev1
        let (st1', act1) := stepHost cfg params 1 stH1 ⟨clk1, .asked ⟨0, by decide⟩ outs rep1⟩
        stH1 := st1'
        if let some nt := act1.timers.head? then tmr1 := some nt
        plays1 := act1.plays
      let mut plays2 : List (Nat × Float) := []
      if !xrun2 then
        let rep2 := clk2 + dep.speakerLead + devNoise * zDev2
        let (st2', act2) := stepHost cfg params 2 stH2 ⟨clk2, .asked ⟨1, by decide⟩ outs rep2⟩
        stH2 := st2'
        if let some nt := act2.timers.head? then tmr2 := some nt
        plays2 := act2.plays
      -- 5. Score clairvoyant oracle AND exact `Objectives.lean` costs of `plays1, plays2`
      if i >= warm then
        -- Oracle causal delivery check
        let (pj1, st1) := stR.nextExp jitTot; stR := st1
        let (pj2, st1) := stR.nextExp jitTot; stR := st1
        let (uD1, st1) := stR.nextUniform; stR := st1
        let (uD2, st1) := stR.nextUniform; stR := st1
        let (uD1b, st1) := stR.nextUniform; stR := st1
        let (uD2b, st1) := stR.nextUniform; stR := st1
        let (uM1, st1) := stR.nextUniform; stR := st1
        let (uM2, st1) := stR.nextUniform; stR := st1
        let (mE1, st1) := stR.nextExp curRc.macRetrySlot; stR := st1
        let (mE2, st1) := stR.nextExp curRc.macRetrySlot; stR := st1
        let dNet1 := capD + dt + dep.speakerLead + fwd1 + qHS.q + qL1.q + qM1.q + qH1.q
          + curRc.stormCoupS * qMS.q + curRc.chCoup * qC.q + bcn1 + pj1
          + macRetryBackoffK pMac1 uM1 * mE1
        let dNet2 := capD + dt + dep.speakerLead + fwd2 + qHS.q + qL2.q + qM2.q + qH2.q
          + curRc.stormCoupS * qMS.q + curRc.chCoup * qC.q + bcn2 + pj2
          + macRetryBackoffK pMac1 uM2 * mE2
        let retxD := tkn.retxRttMult * curRc.baseRtt + capD
        let lost1a := qO1.q > 0.0 || uD1 < curRc.dropProb || uM1 < pMac5
        let lost2a := qO2.q > 0.0 || uD2 < curRc.dropProb || uM2 < pMac5
        let dEff1 := if qO1.q > 0.0 then
            if uD1b < curRc.dropProb + pMac5 then 1e9 else dNet1 + qO1.q + retxD
          else if lost1a then
            if uD1b < curRc.dropProb + pMac5 then 1e9 else dNet1 + retxD
          else dNet1
        let dEff2 := if qO2.q > 0.0 then
            if uD2b < curRc.dropProb + pMac5 then 1e9 else dNet2 + qO2.q + retxD
          else if lost2a then
            if uD2b < curRc.dropProb + pMac5 then 1e9 else dNet2 + retxD
          else dNet2
        let okOr1 := (!xrun1) && dEff1 ≤ Lstar
        let okOr2 := (!xrun2) && dEff2 ≤ Lstar
        orMiss := orMiss + ((if okOr1 then 0.0 else 1.0) + (if okOr2 then 0.0 else 1.0)) / 2.0
        orDisc := orDisc + ((if prevOr1 && !okOr1 then 1.0 else 0.0)
          + (if prevOr2 && !okOr2 then 1.0 else 0.0)) / 2.0
        orLat := orLat + ((if okOr1 then Lstar else 0.0) + (if okOr2 then Lstar else 0.0)) / 2.0
        let orTrk1 := if okOr1 then
          (Lstar - curRc.targetLat) * (Lstar - curRc.targetLat) else 0.0
        let orTrk2 := if okOr2 then
          (Lstar - curRc.targetLat) * (Lstar - curRc.targetLat) else 0.0
        orTrk := orTrk + (orTrk1 + orTrk2) / 2.0
        prevOr1 := okOr1; prevOr2 := okOr2
        -- Score EXACT `UnifiedAlgKernel` outputs `plays1` and `plays2` via `Objectives.lean`
        let scoreBlock (plays : List (Nat × Float)) (prevP : Option (Nat × Float))
            (prevSpd : Option Float) :
            Option (Nat × Float) × Option Float × Float × Float × Float × Option Float :=
          Id.run do
            let mut pp := prevP
            let mut ps := prevSpd
            let mut miss : Float := 0.0
            let mut disc : Float := 0.0
            let mut rough : Float := 0.0
            let mut midLat : Option Float := none
            let midK := i * dep.outBlock + dep.outBlock / 2
            let mut rem := plays
            for k in outs do
              match rem with
              | (kp, y) :: rest =>
                  if kp == k then
                    rem := rest
                    if k == midK then
                      let tOutK := t + dep.speakerLead + (k - i * dep.outBlock).toFloat / dep.rate
                      let tCapY := y / dep.rate
                      midLat := some (tOutK - tCapY)
                    match pp with
                    | some (kLast, xLast) =>
                        let gap := k - kLast - 1
                        let dy := y - xLast
                        if gap == 0 && 0.0 < dy && dy < 2.0 then
                          let spd := dy
                          if let some sOld := ps then
                            rough := rough + (spd - sOld) * (spd - sOld) * dep.rate
                          ps := some spd
                        else
                          disc := disc + 1.0
                          let skipF := Float.floor (dy - 1.0) - gap.toFloat
                          let dupF := Float.floor (1.0 - dy)
                          if skipF > 0.0 then miss := miss + skipF
                          if dupF > 0.0 then miss := miss + dupF
                          ps := none
                    | none => ps := none
                    pp := some (k, y)
                  else
                    miss := miss + 1.0
                    if let some (kLast, _) := pp then
                      if kLast + 1 == k then disc := disc + 1.0
                    ps := none
              | [] =>
                  miss := miss + 1.0
                  if let some (kLast, _) := pp then
                    if kLast + 1 == k then disc := disc + 1.0
                  ps := none
            (pp, ps, miss, disc, rough, midLat)
        let (pp1, ps1, m1, d1, rg1, lat1?) := scoreBlock plays1 prevPlay1 prevSpd1
        let (pp2, ps2, m2, d2, rg2, lat2?) := scoreBlock plays2 prevPlay2 prevSpd2
        prevPlay1 := pp1; prevSpd1 := ps1
        prevPlay2 := pp2; prevSpd2 := ps2
        caMissSamps := caMissSamps + 0.5 * (m1 + m2)
        caDiscCnt := caDiscCnt + 0.5 * (d1 + d2)
        caRoughSum := caRoughSum + 0.5 * (rg1 + rg2)
        let l1 := lat1?.getD 0.0
        let l2 := lat2?.getD 0.0
        caLatSum := caLatSum + 0.5 * (l1 + l2)
        let trk1 := match lat1? with
          | some l => (l - curRc.targetLat) * (l - curRc.targetLat) | none => 0.0
        let trk2 := match lat2? with
          | some l => (l - curRc.targetLat) * (l - curRc.targetLat) | none => 0.0
        caTrkSum := caTrkSum + 0.5 * (trk1 + trk2)
        match lat1?, lat2? with
        | some a, some b => caSyncSum := caSyncSum + 0.25 * (a - b) * (a - b)
        | _, _ => pure ()
        let estOff1 := offsetFromSender cfg 1 stH1 clk1
        let estOff2 := offsetFromSender cfg 2 stH2 clk2
        let e1 := estOff1 - (clk1 - clk0)
        let e2 := estOff2 - (clk2 - clk0)
        syncErrSqSum := syncErrSqSum + 0.5 * (e1 * e1 + e2 * e2)
        measBlks := measBlks + 1
    let nF := (max 1 measBlks).toFloat
    let dur := nF * dt
    let rOut := dep.rate
    let e2k := Float.exp (2.0 * maxClockLogRateK)
    let em2k := Float.exp (-2.0 * maxClockLogRateK)
    let stepSpan := (1.0 + kn.speedBound) * e2k - (1.0 - kn.speedBound) * em2k
    let jCap := stepSpan * stepSpan * rOut
    let orDiscRate := orDisc / dur
    let orC : CostVec Float :=
      { sync := 0.0, latency := orLat / nF, tracking := orTrk / nF
        roughness := jCap * orDiscRate, missed := rOut * (orMiss / nF)
        discontinuities := orDiscRate }
    let caC : CostVec Float :=
      { sync := caSyncSum / nF, latency := caLatSum / nF, tracking := caTrkSum / nF
        roughness := caRoughSum / dur, missed := caMissSamps / dur
        discontinuities := caDiscCnt / dur }
    ({ oracle := orC, candidate := caC
       candSyncRms := Float.sqrt (syncErrSqSum / nF)
       candLevel := assocGet stH0.levels ⟨0, by decide⟩ 0.0 }, stR)

/-! ## Formatting & Reporting Helpers -/

def fmtF (x : Float) (dec : Nat := 3) : String :=
  if x.isNaN then "NaN"
  else if x.isInf then "Inf"
  else
    let neg := x < 0.0
    let ax := Float.abs x
    let mult := (Nat.pow 10 dec).toFloat
    let scaled := (ax * mult + 0.5).toUInt64.toNat
    let p := Nat.pow 10 dec
    let ip := scaled / p
    let fp := scaled % p
    let fpStr := toString fp
    let pad := String.ofList (List.replicate (dec - fpStr.length) '0')
    (if neg then "-" else "") ++ toString ip ++ (if dec > 0 then "." ++ pad ++ fpStr else "")

def runWeightProfile (label : String) (dep : EvalDep Float) (w : EvalWeights Float)
    (tkn : TightKnobs Float) : IO Unit := do
  let cfg : AlgConfig (Fin 3) 2 Float :=
    { rate := dep.rate, sender := 0, host := fun r => if r.val == 0 then 1 else 2
      device := fun r => r, messages := 2000, frames := 500000
      devBlockSize := fun _ => dep.outBlock, capBuffer := dep.capBuffer
      speakerLead := fun _ => dep.speakerLead }
  let kn := tkn.toEvalKnobs (deriveParams cfg dep.lookahead w tkn).tick
  let sil := silenceCost dep w
  IO.println s!"\n=== Weight Profile: {label} (Silence = {fmtF sil 1}) ==="
  IO.println "  Macro-cell sweep (U_stat=renewal, U_blind=U_stat+ERM/switch regret):"
  IO.println ("  wn   | L*(ms) | eSync(ms) |  F_cert  |  U_stat  | U_s/F  |" ++
    " U_blind  | Sim_Or   | Sim_Exact | 2Ub/Sil")
  let cells : List Float := [-1.5, -1.0, -0.5, 0.0, 0.5, 1.0, 1.5, 2.0, 2.5, 3.0]
  let mut rng : Rng := ⟨42⟩
  for wn in cells do
    let rcHi := medianRegimeCell wn wn wn wn wn 10.0
    let rcMed := medianRegimeCell wn wn wn wn wn 0.0
    let (Lopt, uStatVec) := optimalLevelGrid dep w kn rcHi false
    let (_, uBlindVec) := optimalLevelGrid dep w kn rcHi true
    let fVec := cellLowerBound dep w kn rcMed
    let uStat := uStatVec.weightedSum w
    let uBlind := uBlindVec.weightedSum w
    let fVal := fVec.weightedSum w
    let eSync := syncRmsUpper kn rcHi
    let (sim, rng1) := simulateCell dep w tkn rcMed 2400 rng
    rng := rng1
    let sOr := sim.oracle.weightedSum w
    let sCa := sim.candidate.weightedSum w
    let ratio := if fVal > 1e-12 then uStat / fVal else 0.0
    let rowA := s!"  {fmtF wn 1} | {fmtF (Lopt * 1000.0) 1} | {fmtF (eSync * 1000.0) 3}"
    let rowB := s!" | {fmtF fVal 2} | {fmtF uStat 2} | {fmtF ratio 2}x"
    let rowC := s!" | {fmtF uBlind 2} | {fmtF sOr 2} | {fmtF sCa 2} | {fmtF (2.0 * uBlind / sil) 4}"
    IO.println (rowA ++ rowB ++ rowC)
  let nAn := 2000
  let mut uStatSum := CostVec.zero (K := Float)
  let mut uBlindSum := CostVec.zero (K := Float)
  let mut fSum := CostVec.zero (K := Float)
  for _ in List.range nAn do
    let (rcHi, rng1) := sampleRegimeCell rng none true
    let (rcLo, rng2) := sampleRegimeCell rng1 none false
    rng := rng2
    let (_, uSVec) := optimalLevelGrid dep w kn rcHi false
    let (_, uBVec) := optimalLevelGrid dep w kn rcHi true
    let fVec := cellLowerBound dep w kn rcLo
    uStatSum := uStatSum.add uSVec
    uBlindSum := uBlindSum.add uBVec
    fSum := fSum.add fVec
  let uStatMean := uStatSum.scale (1.0 / nAn.toFloat)
  let uBlindMean := uBlindSum.scale (1.0 / nAn.toFloat)
  let fMean := fSum.scale (1.0 / nAn.toFloat)
  let nSim := 12
  let mut sOrSum := CostVec.zero (K := Float)
  let mut sCaSum := CostVec.zero (K := Float)
  for _ in List.range nSim do
    let (rc, rng1) := sampleRegimeCell rng none false
    let (sim, rng2) := simulateCell dep w tkn rc 2000 rng1
    rng := rng2
    sOrSum := sOrSum.add sim.oracle
    sCaSum := sCaSum.add sim.candidate
  let sOrMean := sOrSum.scale (1.0 / nSim.toFloat)
  let sCaMean := sCaSum.scale (1.0 / nSim.toFloat)
  let uSTot := uStatMean.weightedSum w
  let uBTot := uBlindMean.weightedSum w
  let fTot := fMean.weightedSum w
  let oTot := sOrMean.weightedSum w
  let cTot := sCaMean.weightedSum w
  let fDen := if fTot > 1e-12 then fTot else 1.0
  let fmtObj (tag : String) (v : CostVec Float) : String :=
    let a := s!"  Per-objective {tag} (weighted): sync={fmtF (w.sync * v.sync) 2}, "
    let b := s!"lat={fmtF (w.latency * v.latency) 2}, trk={fmtF (w.tracking * v.tracking) 2}, "
    let c := s!"rough={fmtF (w.roughness * v.roughness) 2}, "
    let d := s!"miss={fmtF (w.missed * v.missed) 2}, " ++
      s!"disc={fmtF (w.discontinuities * v.discontinuities) 2}"
    a ++ b ++ c ++ d
  IO.println s!"  --- Full-Prior Unconditional Expectation (N_an={nAn}, N_sim={nSim}) ---"
  let totA := s!"  Total: F_cert={fmtF fTot 2} | U_stat={fmtF uSTot 2} ({fmtF (uSTot/fDen) 2}x F)"
  let totB := s!" | U_blind={fmtF uBTot 2} ({fmtF (uBTot/fDen) 2}x F)"
  let totC := s!" | Sim_Or={fmtF oTot 2} | Sim_Exact={fmtF cTot 2}" ++
    s!" | 2Ub/Sil={fmtF (2.0 * uBTot / sil) 5}"
  IO.println (totA ++ totB ++ totC)
  IO.println (fmtObj "U_stat " uStatMean)
  IO.println (fmtObj "U_blind" uBlindMean)
  IO.println (fmtObj "F_cert " fMean)
  IO.println (fmtObj "Sim_Ext" sCaMean)

def main (args : List String) : IO Unit := do
  -- Standard 3-host, 2-remote-speaker networked deployment (48 kHz, 5 ms blocks, 500 ms buffer)
  let dep : EvalDep Float :=
    { numHosts := 3, numSpeakers := 2, rate := 48000.0
      capBlock := 240, outBlock := 240, capBuffer := 100
      speakerLead := 0.015, lookahead := 2 }
  -- Sane, Rust-portable knobs passed identically to `UnifiedAlgKernel` & `UnifiedBoundKernel`
  let tkn : TightKnobs Float :=
    { maxLat := 2.0, syncWin := 15.0, syncUpdatePeriod := 1.0, maxReplyLag := 0.5
      ctrlMsgsCap := 22, devWinHalf := 40, devClampTol := 0.025
      ermRoundDur := 10.0, ermWindow := 2, latGrid := 100
      bayesMargin := 0.35, bayesShrink := 0.9, bayesRttWeight := 0.55
      bayesMinZ := -2.5, bayesMaxZ := 3.5, jitCap := 0.2, rttFloor := 5e-5
      fecK := 8, fecHighNacks := 4, fecLowNackInv := 100
      retxCooldown := 0.1, retxPace := 0.02, retxRttMult := 2.5
      delayPad := 0.002, lqrClampDur := 0.05, lqrGateFrac := 1.0 / 3.0, speedBound := 1.0 / 1200.0 }
  if args.contains "--diag" then
    let w : EvalWeights Float := ⟨1.0, 1.0, 1.0, 1.0, 1.0, 1.0⟩
    let mut rng : Rng := ⟨42⟩
    for wn in ([-1.5, -1.0, -0.5, 0.0, 0.5, 1.0] : List Float) do
      let rc := medianRegimeCell wn wn wn wn wn 0.0
      let (sim, rng1) := simulateCell dep w tkn rc 2000 rng
      rng := rng1
      let c := sim.candidate
      IO.println (s!"wn={fmtF wn 1} miss={fmtF c.missed 1} lat={fmtF c.latency 3} " ++
        s!"sync={fmtF c.sync 6} disc={fmtF c.discontinuities 2} rough={fmtF c.roughness 1} " ++
        s!"syncRms={fmtF (sim.candSyncRms * 1000.0) 3}ms lvl={fmtF (sim.candLevel * 1000.0) 1}ms")
    return
  IO.println "================================================================================="
  IO.println "Unisono UnifiedWorld Canonical Lean Evaluator & EXACT UnifiedAlgKernel Simulator"
  let depStr := s!"Deployment: H={dep.numHosts}, R={dep.numSpeakers} remote, " ++
    s!"rate={fmtF dep.rate 0} Hz, block={dep.outBlock} (5ms), " ++
    s!"lead={fmtF (dep.speakerLead * 1000.0) 1}ms"
  let knStr := s!"Knobs: maxLat={fmtF tkn.maxLat 2}s, syncWin={fmtF tkn.syncWin 1}s, " ++
    s!"ctrlCap={tkn.ctrlMsgsCap}/s, upd={fmtF tkn.syncUpdatePeriod 1}s, " ++
    s!"u={fmtF (tkn.speedBound * 10000.0) 2}e-4"
  IO.println depStr
  IO.println knStr
  IO.println "================================================================================="
  -- Sweep 4 physically distinct parametric weight profiles (NEVER hardcoded to one weight vector)
  runWeightProfile "Unit (1, 1, 1, 1, 1, 1)" dep
    ⟨1.0, 1.0, 1.0, 1.0, 1.0, 1.0⟩ tkn
  runWeightProfile "Multi-room Hi-Fi Sync (c.sync = 5e7 -> 1ms RMS ~= 0.1% audio drop)" dep
    ⟨5.0e7, 10.0, 100.0, 1.0, 1.0, 1.0⟩ tkn
  runWeightProfile "Low-Latency Live (c.latency = 2000, c.sync = 1e7)" dep
    ⟨1.0e7, 2000.0, 100.0, 1.0, 1.0, 1.0⟩ tkn
  runWeightProfile "Lip-Sync Tracking (c.tracking = 5e4, c.sync = 1e7)" dep
    ⟨1.0e7, 10.0, 5.0e4, 1.0, 1.0, 1.0⟩ tkn
