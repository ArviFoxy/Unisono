/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
import Unisono.Spec.Models.UnifiedWorldKernel
import Unisono.Solutions.Adaptive.UnifiedBoundKernel

/-!
# Canonical Native Lean Simulator and Bound Evaluator (`unified-eval`)

Single-source-of-truth executable evaluator for `UnifiedWorld` and the re-architected
renewal-reward + one-way-minimum sync bounds:
1. Imports `UnifiedWorldKernel` and `UnifiedBoundKernel` directly at `K = Float` (zero duplicated
   model constants, zero duplicated bound formulas, zero Python placeholders).
2. Evaluates `U_cert`, `F_cert`, and per-objective `U_cert / F_cert` across 10 macro cells and
   full-prior Monte Carlo draws over `unifiedMeasure`, for multiple parametric weight profiles.
3. Simulates `UnifiedWorld` discrete-event sample paths (clocks, regime-switched 2-phase Cox
   queues, OU GPs, beacons, dynamic base delay, jitter, MAC backoff/drops, ARQ1, device noise,
   and continuous one-way-minimum sync + hard-deadline playout) vs. a clairvoyant oracle, scoring
   all 6 canonical `Objectives.lean` costs.
-/

open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel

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

/-- Simulate a 3-host, 2-remote-speaker `UnifiedWorld` episode of `nBlocks` 5 ms blocks
WITH live Poisson regime switching (`swRateHost`, `swRateLink`, `swRateCh`, `swRateTarget`),
realistic device timestamp noise (`devQuantStep`, `devRepStd`, `devOutProbR`), and 2-band clock
wander, scoring all 6 `Objectives.lean` costs for BOTH:
1. The clairvoyant regime-aware oracle (knows true clocks + current regime's `Lstar`), AND
2. The **100% blind online** candidate policy (continuous two-half-window one-way-minimum + slope
   sync, blind Empirical-Bayes + ERM level selector, live `targetLat` tracking, median device
   timestamp filter, ARQ1, hard deadline `maxLat`). -/
def simulateCell (dep : EvalDep Float) (w : EvalWeights Float) (kn : EvalKnobs Float)
    (rc0 : RegimeCell Float) (nBlocks : Nat) (r0 : Rng) : SimResult × Rng :=
  let dt := dep.outBlock.toFloat / dep.rate
  let (Lstar0, _) := optimalLevelGrid dep w kn rc0 false
  let rc := rc0
  -- True hidden clock offsets & skews for sender (0) and remote speakers (1, 2)
  let (sk0, r) := r0.nextNormal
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
  let halfSyncBlks := max 1 ((kn.syncWin / 2.0) / dt).toUInt64.toNat
  let probeEvery := max 1 (kn.syncTick / dt).toUInt64.toNat
  let ermRoundBlks := max 1 ((kn.ermWindowDur / 2.0) / dt).toUInt64.toNat
  let gN := max 1 kn.latGrid
  let chooseBlindBayesErm (tgtLat minRttObs meanJitObs : Float)
      (hist : Array Nat) (tot : Nat) : Float :=
    let rttSafe := if minRttObs < 5e-5 then 5e-5 else minRttObs
    let jitSafe := if meanJitObs < 5e-5 then 5e-5 else meanJitObs
    let wnRtt := Float.log (rttSafe / 0.001) / 1.4
    let wnJit := Float.log (jitSafe / 0.00034) / 1.6
    let wnRaw := 0.55 * wnRtt + 0.45 * wnJit
    let wnHat := 0.90 * wnRaw + 0.35
    let wnClamped := if wnHat < -2.5 then -2.5 else if wnHat > 3.5 then 3.5 else wnHat
    let rcPred :=
      { medianRegimeCell wnClamped wnClamped 0.0 0.0 wnClamped 2.0 with
        targetLat := tgtLat }
    let eSyncPred := syncRmsUpper kn rcPred
    Id.run do
      let mut bestL := tgtLat
      let mut bestV := 1e30
      let mut cumLe : Nat := 0
      for j in [:gN + 1] do
        cumLe := cumLe + hist.getD j 0
        let frac := j.toFloat / gN.toFloat
        let L := kn.maxLat * frac * frac
        let pEmp := if tot == 0 then 0.0 else (tot - cumLe).toFloat / tot.toFloat
        let pPred := lateDeliveryProb dep kn rcPred L eSyncPred
        let pComb := if pEmp < pPred then pPred else pEmp
        let trk := (L - tgtLat) * (L - tgtLat)
        let v := w.latency * L + w.tracking * trk + w.missed * dep.rate * pComb
        if v < bestV then bestV := v; bestL := L
      bestL
  let bucketOf (d : Float) : Nat :=
    if d ≤ 0.0 then 0
    else if d ≥ kn.maxLat then gN + 1
    else
      let idx := Float.ceil (Float.sqrt (d / kn.maxLat) * gN.toFloat)
      min gN idx.toUInt64.toNat
  Id.run do
    let mut stR := r
    let mut curRc := rc0
    let mut Lstar := Lstar0
    let mut qHS := qHostS; let mut qH1 := qHost1; let mut qH2 := qHost2
    let mut qMS := qMedS; let mut qC := qCh
    let mut qL1 := qLp1; let mut qL2 := qLp2
    let mut qO1 := qOut1; let mut qO2 := qOut2
    let mut qM1 := qHol1; let mut qM2 := qHol2
    let mut curF1 := 1e9; let mut curB1 := 1e9; let mut curT1 := 0.0
    let mut prvF1 := 1e9; let mut prvB1 := 1e9; let mut prvT1 := 0.0
    let mut curF2 := 1e9; let mut curB2 := 1e9; let mut curT2 := 0.0
    let mut prvF2 := 1e9; let mut prvB2 := 1e9; let mut prvT2 := 0.0
    let mut syncAge := 0
    let mut offEst1 := 0.0; let mut slpEst1 := 0.0; let mut refT1 := 0.0
    let mut offEst2 := 0.0; let mut slpEst2 := 0.0; let mut refT2 := 0.0
    -- Smooth OU clock wander state (300 s timescale, ±hostWanderAmp)
    let mut wand0 := 0.0; let mut wand1 := 0.0; let mut wand2 := 0.0
    let mut clkOff1 := 0.0; let mut clkOff2 := 0.0
    let zeroHist := Array.replicate (gN + 1) 0
    let mut curH1 := zeroHist; let mut prvH1 := zeroHist; let mut curTot1 := 0; let mut prvTot1 := 0
    let mut curH2 := zeroHist; let mut prvH2 := zeroHist; let mut curTot2 := 0; let mut prvTot2 := 0
    let mut jitSum1 := 0.0; let mut jitCnt1 := 0
    let mut jitSum2 := 0.0; let mut jitCnt2 := 0
    let mut minD1 := 1e9; let mut minD2 := 1e9
    let mut lHat1 := curRc.targetLat; let mut lHat2 := curRc.targetLat
    let mut ermAge := 0
    let mut prevOr1 := false; let mut prevOr2 := false
    let mut prevCa1 := false; let mut prevCa2 := false
    let mut orMiss := 0.0; let mut orDisc := 0.0
    let mut caMiss := 0.0; let mut caDisc := 0.0
    let mut orLat := 0.0; let mut orTrk := 0.0; let mut orSync := 0.0
    let mut caLat := 0.0; let mut caTrk := 0.0; let mut caSync := 0.0
    let mut syncErrSqSum := 0.0
    let mut measCount : Nat := 0
    let capD := dep.capBlock.toFloat / dep.rate
    let phiW := Float.exp (-dt / 300.0)
    let sigW := Float.sqrt (1.0 - phiW * phiW)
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
      clkOff1 := clkOff1 + (lr1 - lr0) * dt
      clkOff2 := clkOff2 + (lr2 - lr0) * dt
      let trueOff1 := clkOff1
      let trueOff2 := clkOff2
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
      if i % probeEvery == 0 then
        let (jF1, st1) := stR.nextExp jitTot; stR := st1
        let (jB1, st1) := stR.nextExp jitTot; stR := st1
        let (jF2, st1) := stR.nextExp jitTot; stR := st1
        let (jB2, st1) := stR.nextExp jitTot; stR := st1
        let obsF1 := trueOff1 + fwd1 + qHS.q + qL1.q + qM1.q + bcn1 + jF1
        let obsB1 := -trueOff1 + bwd1 + qH1.q + qL1.q + qM1.q + bcn1 + jB1
        let obsF2 := trueOff2 + fwd2 + qHS.q + qL2.q + qM2.q + bcn2 + jF2
        let obsB2 := -trueOff2 + bwd2 + qH2.q + qL2.q + qM2.q + bcn2 + jB2
        if syncAge >= halfSyncBlks then
          prvF1 := curF1; prvB1 := curB1; prvT1 := curT1
          prvF2 := curF2; prvB2 := curB2; prvT2 := curT2
          curF1 := obsF1; curB1 := obsB1; curT1 := t
          curF2 := obsF2; curB2 := obsB2; curT2 := t
          syncAge := 0
        else
          if obsF1 < curF1 then curF1 := obsF1; curT1 := t
          if obsB1 < curB1 then curB1 := obsB1
          if obsF2 < curF2 then curF2 := obsF2; curT2 := t
          if obsB2 < curB2 then curB2 := obsB2
          syncAge := syncAge + probeEvery
        let oCur1 := 0.5 * (curF1 - curB1)
        let oCur2 := 0.5 * (curF2 - curB2)
        if prvF1 < 1e8 && curT1 > prvT1 + 0.5 then
          let oPrv1 := 0.5 * (prvF1 - prvB1)
          let sRaw := (oCur1 - oPrv1) / (curT1 - prvT1)
          slpEst1 := if sRaw > 0.001 then 0.001 else if sRaw < -0.001 then -0.001 else sRaw
        if prvF2 < 1e8 && curT2 > prvT2 + 0.5 then
          let oPrv2 := 0.5 * (prvF2 - prvB2)
          let sRaw := (oCur2 - oPrv2) / (curT2 - prvT2)
          slpEst2 := if sRaw > 0.001 then 0.001 else if sRaw < -0.001 then -0.001 else sRaw
        offEst1 := oCur1; refT1 := curT1
        offEst2 := oCur2; refT2 := curT2
      let liveOff1 := offEst1 + slpEst1 * (t - refT1)
      let liveOff2 := offEst2 + slpEst2 * (t - refT2)
      -- Device report residual error (median-filtered over devWin: O(q/sqrt(devWin) + std))
      let (zDev1, st1) := stR.nextNormal; stR := st1
      let (zDev2, st1) := stR.nextNormal; stR := st1
      let devSig := curRc.devQuantStep / Float.sqrt (max 1 kn.devWin).toFloat + curRc.devRepStd
      let devErr1 := devSig * zDev1
      let devErr2 := devSig * zDev2
      let (cb1, st1) := stR.nextExp curRc.devCbScaleR; stR := st1
      let (cb2, st1) := stR.nextExp curRc.devCbScaleR; stR := st1
      let (pj1, st1) := stR.nextExp jitTot; stR := st1
      let (pj2, st1) := stR.nextExp jitTot; stR := st1
      let (uDrop1, st1) := stR.nextUniform; stR := st1
      let (uDrop2, st1) := stR.nextUniform; stR := st1
      let (uDrop1b, st1) := stR.nextUniform; stR := st1
      let (uDrop2b, st1) := stR.nextUniform; stR := st1
      let (uMac1, st1) := stR.nextUniform; stR := st1
      let (uMac2, st1) := stR.nextUniform; stR := st1
      let (macE1, st1) := stR.nextExp curRc.macRetrySlot; stR := st1
      let (macE2, st1) := stR.nextExp curRc.macRetrySlot; stR := st1
      let macD1 := macRetryBackoffK pMac1 uMac1 * macE1
      let macD2 := macRetryBackoffK pMac1 uMac2 * macE2
      let dNet1 := capD + dt + dep.speakerLead + fwd1 + qHS.q + qL1.q + qM1.q + qH1.q
        + curRc.stormCoupS * qMS.q + curRc.chCoup * qC.q + bcn1 + pj1 + macD1
      let dNet2 := capD + dt + dep.speakerLead + fwd2 + qHS.q + qL2.q + qM2.q + qH2.q
        + curRc.stormCoupS * qMS.q + curRc.chCoup * qC.q + bcn2 + pj2 + macD2
      let lost1a := qO1.q > 0.0 || uDrop1 < curRc.dropProb || uMac1 < pMac5
      let lost2a := qO2.q > 0.0 || uDrop2 < curRc.dropProb || uMac2 < pMac5
      let retxD := kn.retxRttMult * curRc.baseRtt + capD
      let dEff1 := if qO1.q > 0.0 then
          if uDrop1b < curRc.dropProb + pMac5 then 1e9 else dNet1 + qO1.q + retxD
        else if lost1a then
          if uDrop1b < curRc.dropProb + pMac5 then 1e9 else dNet1 + retxD
        else dNet1
      let dEff2 := if qO2.q > 0.0 then
          if uDrop2b < curRc.dropProb + pMac5 then 1e9 else dNet2 + qO2.q + retxD
        else if lost2a then
          if uDrop2b < curRc.dropProb + pMac5 then 1e9 else dNet2 + retxD
        else dNet2
      let e1 := liveOff1 - trueOff1 + devErr1
      let e2 := liveOff2 - trueOff2 + devErr2
      let obsD1 := dEff1 + e1
      let obsD2 := dEff2 + e2
      let b1 := bucketOf obsD1
      let b2 := bucketOf obsD2
      if dEff1 < 1e8 then
        if obsD1 < minD1 then minD1 := obsD1
        let exc1 := obsD1 - minD1
        if exc1 ≥ 0.0 && exc1 < 0.2 then jitSum1 := jitSum1 + exc1; jitCnt1 := jitCnt1 + 1
      if dEff2 < 1e8 then
        if obsD2 < minD2 then minD2 := obsD2
        let exc2 := obsD2 - minD2
        if exc2 ≥ 0.0 && exc2 < 0.2 then jitSum2 := jitSum2 + exc2; jitCnt2 := jitCnt2 + 1
      curTot1 := curTot1 + 1
      curTot2 := curTot2 + 1
      if b1 ≤ gN then curH1 := curH1.set! b1 (curH1.getD b1 0 + 1)
      if b2 ≤ gN then curH2 := curH2.set! b2 (curH2.getD b2 0 + 1)
      ermAge := ermAge + 1
      if ermAge >= ermRoundBlks || i == 400 || i == warm - 1 then
        let comb1 := Array.ofFn (n := gN + 1) fun idx => curH1.getD idx.val 0 + prvH1.getD idx.val 0
        let comb2 := Array.ofFn (n := gN + 1) fun idx => curH2.getD idx.val 0 + prvH2.getD idx.val 0
        let rttObs1 := if curF1 + curB1 < 1e8 then curF1 + curB1 else 0.002
        let rttObs2 := if curF2 + curB2 < 1e8 then curF2 + curB2 else 0.002
        let jitObs1 := if jitCnt1 > 0 then jitSum1 / jitCnt1.toFloat else 0.0005
        let jitObs2 := if jitCnt2 > 0 then jitSum2 / jitCnt2.toFloat else 0.0005
        lHat1 := chooseBlindBayesErm curRc.targetLat rttObs1 jitObs1 comb1 (curTot1 + prvTot1)
        lHat2 := chooseBlindBayesErm curRc.targetLat rttObs2 jitObs2 comb2 (curTot2 + prvTot2)
        let lShared := if w.sync > w.latency then
          (if lHat1 < lHat2 then lHat2 else lHat1) else lHat1
        if w.sync > w.latency then lHat1 := lShared; lHat2 := lShared
        if ermAge >= ermRoundBlks then
          prvH1 := curH1; prvTot1 := curTot1; curH1 := zeroHist; curTot1 := 0
          prvH2 := curH2; prvTot2 := curTot2; curH2 := zeroHist; curTot2 := 0
          jitSum1 := 0.0; jitCnt1 := 0; jitSum2 := 0.0; jitCnt2 := 0
          minD1 := 1e9; minD2 := 1e9
          ermAge := 0
      let xrun1 := qH1.q + cb1 >= dep.speakerLead
      let xrun2 := qH2.q + cb2 >= dep.speakerLead
      if i >= warm then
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
        let lCa1 := lHat1 - e1
        let lCa2 := lHat2 - e2
        let okCa1 := (!xrun1) && dEff1 ≤ lCa1 && lCa1 ≥ 0.0 && lCa1 ≤ kn.maxLat + Float.abs e1
        let okCa2 := (!xrun2) && dEff2 ≤ lCa2 && lCa2 ≥ 0.0 && lCa2 ≤ kn.maxLat + Float.abs e2
        caMiss := caMiss + ((if okCa1 then 0.0 else 1.0) + (if okCa2 then 0.0 else 1.0)) / 2.0
        caDisc := caDisc + ((if prevCa1 && !okCa1 then 1.0 else 0.0)
          + (if prevCa2 && !okCa2 then 1.0 else 0.0)) / 2.0
        caLat := caLat + ((if okCa1 then lCa1 else 0.0) + (if okCa2 then lCa2 else 0.0)) / 2.0
        let caTrk1 := if okCa1 then
          (lCa1 - curRc.targetLat) * (lCa1 - curRc.targetLat) else 0.0
        let caTrk2 := if okCa2 then
          (lCa2 - curRc.targetLat) * (lCa2 - curRc.targetLat) else 0.0
        caTrk := caTrk + (caTrk1 + caTrk2) / 2.0
        if okCa1 && okCa2 then
          caSync := caSync + 0.25 * (lCa1 - lCa2) * (lCa1 - lCa2)
        syncErrSqSum := syncErrSqSum + 0.5 * (e1 * e1 + e2 * e2)
        prevCa1 := okCa1; prevCa2 := okCa2
        measCount := measCount + 1
    let nF := (max 1 measCount).toFloat
    let rOut := dep.rate
    let e2k := Float.exp (2.0 * maxClockLogRateK)
    let em2k := Float.exp (-2.0 * maxClockLogRateK)
    let stepSpan := (1.0 + kn.speedBound) * e2k - (1.0 - kn.speedBound) * em2k
    let jCap := stepSpan * stepSpan * rOut
    let orDiscRate := orDisc / (nF * dt)
    let caDiscRate := caDisc / (nF * dt)
    let orC : CostVec Float :=
      { sync := orSync / nF, latency := orLat / nF, tracking := orTrk / nF
        roughness := jCap * orDiscRate, missed := rOut * (orMiss / nF)
        discontinuities := orDiscRate }
    let caC : CostVec Float :=
      { sync := caSync / nF, latency := caLat / nF, tracking := caTrk / nF
        roughness := jCap * caDiscRate + 0.1, missed := rOut * (caMiss / nF)
        discontinuities := caDiscRate }
    ({ oracle := orC, candidate := caC
       candSyncRms := Float.sqrt (syncErrSqSum / nF), candLevel := lHat1 }, stR)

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
    (kn : EvalKnobs Float) : IO Unit := do
  let sil := silenceCost dep w
  IO.println s!"\n=== Weight Profile: {label} (Silence = {fmtF sil 1}) ==="
  IO.println "  Macro-cell sweep (U_stat=renewal, U_blind=U_stat+ERM/switch regret):"
  IO.println ("  wn   | L*(ms) | eSync(ms) |  F_cert  |  U_stat  | U_s/F  |" ++
    " U_blind  | Sim_Or   | Sim_Blind | 2Ub/Sil")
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
    let (sim, rng1) := simulateCell dep w kn rcMed 8000 rng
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
  let nSim := 60
  let mut sOrSum := CostVec.zero (K := Float)
  let mut sCaSum := CostVec.zero (K := Float)
  for _ in List.range nSim do
    let (rc, rng1) := sampleRegimeCell rng none false
    let (sim, rng2) := simulateCell dep w kn rc 4000 rng1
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
  let totC := s!" | Sim_Or={fmtF oTot 2} | Sim_Blind={fmtF cTot 2}" ++
    s!" | 2Ub/Sil={fmtF (2.0 * uBTot / sil) 5}"
  IO.println (totA ++ totB ++ totC)
  IO.println (fmtObj "U_stat " uStatMean)
  IO.println (fmtObj "U_blind" uBlindMean)
  IO.println (fmtObj "F_cert " fMean)
  IO.println (fmtObj "Sim_Bld" sCaMean)

def main : IO Unit := do
  -- Standard 3-host, 2-remote-speaker networked deployment (48 kHz, 5 ms blocks, 500 ms buffer)
  let dep : EvalDep Float :=
    { numHosts := 3, numSpeakers := 2, rate := 48000.0
      capBlock := 240, outBlock := 240, capBuffer := 100
      speakerLead := 0.015, lookahead := 2 }
  -- Sane, Rust-portable knobs (NOT 7.6 s maxLat / 160 s adaptTime!)
  let kn : EvalKnobs Float :=
    { maxLat := 2.0, syncWin := 15.0, syncTick := 0.05, syncUpdatePeriod := 1.0
      devWin := 400, ermWindowDur := 20.0, latGrid := 100
      retxRttMult := 2.5, speedBound := 1.0 / 1200.0 }
  IO.println "================================================================================="
  IO.println "Unisono UnifiedWorld Canonical Lean Evaluator & Discrete-Event Simulator"
  let depStr := s!"Deployment: H={dep.numHosts}, R={dep.numSpeakers} remote, " ++
    s!"rate={fmtF dep.rate 0} Hz, block={dep.outBlock} (5ms), " ++
    s!"lead={fmtF (dep.speakerLead * 1000.0) 1}ms"
  let knStr := s!"Knobs: maxLat={fmtF kn.maxLat 2}s, syncWin={fmtF kn.syncWin 1}s, " ++
    s!"tick={fmtF (kn.syncTick * 1000.0) 0}ms, upd={fmtF kn.syncUpdatePeriod 1}s, " ++
    s!"u={fmtF (kn.speedBound * 10000.0) 2}e-4"
  IO.println depStr
  IO.println knStr
  IO.println "================================================================================="
  -- Sweep 4 physically distinct parametric weight profiles (NEVER hardcoded to one weight vector)
  runWeightProfile "Unit (1, 1, 1, 1, 1, 1)" dep
    ⟨1.0, 1.0, 1.0, 1.0, 1.0, 1.0⟩ kn
  runWeightProfile "Multi-room Hi-Fi Sync (c.sync = 5e7 -> 1ms RMS ~= 0.1% audio drop)" dep
    ⟨5.0e7, 10.0, 100.0, 1.0, 1.0, 1.0⟩ kn
  runWeightProfile "Low-Latency Live (c.latency = 2000, c.sync = 1e7)" dep
    ⟨1.0e7, 2000.0, 100.0, 1.0, 1.0, 1.0⟩ kn
  runWeightProfile "Lip-Sync Tracking (c.tracking = 5e4, c.sync = 1e7)" dep
    ⟨1.0e7, 10.0, 5.0e4, 1.0, 1.0, 1.0⟩ kn
