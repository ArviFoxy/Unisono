/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module

/-!
# Shared Scalar-Polymorphic `UnifiedWorld` Physics Kernel

Single source of truth for all numerical parameter formulas of `UnifiedWorld`, polymorphic over
`WorldScalar K`:
- Instantiated at `K = ℝ` in `UnifiedWorldKernelBridge` (with machine-checked equality to every
  formula in `Unisono.Spec.Models.UnifiedWorld`).
- Instantiated at `K = Float` in the native Lean simulator & evaluator (`lean/UnifiedEval.lean`)
  with zero duplicated constants or formulas.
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

/-- Smoothly clamped log-rate in `(-maxClockLogRate, maxClockLogRate)`. -/
def clampLogRateK (x : K) : K :=
  sMul maxClockLogRateK (sTanh (sDiv x maxClockLogRateK))

/-- Two-component softmax load `exp a_k / (1 + exp a0 + exp a1)`. -/
def softmaxLoad2K (a0 a1 : K) (isSecond : Bool) : K :=
  let e0 := sExp a0
  let e1 := sExp a1
  let den := sAdd s1 (sAdd e0 e1)
  sDiv (if isSecond then e1 else e0) den

/-- IEEE 802.11 binary exponential MAC retry backoff multiplier (`0, 1, 2, 4, 8`). -/
def macRetryBackoffK (p u : K) : K :=
  let p2 := sMul p p
  let p3 := sMul p2 p
  let p4 := sMul p3 p
  if AlgScalar.lt u p4 then sQ 8 1
  else if AlgScalar.lt u p3 then sQ 4 1
  else if AlgScalar.lt u p2 then sQ 2 1
  else if AlgScalar.lt u p then s1
  else s0

/-- Host macro wireless impairment `4/5 * xiGlobalNet + 3/5 * xiHostNet`. -/
def xiNetK (xiGlobal xiHost : K) : K :=
  sAdd (sMul (sQ 4 5) xiGlobal) (sMul (sQ 3 5) xiHost)

/-- Symmetric minimum propagation RTT floor for distinct hosts `i ≠ j`. -/
def baseRttK (wn xiPair gRtt : K) : K :=
  let drv := sAdd wn (sMul (sQ 7 20) xiPair)
  logNormK (sAdd (sLog (sQ 1 1000)) (sMul (sQ 7 5) drv)) (sQ 7 20) gRtt

/-- Logit-Normal asymmetry spread `ν_{ij} ∈ (0, 9/10)` for `i ≠ j`. -/
def splitSpreadK (wn xiPair gSp : K) : K :=
  let drv := sAdd wn (sMul (sQ 2 5) xiPair)
  sMul (sQ 9 10)
    (sigmoidK (sAdd (sAdd (sQ (-6) 5) (sMul (sQ 7 5) drv)) (sMul (sQ 3 10) gSp)))

/-- Per-host NIC TX/RX base floor scale. -/
def hostNicScaleK (xiN gNic : K) : K :=
  logNormK (sAdd (sLog (sQ 1 20000)) (sMul (sQ 1 2) xiN)) (sQ 2 5) gNic

def txNicBaseK (nicScale gSplit : K) : K :=
  sMul (sMul (sQ 1 2) nicScale) (sigmoidK (sMul (sQ 1 2) gSplit))

def rxNicBaseK (nicScale gSplit : K) : K :=
  sMul (sMul (sQ 1 2) nicScale) (sigmoidK (sMul (sQ (-1) 2) gSplit))

/-- Clock and oscillator hyperprior scales. -/
def skewScaleK (g : K) : K := logNormK (sLog (sQ 3 200000)) (sQ 2 5) g
def wanderAmpK (g : K) : K := logNormK (sLog (sQ 1 200000)) (sQ 2 5) g
def wanderTimeK (isBand1 : Bool) (g : K) : K :=
  logNormK (sLog (if isBand1 then sQ 1200 1 else sQ 300 1)) (sQ 2 5) g
def hostOffsetScaleK (g : K) : K := logNormK (sLog (sQ 1000 1)) (sQ 1 2) g

/-- Per-entity Poisson regime switch rates and GP timescales. -/
def swRateHostK (g : K) : K := logNormK (sLog (sQ 1 300)) s1 g
def swRateTargetK (g : K) : K := logNormK (sLog (sQ 1 600)) s1 g
def modTime120K (g : K) : K := logNormK (sLog (sQ 120 1)) (sQ 3 5) g
def modTime180K (g : K) : K := logNormK (sLog (sQ 180 1)) (sQ 3 5) g

/-- Host blocking duty cycle (`isStorm = false`: OS pause; `true`: medium storm). -/
def hostBlockLoadK (xiO xiN p0 p1 p2 p3 gp0 gp1 : K) (isStorm : Bool) : K :=
  let a0 := sAdd (sAdd (sAdd (sQ (-7) 1) (sMul (sQ 3 2) xiO)) (sMul (sQ 2 5) p0))
    (sMul (sigmoidK (sMul (sQ 1 2) p1)) (sTanh gp0))
  let a1 := sAdd (sAdd (sAdd (sQ (-65) 10) (sMul (sQ 2 1) xiN)) (sMul (sQ 2 5) p2))
    (sMul (sigmoidK (sMul (sQ 1 2) p3)) (sTanh gp1))
  sMul (sQ 1 4) (softmaxLoad2K a0 a1 isStorm)

def hostPauseMean1K (xiO p4 : K) : K :=
  logNormK (sAdd (sLog (sQ 2 1000)) (sMul (sQ 3 5) xiO)) (sQ 2 5) p4
def hostPauseMean2K (xiO p5 : K) : K :=
  logNormK (sAdd (sLog (sQ 12 1000)) (sMul (sQ 3 5) xiO)) (sQ 2 5) p5
def hostPauseWeightK (p6 : K) : K :=
  sigmoidK (sAdd (sQ 3 2) (sMul (sQ 1 2) p6))

def hostStormMean1K (xiN p7 : K) : K :=
  logNormK (sAdd (sLog (sQ 20 1000)) (sMul (sQ 2 5) xiN)) (sQ 2 5) p7
def hostStormMean2K (xiN p8 : K) : K :=
  logNormK (sAdd (sLog (sQ 180 1000)) (sMul (sQ 2 5) xiN)) (sQ 2 5) p8
def hostStormWeightK (xiN p9 : K) : K :=
  sigmoidK (sAdd (sSub (sQ 3 2) (sMul (sQ 1 3) xiN)) (sMul (sQ 1 2) p9))

/-- Directed-link blocking duty cycle (`isOutage = false`: link pause; `true`: burst outage). -/
def linkBlockLoadK (wn p0 p1 p2 p3 gp0 gp1 : K) (isOutage : Bool) : K :=
  let a0 := sAdd (sAdd (sAdd (sQ (-6) 1) (sMul (sQ 7 5) wn)) (sMul (sQ 2 5) p0))
    (sMul (sigmoidK (sMul (sQ 1 2) p1)) (sTanh gp0))
  let a1 := sAdd (sAdd (sAdd (sQ (-7) 1) (sMul (sQ 2 1) wn)) (sMul (sQ 2 5) p2))
    (sMul (sigmoidK (sMul (sQ 1 2) p3)) (sTanh gp1))
  sMul (sQ 1 4) (softmaxLoad2K a0 a1 isOutage)

def linkPauseMean1K (wn p4 : K) : K :=
  logNormK (sAdd (sLog (sQ 10 1000)) (sMul (sQ 2 5) wn)) (sQ 2 5) p4
def linkPauseMean2K (wn p5 : K) : K :=
  logNormK (sAdd (sLog (sQ 50 1000)) (sMul (sQ 2 5) wn)) (sQ 2 5) p5
def linkPauseWeightK (p6 : K) : K :=
  sigmoidK (sAdd (sQ 3 2) (sMul (sQ 1 2) p6))

def outageMean1K (wn p7 : K) : K :=
  logNormK (sAdd (sLog (sQ 30 1000)) (sMul (sQ 2 5) wn)) (sQ 2 5) p7
def outageMean2K (wn p8 : K) : K :=
  logNormK (sAdd (sLog (sQ 220 1000)) (sMul (sQ 2 5) wn)) (sQ 2 5) p8
def outageWeightK (wn p9 : K) : K :=
  sigmoidK (sAdd (sSub (sQ 3 2) (sMul (sQ 1 3) wn)) (sMul (sQ 1 2) p9))

/-- Storm-gated burst-loss duty cycle and durations. -/
def stormLossLoadK (wn p10 p11 gp2 : K) : K :=
  sMul (sQ 1 2) (sigmoidK (sAdd (sAdd (sAdd (sQ (-11) 2) (sMul (sQ 2 1) wn)) (sMul (sQ 2 5) p10))
    (sMul (sigmoidK (sMul (sQ 1 2) p11)) (sTanh gp2))))
def stormLossMean1K (p12 : K) : K := logNormK (sLog (sQ 25 1000)) (sQ 2 5) p12
def stormLossMean2K (p13 : K) : K := logNormK (sLog (sQ 60 1000)) (sQ 2 5) p13
def stormLossWeightK (p14 : K) : K := sigmoidK (sAdd (sQ 3 2) (sMul (sQ 1 2) p14))

/-- Shared RF channel storm duty cycle and durations. -/
def channelStormLoadK (xiC p0 p1 gp : K) : K :=
  sMul (sQ 1 4) (sigmoidK (sAdd (sAdd (sAdd (sQ (-6) 1) (sMul (sQ 9 5) xiC)) (sMul (sQ 2 5) p0))
    (sMul (sigmoidK (sMul (sQ 1 2) p1)) (sTanh gp))))
def channelStormMean1K (xiC p2 : K) : K :=
  logNormK (sAdd (sLog (sQ 45 1000)) (sMul (sQ 2 5) xiC)) (sQ 2 5) p2
def channelStormMean2K (xiC p3 : K) : K :=
  logNormK (sAdd (sLog (sQ 350 1000)) (sMul (sQ 2 5) xiC)) (sQ 2 5) p3
def channelStormWeightK (xiC p4 : K) : K :=
  sigmoidK (sAdd (sSub (sQ 3 2) (sMul (sQ 1 3) xiC)) (sMul (sQ 1 2) p4))

/-- Per-link FIFO MAC retry HOL blocking load and mean duration. -/
def macHolLoadK (wn p0 : K) : K :=
  sMul (sQ 1 4) (sigmoidK (sAdd (sAdd (sQ (-12) 1) (sMul (sQ 3 1) wn)) (sMul (sQ 2 5) p0)))
def macHolMeanK (p1 : K) : K := logNormK (sLog (sQ 5 1000)) (sQ 3 5) p1

/-- Beacon power-save interval and buffering amplitude. -/
def beaconPeriodK (g : K) : K := logNormK (sLog (sQ 1 10)) (sQ 1 5) g
def beaconAmpK (wn p : K) : K :=
  sMul (sQ 9 10) (sigmoidK (sAdd (sAdd (sQ (-12) 1) (sMul (sQ 4 1) wn)) (sMul (sQ 2 5) p)))

/-- Persistent device driver timestamp-bias load, mean duration, and step amplitude. -/
def devBiasLoadK (xiO p0 : K) : K :=
  sMul (sQ 1 4) (sigmoidK (sAdd (sAdd (sQ (-11) 1) (sMul (sQ 3 2) xiO)) (sMul (sQ 2 5) p0)))
def devBiasMeanK (p1 : K) : K := logNormK (sLog (sQ 2 1)) (sQ 1 2) p1
def devBiasAmpK (p2 : K) : K := logNormK (sLog (sQ 1 20)) (sQ 1 2) p2

/-- Dynamic baseline delay parameters and route-jump rate. -/
def routeJumpRateK (p17 : K) : K := logNormK (sLog (sQ 1 120)) (sQ 4 5) p17
def dynBasePairAmpK (wn p15 : K) : K :=
  logNormK (sAdd (sLog (sQ 4 100000)) (sMul (sQ 8 5) wn)) (sQ 7 20) p15
def dynBaseDirAmpK (wn xiPair p16 : K) : K :=
  logNormK (sAdd (sLog (sQ 2 100000))
    (sMul (sQ 8 5) (sAdd wn (sMul (sQ 3 10) xiPair)))) (sQ 7 20) p16
def dynBaseJmpScaleK (wn p18 : K) : K :=
  logNormK (sAdd (sLog (sQ 4 100000)) (sMul (sQ 8 5) wn)) (sQ 7 20) p18

/-- Jitter redraw rates, base scales, and volatility amplitudes. -/
def txJitRateK (xiN p : K) : K := logNormK (sAdd (sLog (sQ 10 1)) (sMul (sQ 1 2) xiN)) (sQ 2 5) p
def ownJitRateK (wn p : K) : K := logNormK (sAdd (sLog (sQ 15 1)) (sMul (sQ 1 2) wn)) (sQ 2 5) p
def txJitScaleK (xiN p : K) : K :=
  logNormK (sAdd (sLog (sQ 8 100000)) (sMul (sQ 8 5) xiN)) (sQ 7 20) p
def ownJitScaleK (wn p : K) : K :=
  logNormK (sAdd (sLog (sQ 1 10000)) (sMul (sQ 8 5) wn)) (sQ 7 20) p
def pktJitScaleK (wn p : K) : K :=
  logNormK (sAdd (sLog (sQ 8 100000)) (sMul (sQ 8 5) wn)) (sQ 7 20) p
def jitVolK (p : K) : K := sigmoidK (sAdd (sQ (-1) 2) (sMul (sQ 1 2) p))

/-- MAC failure probability, retry slot, storm couplings, and independent drop probability. -/
def macFailProbK (wn p28 linkGp6 chGp stormBoost : K) : K :=
  sMul (sQ 3 5) (sigmoidK (sAdd (sAdd (sAdd
    (sAdd (sAdd (sQ (-16) 5) (sMul (sQ 2 1) wn)) (sMul (sQ 1 2) p28))
    (sMul (sQ 1 2) (sTanh linkGp6)))
    (sMul (sQ 1 3) (sTanh chGp)))
    stormBoost))

def macRetrySlotK (wn p29 : K) : K :=
  logNormK (sAdd (sLog (sQ 5 10000)) (sMul (sQ 11 10) wn)) (sQ 7 20) p29

def stormCouplingK (xiN p16 gp1 : K) : K :=
  sMul (sigmoidK (sAdd (sAdd (sQ (-5) 2) (sMul (sQ 5 2) xiN)) (sMul (sQ 2 5) p16)))
    (sExp (sMul (sQ 1 5) (sTanh gp1)))

def stormJitterFactorK (xiN p17 gp1 : K) : K :=
  sMul (logNormK (sAdd (sQ (-1) 1) (sMul (sQ 6 5) xiN)) (sQ 2 5) p17)
    (sExp (sMul (sQ 1 5) (sTanh gp1)))

def channelCouplingK (wn p24 chGp : K) : K :=
  sMul (sigmoidK (sAdd (sAdd (sQ (-5) 2) (sMul (sQ 5 2) wn)) (sMul (sQ 2 5) p24)))
    (sExp (sMul (sQ 1 5) (sTanh chGp)))

def channelJitterFactorK (wn p25 chGp : K) : K :=
  sMul (logNormK (sAdd (sQ (-1) 1) (sMul (sQ 6 5) wn)) (sQ 2 5) p25)
    (sExp (sMul (sQ 1 5) (sTanh chGp)))

def dropProbK (wn p26 p27 gp6 : K) : K :=
  sigmoidK (sAdd (sAdd (sAdd (sQ (-25) 2) (sMul (sQ 3 1) wn)) (sMul (sQ 4 5) p26))
    (sMul (sigmoidK (sMul (sQ 1 2) p27)) (sTanh gp6)))

/-- Audio-device callback jitter, report error, and target latency formulas. -/
def devCbScaleK (xiO p0 : K) : K :=
  logNormK (sAdd (sLog (sQ 1 10000)) (sMul (sQ 1 2) xiO)) (sQ 2 5) p0
def devRepStdK (p2 : K) : K := logNormK (sLog (sQ 1 10000)) (sQ 2 5) p2
def devRepTimeK (g : K) : K := logNormK (sLog (sQ 2 1)) (sQ 3 5) g
def devQuantStepK (g : K) : K := logNormK (sLog (sQ 1 2000)) (sQ 1 2) g
def devOutProbK (xiO p4 gp2 : K) : K :=
  sMul (sQ 1 2) (sigmoidK (sAdd (sAdd (sAdd (sQ (-5) 1) (sMul (sQ 2 5) xiO)) (sMul (sQ 3 10) p4))
    (sMul (sQ 1 2) (sTanh gp2))))
def devOutAmpK (p5 : K) : K := logNormK (sLog s1) (sQ 3 5) p5
def devPBiasK (xiO p6 p7 : K) : K :=
  sMul (logNormK (sAdd (sLog (sQ 1 200)) (sMul (sQ 3 5) xiO)) (sQ 2 5) p6) (sTanh p7)
def targetLogSpreadK : K := sQ 7 20
def targetLatencyK (p0 : K) : K := logNormK (sLog (sQ 1 20)) targetLogSpreadK p0

end Formulas

end Unisono.Spec.UnifiedWorldKernel
