/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Models.UnifiedWorldKernel

/-!
# Shared Scalar-Polymorphic Symbolic Bound & Oracle Evaluator Kernel

Single source of truth for the re-architected symbolic upper bounds, renewal-reward Cox queue
bounds, one-way-minimum + slope sync concentration bounds, online ERM regret, regime-switching
adaptation lag, and causal + gauge lower bounds on `UnifiedWorld`, polymorphic over
`WorldScalar K`:
- Instantiated at `K = Float` in `lean/UnifiedEval.lean` for mechanical numerical evaluation.
- Instantiated at `K = ℝ` by formal Lean proof modules, guaranteeing zero drift between proofs
  and numerical tables.

All bounds are 100% parametric in all 6 objective weights `EvalWeights K`, deployment parameters
`EvalDep K`, speed bound `u`, and algorithm parameters `EvalKnobs K` (zero hardcoded non-physical
constants).
-/

@[expose] public section

namespace Unisono.Solutions.Adaptive.UnifiedBoundKernel

open Unisono.Spec.UnifiedWorldKernel

/-- Deployment parameters shared between proofs and evaluator. -/
structure EvalDep (K : Type) where
  numHosts : Nat
  numSpeakers : Nat
  rate : K
  capBlock : Nat
  outBlock : Nat
  capBuffer : Nat
  speakerLead : K
  lookahead : Nat

/-- All six objective weights (always symbolic/parametric, never hardcoded). -/
structure EvalWeights (K : Type) where
  sync : K
  latency : K
  tracking : K
  roughness : K
  missed : K
  discontinuities : K

/-- Parametric algorithm knobs (zero hardcoded non-physical magic constants). -/
structure EvalKnobs (K : Type) where
  maxLat : K
  syncWin : K
  syncTick : K
  syncUpdatePeriod : K
  devWin : Nat
  ermWindowDur : K
  latGrid : Nat
  retxRttMult : K
  jitterShare : K
  /-- Derived from the two wire budgets and the handover span. -/
  immediateCopy : Bool
  speedBound : K

/-- Per-objective cost breakdown across all 6 canonical `Objectives.lean` components. -/
structure CostVec (K : Type) where
  sync : K
  latency : K
  tracking : K
  roughness : K
  missed : K
  discontinuities : K

section Calculations

variable {K : Type} [WorldScalar K]

/-- The arrival comparison caps each trajectory at the maximum device
output rate times the price of a miss. This is a proof truncation only. -/
def playbackRateCap (missed rate : K) : K :=
  sMul (sMul missed rate) (sExp maxClockLogRateK)

/-- Signed difference between two capped trajectory costs. Clip before
likelihood weighting or taking a conditional expectation. -/
def clippedDifference (cap x y : K) : K :=
  sSub (sMin cap x) (sMin cap y)

/-- Minimum joint latency and tracking price at or above a delay floor.
The target is positive. A negative delay gives no advantage over zero. -/
def arrivalPrice (latency tracking target delay : K) : K :=
  let lo := sMax s0 delay
  let x := if AlgScalar.lt s0 tracking then
    sMax lo (sSub target (sDiv latency (sAdd tracking tracking))) else lo
  let d := sSub x target
  sAdd (sMul latency x) (sMul tracking (sMul d d))

/-- Lower price when two speakers cross the frame. The reference speaker
cannot play earlier than referenceDelay. A speaker playing earlier than
that pays at least the squared distance to this deadline. Completing
the square combines that penalty with tracking. A later speaker can pay
the independent price above the common deadline instead. -/
def pairedArrivalPrice (latency tracking pairWeight target delay referenceDelay : K) : K :=
  if AlgScalar.lt s0 referenceDelay && AlgScalar.lt s0 pairWeight then
    let total := sAdd tracking pairWeight
    let center := sDiv (sAdd (sMul tracking target) (sMul pairWeight referenceDelay)) total
    let delta := sSub target referenceDelay
    let residual := sMul (sDiv (sMul tracking pairWeight) total) (sMul delta delta)
    sMin (arrivalPrice latency tracking target (sMax delay referenceDelay))
      (sAdd (arrivalPrice latency total center delay) residual)
  else arrivalPrice latency tracking target delay

/-- A future frame cannot be played before its usable time. Running
backward at the minimum speed costs at most one output period per
step, with two more periods for the end and the crossing interpolation. -/
def advanceDelay (step s usable distance capture : K) : K :=
  sSub (sSub usable (sMul step (sAdd (sAdd s1 s1) (sDiv distance s)))) capture

/-- Back up from the first output slot j that can use the future frame.
Read the actual speaker clock at the resulting whole slot. Only the
fractional step and any interruptions need the maximum sample period.
This is an offline price, with no clock access for the controller. -/
def clockAdvanceDelay (step s usable distance capture : K) (out : Nat → K) (j : Nat) : K :=
  let span := sAdd (sAdd s1 s1) (sDiv distance s)
  let whole := AlgScalar.floorNat span
  let back := sSub (out (j - whole)) (sMul step (sSub span (AlgScalar.ofNat whole)))
  sMax (advanceDelay step s usable distance capture) (sSub back capture)

/-- Fraction of the minimum step s that the break weight can pay for
in units of the missed-sample price. Never divide by a zero price. -/
def breakFraction (s missed breaks : K) : K :=
  if AlgScalar.lt s0 missed then sMin s1 (sDiv (sDiv breaks missed) s) else s0

/-- One missed sample plus a break can interrupt 1+s frames of progress.
If the break pays for e frames, this costs 1+e units. -/
def interruptionLoss (s e : K) : K :=
  sDiv (sAdd s1 s) (sAdd s1 e)

/-- In addition to the forced outputs, the player owes at least
extra misses. Only price the part of the deficit beyond those misses. -/
def pricedShortage (fraction : K) (forced extra : Nat) (deficit : K) : K :=
  sAdd (AlgScalar.ofNat (forced + extra))
    (sMul fraction (sMax s0 (sSub deficit (AlgScalar.ofNat extra))))

/-- Limit the price gradient so an interruption can pay for all earlier
frames to which its position is relevant. -/
def advanceSlope (step s span budget loss : K) : K :=
  sDiv (sMul budget s) (sMul (sMul loss step) span)

/-- A supporting line for the latency and tracking costs of a single
frame. Both weights include its duration. The slope left over after
latency buys a tangent to the quadratic on the late side. -/
def advancePrice (a b target delay slope : K) : K :=
  let base := sMin a slope
  let late := sSub delay target
  let d := if AlgScalar.lt s0 b then
      sMin (sMax s0 late) (sDiv (sSub slope base) (sAdd b b))
    else s0
  sAdd (sMul base delay) (sMul (sMul b d) (sSub (sAdd late late) d))

/-- Propagate a future request at one reference speaker to all current
crossings. The total slope is divided across speakers. Each nonreference
speaker can trade an earlier play time against its pair penalty, saving
at most the maximum of slope * x - pair * x². The weights include the
capture duration and pair is the sync weight divided by the speaker count. -/
def jointAdvancePrice (count a b pair target delay totalSlope : K) : K :=
  if AlgScalar.lt s0 pair then
    let slope := sDiv totalSlope count
    let discount := sDiv (sMul slope slope) (sMul (sQ 4 1) pair)
    sSub (sMul count (advancePrice a b target delay slope))
      (sMul (sSub count s1) discount)
  else s0

/-- A previous delay limits recovery even if the next packets are early.
The fastest clock gives the shortest possible output period. Allow one
such period for the first step and one full slow period for interpolation. -/
def recoveryDelay (short long speed usable distance capture : K) : K :=
  sSub (sSub (sAdd usable (sMul short (sSub (sDiv distance speed) s1))) long) capture

/-- Convert a price per omitted first crossing to a price per second. -/
def recoverySlope (short speed share : K) : K :=
  sDiv (sMul share speed) short

/-- With minimum step s = 1 - u, one mute can interrupt two steps
and discard less than one frame of fractional progress. Replay losses
also fit within this allowance. -/
def crossingLoss (s : K) : K :=
  sAdd s1 (sAdd s s)

/-- A first mute after playback incurs both one miss and one break.
Their combined price can cover both adjacent steps and the fractional
frame. An interior mute still has to pay for one step. -/
def crossingUnitLoss (s credit : K) : K :=
  sMax s (sDiv (crossingLoss s) (sAdd s1 credit))

/-- K output samples span K - 1 steps. The final fractional frame
and any excess of source frames over required progress are unpriced. -/
def crossingDeficit (s frames samples : K) : K :=
  sAdd (sSub frames (sMul s (sSub samples s1))) s1

/-- A late callback and an output before any source can be used
are one missed sample even when both conditions apply. -/
def outputForced (out asked firstUsable : K) : Bool :=
  AlgScalar.le out asked || AlgScalar.lt out firstUsable

/-- The first forced miss in a run can interrupt both adjacent steps.
Each consecutive forced miss interrupts just one additional step. Keep
the signed offset between the capture and playback timelines. -/
def crossingGap (s frames samples adjacent : K) : K :=
  sSub (crossingDeficit s frames samples) (sMul (sAdd s1 s) adjacent)

/-- Subtract only the part of the new allowance above one step
for consecutive forced mutes. Otherwise a restart is credited twice. -/
def crossingUnitGap (s unitLoss frames samples adjacent : K) : K :=
  sSub (crossingDeficit s frames samples) (sMul (sSub unitLoss s) adjacent)

/-- Before any play can reach frame n > 0, K outputs must fit in
strictly less than n frames of progress. A missed output buys at most
1+s frames of slack. Consecutive forced mutes share their restart.
Round up strictly, including when the quotient is an integer. -/
def shortageCount (s : K) (n samples adjacent : Nat) : Nat :=
  let demand := sMul s (sSub (AlgScalar.ofNat samples) s1)
  let excess := sSub (sAdd demand (AlgScalar.ofNat adjacent)) (AlgScalar.ofNat n)
  if AlgScalar.lt excess s0 then 0
  else AlgScalar.floorNat (sDiv excess (sAdd s1 s)) + 1

/-- Minimum progress still unpaid before the first possible use of
frame n. There are K-1 steps. Each forced silence already pays for
one step. Count only those in this same prefix. -/
def restartDeficit (s : K) (n samples forced : Nat) : K :=
  sMax s0 (sSub (sMul s (sSub (sSub (AlgScalar.ofNat samples) s1)
    (AlgScalar.ofNat forced))) (AlgScalar.ofNat n))

/-- One missed sample can pay for one unit of lost progress. A break
can pay for the minimum step s > 0, even if the restart replays audio.
Price the deficit at the cheaper of these two rates. -/
def restartPrice (missed breaks s deficit : K) : K :=
  sMul (sMin missed (sDiv breaks s)) deficit

/-- First source position whose lookahead ends in block b or later. -/
def lookaheadStart (bs la b : Nat) : Nat := b * bs - (la - 1)

/-- Interruptions before the first usable sample cannot affect an
earlier crossing. Credit their whole price even with lookahead. -/
def forcedPrice (cost budget forced early : K) : K :=
  sAdd (sMul (sSub cost budget) forced) (sMul budget early)

/-- At a fixed price cap z, reserve the cost of a possible omitted
crossing before spending the remainder on future deadlines. -/
def advanceBudgetAfterHoles (unitLoss cost z : K) : K :=
  sSub cost (sMul z unitLoss)

/-- Grid for the offline interruption budget, including both endpoints. -/
def advanceBudgetAt (available : K) (parts i : Nat) : K :=
  sMul available (sDiv (AlgScalar.ofNat i) (AlgScalar.ofNat (max 1 parts)))

/-- The credited total already caps every frame at z. The deficit
is paid once, independently of the number of deadline intervals. -/
def cappedAdvanceValue (cost forced early deficit z budget total : K) : K :=
  sAdd (forcedPrice cost budget forced early) (sMax s0 (sSub total (sMul z deficit)))

def CostVec.weightedSum (w : EvalWeights K) (c : CostVec K) : K :=
  sAdd (sAdd (sAdd (sAdd (sAdd
    (sMul w.sync c.sync)
    (sMul w.latency c.latency))
    (sMul w.tracking c.tracking))
    (sMul w.roughness c.roughness))
    (sMul w.missed c.missed))
    (sMul w.discontinuities c.discontinuities)

def CostVec.add (a b : CostVec K) : CostVec K :=
  ⟨sAdd a.sync b.sync, sAdd a.latency b.latency, sAdd a.tracking b.tracking,
   sAdd a.roughness b.roughness, sAdd a.missed b.missed,
   sAdd a.discontinuities b.discontinuities⟩

def CostVec.scale (s : K) (a : CostVec K) : CostVec K :=
  ⟨sMul s a.sync, sMul s a.latency, sMul s a.tracking,
   sMul s a.roughness, sMul s a.missed, sMul s a.discontinuities⟩

def CostVec.zero : CostVec K := ⟨s0, s0, s0, s0, s0, s0⟩

/-- Exact `Silence` lower bound `c.missed * rate * exp (-maxClockLogRate)`. -/
def silenceCost (dep : EvalDep K) (w : EvalWeights K) : K :=
  sMul w.missed (sMul dep.rate (sExp (sNeg maxClockLogRateK)))

/-- Propagation RTT ceiling for a ready remote estimate. The second term
accounts for the two clocks measuring a reply lag at different rates. -/
def baseRttCeiling (budget replyLag : K) : K :=
  sMul (sExp maxClockLogRateK) (sAdd (sMul (sQ 2 1) budget)
    (sMul (sSub (sExp (sMul (sQ 2 1) maxClockLogRateK)) s1) replyLag))

/-- Evaluation only. An excluded link forces silence and contributes
zero to the all-pairs propagation offset. Equality is inside the gate. -/
def gatedOffset (ceiling forward reverse : K) : Option K :=
  if AlgScalar.lt ceiling (sAdd forward reverse) then none
  else some (sDiv (sSub forward reverse) (sQ 2 1))

/-- Positive-argument Komatsu expression with denominator parameter c. -/
def gaussianRatio (pi c x : K) : K :=
  let sq := sMul x x
  sDiv (sMul (AlgScalar.sqrt (sDiv (sQ 2 1) pi)) (sExp (sNeg (sDiv sq (sQ 2 1)))))
    (sAdd x (AlgScalar.sqrt (sAdd sq c)))

def normalTailUpper (pi x : K) : K :=
  if AlgScalar.le s0 x then gaussianRatio pi (sQ 2 1) x
  else sSub s1 (gaussianRatio pi (sQ 4 1) (sNeg x))

def normalCdfUpper (pi x : K) : K :=
  if AlgScalar.le s0 x then sSub s1 (gaussianRatio pi (sQ 4 1) x)
  else normalTailUpper pi (sNeg x)

/-- Partial integral of exp(-t²/2) from zero and the next numerator
(-1)^k x^(2k+1)/(2^k k!). Advancing both avoids powers and factorials. -/
def normalIntegralStep (x : K) : Nat → K × K
  | 0 => (s0, x)
  | k + 1 =>
    let prev := normalIntegralStep x k
    (sAdd prev.1 (sDiv prev.2 (AlgScalar.ofNat (2*k+1))),
      sDiv (sMul prev.2 (sNeg (sMul x x))) (AlgScalar.ofNat (2*(k+1))))

/-- In the central region the absolute terms decrease from the start.
Use the odd truncation for positive x and the even truncation for negative x.
The order controls only the bound evaluator, never an observation or action. -/
def centralCdfUpper (pi x : K) (pairs : Nat) : K :=
  let outer := normalCdfUpper pi x
  let two := sQ 2 1
  if AlgScalar.le (sMul x x) two then
    let norm := AlgScalar.sqrt (sMul two pi)
    let half := sQ 1 2
    let inner := if AlgScalar.le x s0 then
        sMax s0 (sSub half (sDiv (normalIntegralStep (sNeg x) (2*pairs)).1 norm))
      else
        sMin s1 (sAdd half (sDiv (normalIntegralStep x (2*pairs+1)).1 norm))
    sMin outer inner
  else outer

/-- Single-host log RTT variance from the world kernel's Gaussian coefficients. -/
def rttLogVariance : K := sQ 23226 10000

def rttZ (b : K) : K :=
  sDiv (sLog (sMul (sQ 1000 1) b)) (AlgScalar.sqrt rttLogVariance)

/-- Full-prior mass of structurally muted paths, bounded per remote. -/
def forcedMuteProbUpper (pi b : K) : K :=
  if AlgScalar.le (sMul (sQ 1000 1) b) s1 then s1
  else sMin s1 (sMul (sQ 2 1) (normalTailUpper pi (rttZ b)))

/-- Full-prior marginal caps for an original at capture handover. The
log moments are -23/2 + (3² + (4/5)²)/2 and -16/5 + 5/6 + (2² + (1/2)²)/2.
The second envelope uses sigmoid(x)^5 ≤ (256/3125) exp(x). -/
def backgroundLossCaps : K × K :=
  let p := sQ 3 5
  let p2 := sMul p p
  let exhaustion := sMul (sMul p2 p2) p
  (sMul (sQ 2 1) (sExp (sQ (-167) 25)),
    sMul (sMul exhaustion (sQ 512 3125)) (sExp (sQ (-29) 120)))

/-- For variance v = 2² + (1/2)², the tilted Gaussian density is at most
exp(-29/120) / √(2πv). The integral of exp(-x) sigmoid(x)^5 is 1/4.
Sum over the two endpoints, keeping the original drop bound. -/
def densityLossCaps (pi : K) : K × K :=
  let p := sQ 3 5
  let p2 := sMul p p
  let exhaustion := sMul (sMul p2 p2) p
  let peak := sDiv (sExp (sQ (-29) 120)) (AlgScalar.sqrt (sMul (sMul (sQ 2 1) pi) (sQ 17 4)))
  (backgroundLossCaps.1, sMul exhaustion (sDiv peak (sQ 2 1)))

/-- Work and jump rates of the five processes that can change the
background loss probability, followed by the fourth callback moment.
The order is sender pause, link pause, outage, medium and channel storm. -/
def disruptionMoments : K × K × K :=
  let q := sQ 1 4
  let h := sQ 1 2
  let load := sAdd (sAdd (sAdd (sAdd
    (sMul q (sExp (sQ (-959) 200))) (sMul h (sExp (sQ (-197) 50))))
    (sMul h (sExp (sQ (-98) 25)))) (sMul q (sExp (sQ (-171) 50))))
    (sMul q (sExp (sQ (-33) 10)))
  let jumps := sAdd (sAdd (sAdd (sAdd
    (sMul (sQ 875 6) (sExp (sQ (-1087) 200))) (sMul (sQ 60 1) (sExp (sQ (-217) 50))))
    (sMul (sQ 625 33) (sExp (sQ (-114) 25)))) (sMul (sQ 125 9) (sExp (sQ (-203) 50))))
    (sMul (sQ 395 63) (sExp (sQ (-193) 50)))
  let scale2 := sMul (sQ 1 10000) (sQ 1 10000)
  (load, jumps, sMul (sMul (sQ 24 1) (sMul scale2 scale2)) (sExp (sQ 182 25)))

/-- A single jitter draw can spill across several capture intervals.
The conditional mean count at normalized spacing x is 1/(exp x - 1).
Pair the Taylor terms of degrees 4-j and 4+j for j = 1,2,3. Each
pair covers twice the geometric mean, relative to x^4 / 4!. -/
def callbackMomentRatio : K :=
  let paired := sAdd (sAdd (AlgScalar.sqrt (sQ 4 5)) (AlgScalar.sqrt (sQ 2 5)))
    (AlgScalar.sqrt (sQ 4 35))
  sDiv s1 (sAdd s1 (sMul (sQ 2 1) paired))

/-- The unadjusted fourth-moment FIFO allowance per remote speaker. -/
def callbackMomentRate (rate gap moment : K) : K :=
  let gap2 := sMul gap gap
  sMul (sMul rate (sExp maxClockLogRateK)) (sDiv moment (sMul gap2 gap2))

/-- The modulation of each of the five log loads is bounded by
sigmoid(Z/2) for a fresh standard Gaussian parameter Z. Reflection
and the 1/4 Lipschitz bound give E exp(sigmoid(Z/2) - 1)
≤ exp(-1/2 + (1/8)^2/2). This factor applies to both work and
changes of the queues, independently of the callback jitter. -/
def queueModulationRatio : K := sExp (sQ (-63) 128)

/-- Per remote, in frames per second. Count work on the capture clock
once. A busy clipped callback either inherits a busy capture or sees an
increase before the next capture. Right continuity lets each of these
two counts charge the jump rate once. The last term pays for FIFO spill. -/
def disruptionRatesAt (factor rate : K) (block : Nat) : K × K × K :=
  let (load,jumps,moment) : K × K × K := disruptionMoments
  let b := AlgScalar.ofNat block
  let gap := sMul (sExp (sNeg maxClockLogRateK)) (sDiv b rate)
  let scale := sMul b (sExp (sMul (sQ 2 1) maxClockLogRateK))
  (sMul factor (sMul scale (sDiv load gap)), sMul factor (sMul scale (sMul (sQ 2 1) jumps)),
   sMul (callbackMomentRate rate gap moment) callbackMomentRatio)

def disruptionRates (rate : K) (block : Nat) : K × K × K :=
  disruptionRatesAt queueModulationRatio rate block

/-- For a standard Gaussian split innovation, integrate the envelope
(1 - exp (-(spread * x / 2)^2)) / 4 of the squared logistic displacement.
The controller uses the unit spread envelope without any link parameters. -/
def splitVarianceCap (spread : K) : K :=
  let halfSq := sDiv (sMul spread spread) (sQ 2 1)
  sDiv (sSub s1 (sDiv s1 (AlgScalar.sqrt (sAdd s1 halfSq)))) (sQ 4 1)

/-- For a standard normal X and y = spread * X / 2, the first
moment of q = exp(-y²) and the moment of q² cosh² y. The second
uses cosh² y = (1 + cosh (2y)) / 2 and a Gaussian shift. -/
def splitKernelMoments (spread : K) : K × K :=
  let v := sMul spread spread
  let two := sQ 2 1
  let d := sAdd s1 v
  let a := sDiv s1 (AlgScalar.sqrt (sAdd s1 (sDiv v two)))
  let b := sDiv (sAdd s1 (sExp (sDiv v (sMul two d)))) (sMul two (AlgScalar.sqrt d))
  (a, b)

/-- A lower bound on E[sech² y] is A²/B, by completing the square
with (A/B) q. This tightens the static error charge without changing
the sender's admission rule or revealing the realized split. -/
def splitMomentCap (spread : K) : K :=
  let (a, b) := splitKernelMoments spread
  sDiv (sSub s1 (sDiv (sMul a a) b)) (sQ 4 1)

/-- Each remote endpoint contributes one static offset. Endpoints on
the same host have identical propagation offsets, including at the sender. -/
def staticPairUnits {H : Type} [DecidableEq H] (sender a b : H) : Nat :=
  if a = b then 0 else (decide (a ≠ sender)).toNat + (decide (b ≠ sender)).toNat

/-- Coefficient of a per-remote second moment in the sync objective.
Use exactly the unordered pairs and normalization of frameCosts. -/
def staticSyncFactor {H : Type} [DecidableEq H] {R : Nat} (sender : H) (host : Fin R → H) : K :=
  let speakers := List.finRange R
  let n := (speakers.map fun a => (speakers.map fun b =>
    if a < b then staticPairUnits sender (host a) (host b) else 0).sum).sum
  sDiv (AlgScalar.ofNat n) (AlgScalar.ofNat (max 1 (R * R)))

/-- One speaker can contribute its own squared offset to at most R-1
unordered pairs. Tracking always pays the whole per-speaker moment. -/
def staticPrice (R : Nat) (w : EvalWeights K) : K :=
  sAdd w.tracking (sMul w.sync (sDiv (AlgScalar.ofNat (R - 1)) (AlgScalar.ofNat (max 1 R))))

/-- Under the exponential tilt for squared RTT, the private host
innovation shifts by twice its log RTT coefficient. The difference
of the two private innovations has variance two. Truncating the
selected host's RTT can only reduce its chance of being the larger. -/
def rttOrderCap (pi : K) (pairs : Nat) : K :=
  let two := sQ 2 1
  let privateLoad := sMul (sQ 7 5) (xiNetK s0 s1)
  centralCdfUpper pi (sDiv (sMul two privateLoad) (AlgScalar.sqrt two)) pairs

/-- The pair uses the larger host impairment. Charge each endpoint
only when it realizes that maximum, before applying the split envelope. -/
def productRttSqUpper (pi b : K) (pairs : Nat) : K :=
  if AlgScalar.le b s0 then s0
  else
    let tilt := sMul (sQ 2 1) (AlgScalar.sqrt rttLogVariance)
    let moment := sMul (sMul (sQ 2 1000000) (rttOrderCap pi pairs))
      (sExp (sMul (sQ 2 1) rttLogVariance))
    sMin (sMul b b) (sMul moment (centralCdfUpper pi (sSub (rttZ b) tilt) pairs))

/-- Variance of the average of the two endpoint log scores. The shared
terms survive averaging. The private variance is halved. -/
def midpointRttLogVariance : K :=
  let privateLoad := sMul (sQ 7 5) (xiNetK s0 s1)
  sSub rttLogVariance (sDiv (sMul privateLoad privateLoad) (sQ 2 1))

/-- Admitted mass of the midpoint under its squared exponential tilt.
This lower bound is used only for the endpoint that loses the comparison. -/
def midpointMassLower (pi b : K) (pairs : Nat) : K :=
  if AlgScalar.le b s0 then s0
  else
    let sd := AlgScalar.sqrt midpointRttLogVariance
    let z := sSub (sDiv (sLog (sMul (sQ 1000 1) b)) sd) (sMul (sQ 2 1) sd)
    sMax s0 (sSub s1 (centralCdfUpper pi (sNeg z) pairs))

/-- Subtract the smaller endpoint whenever the geometric mean clears
the same cutoff. The signed half-difference is independent of this mean. -/
def midpointRttSqUpper (pi b : K) (pairs : Nat) : K :=
  if AlgScalar.le b s0 then s0
  else
    let two := sQ 2 1
    let marginal := centralCdfUpper pi (sSub (rttZ b)
      (sMul two (AlgScalar.sqrt rttLogVariance))) pairs
    let credit := sMul (sMax s0 (sSub s1 (rttOrderCap pi pairs))) (midpointMassLower pi b pairs)
    sMul (sMul (sQ 2 1000000) (sExp (sMul two rttLogVariance)))
      (sMax s0 (sSub marginal credit))

/-- Both comparisons hold under the entire prior. Retain the better
one even when the available normal CDF bounds are coarse. -/
def truncatedRttSqUpper (pi b : K) (pairs : Nat) : K :=
  sMin (productRttSqUpper pi b pairs) (midpointRttSqUpper pi b pairs)

/-- Coefficient of the reduction when the split spread is below its
physical maximum. For q = exp(−(spread X/2)²), subtract E[q²] from
E[q² cosh²(spread X/2)] before applying the square completion. -/
def splitCreditSlope (spread : K) : K :=
  let (a,b) := splitKernelMoments spread
  let u := sDiv a b
  let q2 := sDiv s1 (AlgScalar.sqrt (sAdd s1 (sMul spread spread)))
  sDiv (sMul (sMul u u) (sSub b q2)) (sQ 4 1)

/-- In the first moment tilt the private host loading occurs once.
Both the log RTT and the log odds of the split spread use this loading. -/
def firstOrderZ : K :=
  sDiv (sMul (sQ 7 5) (xiNetK s0 s1)) (AlgScalar.sqrt (sQ 2 1))

/-- Lower bound on E[RTT 1{RTT ≤ b}], in seconds. Subtract the entire
upper tail of each endpoint from the mean of the maximum. -/
def admittedRttMeanLower (pi b : K) (pairs : Nat) : K :=
  if AlgScalar.le b s0 then s0
  else
    let order := sSub s1 (centralCdfUpper pi (sNeg firstOrderZ) pairs)
    let tail := centralCdfUpper pi (sSub (AlgScalar.sqrt rttLogVariance) (rttZ b)) pairs
    let mean := sMul (sQ 2 1000) (sExp (sDiv rttLogVariance (sQ 2 1)))
    sMul mean (sMax s0 (sSub order tail))

/-- Upper bound on 1 + E[exp(Y)]/2 for the log odds Y in splitSpreadK.
The exponent is −6/5 + ((7/5)² + (14/25)² + (3/10)²)/2. -/
def splitOddsBudget (pi : K) (pairs : Nat) : K :=
  sAdd s1 (sMul (sExp (sQ (-91) 5000)) (centralCdfUpper pi firstOrderZ pairs))

/-- Both host scores must be small. Given the common network and route
innovations the private host scores are independent with identical laws.
The square of the marginal probability is therefore a lower bound. -/
def bothRttLower (pi b : K) (pairs : Nat) : K :=
  if AlgScalar.le b s0 then s0 else
    let p := sMax s0 (sSub s1 (centralCdfUpper pi (sNeg (rttZ b)) pairs))
    sMul p p

/-- A lower sum for E[(1 - RTT / k)₊²]. Each successive increment
of the squared fraction requires a smaller RTT. The existing precision
parameter controls the mesh as well as the normal integral. -/
def shortRttSum (pi k : K) (pairs : Nat) : Nat → K
  | 0 => s0
  | n+1 =>
    let frac := fun i => sDiv (AlgScalar.ofNat i) (AlgScalar.ofNat (pairs+1))
    let a := frac n
    let b := frac (n+1)
    let mass := bothRttLower pi (sMul k (sSub s1 b)) pairs
    sAdd (shortRttSum pi k pairs n) (sMul (sSub (sMul b b) (sMul a a)) mass)

/-- The lower sum uses the original completion scale. Subtracting it
from the budget only increases that scale, so the same sum remains valid. -/
def shortRttRefund (pi b : K) (pairs : Nat) : K :=
  let k := sDiv (admittedRttMeanLower pi b pairs) (splitOddsBudget pi pairs)
  shortRttSum pi k pairs pairs

def adjustedSplitBudget (pi b : K) (pairs : Nat) : K :=
  sSub (splitOddsBudget pi pairs) (shortRttRefund pi b pairs)

/-- Reference credit before recovering the short-path contribution. -/
def meanSplitCredit (pi b : K) (pairs : Nat) : K :=
  let m := admittedRttMeanLower pi b pairs
  sMul (splitCreditSlope (sQ 9 10)) (sDiv (sMul m m) (splitOddsBudget pi pairs))

/-- A joint lower bound on the discounted RTT second moment.
The two factors can depend on the same host and route innovations. -/
def splitCredit (pi b : K) (pairs : Nat) : K :=
  let m := admittedRttMeanLower pi b pairs
  sMul (splitCreditSlope (sQ 9 10)) (sDiv (sMul m m) (adjustedSplitBudget pi b pairs))

/-- Per-remote propagation error in seconds squared. -/
def staticOffsetSqUpper (pi b : K) (pairs : Nat) : K :=
  let cap := sMul (splitMomentCap (sQ 9 10)) (truncatedRttSqUpper pi b pairs)
  sMax s0 (sSub cap (splitCredit pi b pairs))

/-- For X standard normal and z = spread X/2, integrate
exp(-n z² + t X) cosh(z)^(2m). Each factor of cosh² shifts the
exponential by -spread, zero or spread. -/
def splitCoshMoment (spread n : K) : Nat → K → K
  | 0, t =>
    let d := sAdd s1 (sDiv (sMul n (sMul spread spread)) (sQ 2 1))
    sDiv (sExp (sDiv (sMul t t) (sMul (sQ 2 1) d))) (AlgScalar.sqrt d)
  | m+1, t =>
    let prev := splitCoshMoment spread n m
    let sides := sAdd (prev (sAdd t spread)) (prev (sSub t spread))
    sDiv (sAdd sides (sMul (sQ 2 1) (prev t))) (sQ 4 1)

/-- The alternating coefficients come from expanding (1 - Q)^4. -/
def splitFourth (a b c d : K) : K :=
  let ends := sAdd s1 d
  let even := sAdd ends (sMul (sQ 6 1) b)
  sDiv (sSub even (sMul (sQ 4 1) (sAdd a c))) (sQ 4 1)

/-- With q = exp(-z²), C = cosh² z and Q = q C, completing the square
with q (2 - Q) leaves (1 - Q)^4 / (4 C). Either completion is valid.
Clip roundoff below zero near a deterministic split. -/
def splitRefinedCap (spread : K) : K :=
  let (a,b) := splitKernelMoments spread
  let c := splitCoshMoment spread (sQ 3 1) 2 s0
  let d := splitCoshMoment spread (sQ 4 1) 3 s0
  sMax s0 (sMin (splitMomentCap spread) (splitFourth a b c d))

/-- Conditional second moment allowance for a *single* remote link.
The variable t is the RTT after the admission gate, zero if excluded. -/
def splitCharge (t spread : K) : K :=
  sMul (sMul t t) (splitRefinedCap spread)

/-- Distinct hosts have zero cross moment by reflection. The caller supplies
zero for a sender-local endpoint. -/
def pairSplitCharge {H : Type} [DecidableEq H] (i j : H) (a b : K) : K :=
  if i = j then s0 else sAdd a b

/-- Dropping the denominator C ≥ 1 bounds the remaining directional
integration error by E[(1 - Q)^4] / 4. -/
def splitChargeError (spread : K) : K :=
  let a := splitCoshMoment spread s1 1 s0
  let b := splitCoshMoment spread (sQ 2 1) 2 s0
  let c := splitCoshMoment spread (sQ 3 1) 3 s0
  let d := splitCoshMoment spread (sQ 4 1) 4 s0
  sMax s0 (splitFourth a b c d)

/-- Maximum approximation error per remote in seconds squared.
The topology factor and the synchronization price multiply this term. -/
def staticChargeError (pi b : K) (pairs : Nat) : K :=
  sMul (truncatedRttSqUpper pi b pairs) (splitChargeError (sQ 9 10))

/-- Single-regime Cramér-Lundberg M/H₂/1 backlog tail bound:
for a 2-phase hyperexponential queue with load `ρ ∈ [0, 1)` and phase means `m₁, m₂ > 0`,
`P(Q > h) ≤ ρ * exp (-(1 - ρ) * max 0 h / max m₁ m₂)`. -/
def mh2Tail (rho m1 m2 h : K) : K :=
  let hPos := sMax s0 h
  let mMax := sMax m1 m2
  let rate := sDiv (sSub s1 rho) mMax
  sMin s1 (sMul rho (sExp (sNeg (sMul rate hPos))))

/-- Share of a blind queue forecast assigned to the shorter phase.
Weight episodes by their expected work, since a packet samples time,
not episode starts. Discount that share for possible overlapping work
by (1 - ρ)(M - m)/(M - m + ρ m), where M and m are the longer and
shorter means. The numerator selects the shorter phase in either order.
At equal means the choice has no effect. -/
def shortWorkShare (rho w m1 m2 : K) : K :=
  let big := sMax m1 m2
  let small := sMin m1 m2
  let work1 := sMul w m1
  let work2 := sMul (sSub s1 w) m2
  let saving := sAdd (sMul work1 (sSub big m1)) (sMul work2 (sSub big m2))
  let denom := sMul (sAdd work1 work2) (sAdd (sSub big small) (sMul rho small))
  if AlgScalar.lt s0 denom then
    sMax s0 (sMin s1 (sDiv (sMul (sSub s1 rho) saving) denom))
  else s0

/-- A forecast for the level selector. Both components retain the
load-dependent slowdown. This is not a tail bound on switching paths. -/
def queueForecast (rho w m1 m2 h : K) : K :=
  let a := shortWorkShare rho w m1 m2
  let m := sMin m1 m2
  sAdd (sMul a (mh2Tail rho m m h)) (sMul (sSub s1 a) (mh2Tail rho m1 m2 h))

/-- Exact 2-phase hyperexponential single-episode lower bound on `P(Q > h)`:
even ignoring queueing superposition, the mixture `w * Exp(m₁) + (1 - w) * Exp(m₂)` gives
`P(Q > h) ≥ ρ * (w * exp (-h / m₁) + (1 - w) * exp (-h / m₂)) / (1 + ...)` — more precisely,
for a stationary M/H₂/1 queue, `P(Q > 0) = ρ` and conditioned on `Q > 0` the first ladder height
has exact survival `w_e * exp (-h / m₁) + (1 - w_e) * exp (-h / m₂)` where
`w_e = w * m₁ / (w * m₁ + (1 - w) * m₂)`, so
`P(Q > h) ≥ ρ * (w_e e^{-h/m₁} + (1 - w_e) e^{-h/m₂})`! -/
def mh2TailLower (rho w m1 m2 h : K) : K :=
  let hPos := sMax s0 h
  let meanD := sAdd (sMul w m1) (sMul (sSub s1 w) m2)
  let we := sDiv (sMul w m1) meanD
  let surv := sAdd (sMul we (sExp (sNeg (sDiv hPos m1))))
    (sMul (sSub s1 we) (sExp (sNeg (sDiv hPos m2))))
  sMin s1 (sMul rho surv)

/-- Single-regime episode entry rate `λ = ρ / (w * m₁ + (1 - w) * m₂)`. -/
def coxEntryRate (rho w m1 m2 : K) : K :=
  let meanDur := sAdd (sMul w m1) (sMul (sSub s1 w) m2)
  sDiv rho meanDur

/-- Rate of backlog crossings above threshold `h` (drives discontinuity rate). -/
def mh2CrossingRate (rho w m1 m2 h : K) : K :=
  let hPos := sMax s0 h
  let mMax := sMax m1 m2
  let lam := coxEntryRate rho w m1 m2
  sMul lam (sExp (sNeg (sDiv (sMul (sSub s1 rho) hPos) mMax)))

/-- Snapshot of a single regime parameter draw for a link `(sender → host r)` and its endpoints. -/
structure RegimeCell (K : Type) where
  xiNetS : K
  xiNetR : K
  xiOsS : K
  xiOsR : K
  xiCh : K
  xiPair : K
  baseRtt : K
  splitSpread : K
  baseSplit : K
  nicScaleS : K
  nicScaleR : K
  txNicS : K
  rxNicS : K
  txNicR : K
  rxNicR : K
  hostSkewStd : K
  hostWanderAmp : K
  hostPauseRhoS : K
  hostPauseM1S : K
  hostPauseM2S : K
  hostPauseWS : K
  hostPauseRhoR : K
  hostPauseM1R : K
  hostPauseM2R : K
  hostPauseWR : K
  medStormRhoS : K
  medStormM1S : K
  medStormM2S : K
  medStormWS : K
  stormCoupS : K
  linkPauseRho : K
  linkPauseM1 : K
  linkPauseM2 : K
  linkPauseW : K
  outageRho : K
  outageM1 : K
  outageM2 : K
  outageW : K
  stormLossRho : K
  stormLossM1 : K
  stormLossM2 : K
  stormLossW : K
  chStormRho : K
  chStormM1 : K
  chStormM2 : K
  chStormW : K
  chCoup : K
  macHolRho : K
  macHolM : K
  beaconPer : K
  beaconAmp : K
  dynPairAmp : K
  dynDirAmp : K
  dynJmpScale : K
  routeJmpRate : K
  txJitScaleS : K
  rxJitScaleR : K
  ownJitScale : K
  pktJitScale : K
  txJitRateS : K
  ownJitRate : K
  macFailQuiet : K
  macRetrySlot : K
  dropProb : K
  devCbScaleR : K
  devRepStd : K
  devQuantStep : K
  devOutProbR : K
  devBiasRhoR : K
  targetLat : K
  swRateHost : K
  swRateLink : K
  swRateCh : K
  swRateTarget : K

/-- Median local draw at macro coordinates `(xiNetS, xiNetR, xiOsS, xiOsR, xiCh)`. -/
def medianRegimeCell (xiNetS xiNetR xiOsS xiOsR xiCh : K) (gpVal : K) : RegimeCell K :=
  let wn := sMax xiNetS xiNetR
  let bRtt := baseRttK wn s0 s0
  let sp := splitSpreadK wn s0 s0
  let nicS := hostNicScaleK xiNetS s0
  let nicR := hostNicScaleK xiNetR s0
  { xiNetS := xiNetS, xiNetR := xiNetR, xiOsS := xiOsS, xiOsR := xiOsR
    xiCh := xiCh, xiPair := s0
    baseRtt := bRtt, splitSpread := sp, baseSplit := sigmoidK s0
    nicScaleS := nicS, nicScaleR := nicR
    txNicS := txNicBaseK nicS s0, rxNicS := rxNicBaseK nicS s0
    txNicR := txNicBaseK nicR s0, rxNicR := rxNicBaseK nicR s0
    hostSkewStd := skewScaleK s0, hostWanderAmp := wanderAmpK s0
    hostPauseRhoS := hostBlockLoadK xiOsS xiNetS s0 s0 s0 s0 gpVal gpVal false
    hostPauseM1S := hostPauseMean1K xiOsS s0, hostPauseM2S := hostPauseMean2K xiOsS s0
    hostPauseWS := hostPauseWeightK s0
    hostPauseRhoR := hostBlockLoadK xiOsR xiNetR s0 s0 s0 s0 gpVal gpVal false
    hostPauseM1R := hostPauseMean1K xiOsR s0, hostPauseM2R := hostPauseMean2K xiOsR s0
    hostPauseWR := hostPauseWeightK s0
    medStormRhoS := hostBlockLoadK xiOsS xiNetS s0 s0 s0 s0 gpVal gpVal true
    medStormM1S := hostStormMean1K xiNetS s0, medStormM2S := hostStormMean2K xiNetS s0
    medStormWS := hostStormWeightK xiNetS s0
    stormCoupS := stormCouplingK xiNetS s0 gpVal
    linkPauseRho := linkBlockLoadK wn s0 s0 s0 s0 gpVal gpVal false
    linkPauseM1 := linkPauseMean1K wn s0, linkPauseM2 := linkPauseMean2K wn s0
    linkPauseW := linkPauseWeightK s0
    outageRho := linkBlockLoadK wn s0 s0 s0 s0 gpVal gpVal true
    outageM1 := outageMean1K wn s0, outageM2 := outageMean2K wn s0
    outageW := outageWeightK wn s0
    stormLossRho := stormLossLoadK wn s0 s0 gpVal
    stormLossM1 := stormLossMean1K s0, stormLossM2 := stormLossMean2K s0
    stormLossW := stormLossWeightK s0
    chStormRho := channelStormLoadK xiCh s0 s0 gpVal
    chStormM1 := channelStormMean1K xiCh s0, chStormM2 := channelStormMean2K xiCh s0
    chStormW := channelStormWeightK xiCh s0
    chCoup := channelCouplingK wn s0 gpVal
    macHolRho := macHolLoadK wn s0, macHolM := macHolMeanK s0
    beaconPer := beaconPeriodK s0, beaconAmp := beaconAmpK wn s0
    dynPairAmp := dynBasePairAmpK wn s0, dynDirAmp := dynBaseDirAmpK wn s0 s0
    dynJmpScale := dynBaseJmpScaleK wn s0, routeJmpRate := routeJumpRateK s0
    txJitScaleS := txJitScaleK xiNetS s0, rxJitScaleR := txJitScaleK xiNetR s0
    ownJitScale := ownJitScaleK wn s0, pktJitScale := pktJitScaleK wn s0
    txJitRateS := txJitRateK xiNetS s0, ownJitRate := ownJitRateK wn s0
    macFailQuiet := macFailProbK wn s0 gpVal gpVal s0
    macRetrySlot := macRetrySlotK wn s0
    dropProb := dropProbK wn s0 s0 gpVal
    devCbScaleR := devCbScaleK xiOsR s0
    devRepStd := devRepStdK s0, devQuantStep := devQuantStepK s0
    devOutProbR := devOutProbK xiOsR s0 gpVal
    devBiasRhoR := devBiasLoadK xiOsR s0
    targetLat := targetLatencyK s0
    swRateHost := swRateHostK s0, swRateLink := swRateHostK s0
    swRateCh := swRateHostK s0, swRateTarget := swRateTargetK s0 }

/-- Irreducible gauge asymmetry RMS on link `(s, h)`:
`std((baseSplit - 1/2) * baseRtt) + std((txNic - rxNic)/2)`.
For `η = ν G`, `G ~ N(0,1)`, `sigmoid(η) - 1/2` has exact variance `≤ (ν/4)²` and lower bound
`≥ (ν / (4 * (1 + ν²)))²` (matching `UnifiedWorldGauge`). -/
def gaugeAsymRms (rc : RegimeCell K) : K :=
  let propAsym := sMul (sDiv rc.splitSpread (sQ 4 1)) rc.baseRtt
  let nicAsym := sMul (sQ 1 8) (sAdd rc.nicScaleS rc.nicScaleR)
  sAdd propAsym nicAsym

/-- Conservative lower bound on irreducible gauge asymmetry RMS (strictly accounting for sigmoid
curvature `1 / (1 + ν²)`). -/
def gaugeAsymRmsLower (rc : RegimeCell K) : K :=
  let nu2 := sMul rc.splitSpread rc.splitSpread
  let propLo := sMul (sDiv rc.splitSpread (sMul (sQ 4 1) (sAdd s1 nu2))) rc.baseRtt
  let nicLo := sMul (sQ 1 10) (sAdd rc.nicScaleS rc.nicScaleR)
  sAdd propLo nicLo

/-- One-way-minimum + two-half-window continuous slope sync RMS error (offset + slope
extrapolation + device timestamp filter + gauge asymmetry). -/
def syncRmsUpper (kn : EvalKnobs K) (rc : RegimeCell K) : K :=
  let nProbes := sMax s1 (sDiv kn.syncWin kn.syncTick)
  let busyFrac := sMin (sQ 9 10)
    (sAdd (sAdd (sAdd (sAdd rc.hostPauseRhoS rc.hostPauseRhoR) rc.linkPauseRho) rc.outageRho)
      (sAdd rc.medStormRhoS rc.chStormRho))
  let quietFrac := sMax (sQ 1 10) (sSub s1 busyFrac)
  let nEff := sMax s1 (sMul quietFrac nProbes)
  let nOwn := sMax s1 (sMul quietFrac (sMul rc.ownJitRate kn.syncWin))
  let nTx := sMax s1 (sMul quietFrac (sMul rc.txJitRateS kn.syncWin))
  let ePkt := sDiv rc.pktJitScale nEff
  let eOwn := sDiv rc.ownJitScale nOwn
  let eTxRx := sDiv (sAdd rc.txJitScaleS rc.rxJitScaleR) nTx
  let eBcn := sDiv (sMul rc.beaconAmp rc.beaconPer) nEff
  let eMin := sAdd (sAdd ePkt eOwn) (sAdd eTxRx eBcn)
  let eDyn := sAdd rc.dynDirAmp rc.dynJmpScale
  let slopeErr := sAdd (sDiv (sMul (sQ 4 1) eMin) kn.syncWin)
    (sDiv (sMul (sMul (sQ 2 1) rc.hostWanderAmp) kn.syncWin) (sQ 300 1))
  let eExtrap := sMul slopeErr kn.syncUpdatePeriod
  let eDev := sAdd (sDiv rc.devQuantStep (AlgScalar.sqrt (AlgScalar.ofNat (max 1 kn.devWin))))
    rc.devRepStd
  sAdd (sAdd (gaugeAsymRms rc) (sAdd eMin eDyn)) (sAdd eExtrap eDev)

/-- Probability that sync window has zero quiet probes in either half-window (charged at
hard-deadline fallback `L_hard = kn.maxLat + eSync` rather than `8 * maxLat`). -/
def syncFailProb (kn : EvalKnobs K) (rc : RegimeCell K) : K :=
  let halfWin := sDiv kn.syncWin (sQ 2 1)
  -- Window fails to contain a quiet probe only if a single queue backlog spans the entire halfWin
  -- or all probes fail independently
  let pQ := sAdd (sAdd (mh2Tail rc.hostPauseRhoS rc.hostPauseM1S rc.hostPauseM2S halfWin)
      (mh2Tail rc.hostPauseRhoR rc.hostPauseM1R rc.hostPauseM2R halfWin))
    (sAdd (sAdd (mh2Tail rc.linkPauseRho rc.linkPauseM1 rc.linkPauseM2 halfWin)
        (mh2Tail rc.outageRho rc.outageM1 rc.outageM2 halfWin))
      (sAdd (mh2Tail rc.medStormRhoS rc.medStormM1S rc.medStormM2S halfWin)
        (mh2Tail rc.chStormRho rc.chStormM1 rc.chStormM2 halfWin)))
  sMin s1 (sMul (sQ 2 1) pQ)

/-- Irreducible receiver hardware xrun sample-miss fraction upper bound at speaker `r`. -/
def rxXrunFrac (dep : EvalDep K) (rc : RegimeCell K) : K :=
  let halfLead := sDiv dep.speakerLead (sQ 2 1)
  let pHost := mh2Tail rc.hostPauseRhoR rc.hostPauseM1R rc.hostPauseM2R halfLead
  let pCb := sExp (sNeg (sDiv halfLead rc.devCbScaleR))
  sMin s1 (sAdd pHost pCb)

/-- Baseline non-queue delivery delay `D_base`. -/
def deliveryBaseDelay (dep : EvalDep K) (rc : RegimeCell K) : K :=
  let capD := sDiv (AlgScalar.ofNat dep.capBlock) dep.rate
  let outD := sDiv (AlgScalar.ofNat dep.outBlock) dep.rate
  let laD := sDiv (AlgScalar.ofNat dep.lookahead) dep.rate
  let prop := sAdd (sMul rc.baseSplit rc.baseRtt) (sAdd rc.txNicS rc.rxNicR)
  let dyn := sAdd (sAdd rc.dynPairAmp rc.dynDirAmp) rc.dynJmpScale
  let bcn := sMul rc.beaconAmp rc.beaconPer
  sAdd (sAdd (sAdd (sAdd capD outD) (sAdd dep.speakerLead laD)) prop) (sAdd dyn bcn)

/-- For a given MAC failure probability, price only delayed successes.
After k failures the packet succeeds with mass p^k (1-p). Backoff
multipliers 1, 2, 4 and 8 share one exponential. Exhaustion is separate. -/
def retryDelayMass (p slot slack : K) : K :=
  let x := sExp (sNeg (sDiv slack (sMul (sQ 8 1) slot)))
  let x2 := sMul x x
  let x4 := sMul x2 x2
  let x8 := sMul x4 x4
  sMul (sMul p (sSub s1 p)) (sAdd x8 (sMul p (sAdd x4 (sMul p (sAdd x2 (sMul p x))))))

/-- Keep shared delay at its full price. A second packet at handover
discounts only the remaining risk by the single-packet miss forecast.
It cannot remove a shared delay, even when there is time for two sends. -/
def handoverRisk (copy : Bool) (single shared : K) : K :=
  if copy then sAdd shared (sMul (sSub single shared) single) else single

/-- Aggregate jitter includes persistent transmitter, link and receiver
delays. For simultaneous sends we leave this whole tail, including the
packet jitter proxy, in the shared allowance. Queues are priced separately. -/
def attemptRisk (copy : Bool) (base rate slot scale slack : K) : K :=
  let jitter := sExp (sNeg (sDiv slack scale))
  let single := sMin s1 (sAdd base (sAdd jitter (retryDelayMass rate slot slack)))
  handoverRisk copy single (sMin s1 jitter)

/-- A retransmission starts later than the original. It can spend only
the remaining time, even if the first attempt missed the deadline. This
is a forecast for the sender. The service proof prices the actual copies. -/
def repairRisk (copy : Bool) (base rate slot scale lag slack : K) : K :=
  let first := attemptRisk copy base rate slot scale slack
  let elapsed := sMax s0 lag
  if AlgScalar.lt elapsed slack then
    sMul first (attemptRisk false base rate slot scale (sSub slack elapsed))
  else first

/-- Shared by the delivery and crossing forecasts. The jitter deadline
is relative to the first attempt, including the wait for feedback. -/
def packetMissForecast (dep : EvalDep K) (kn : EvalKnobs K) (rc : RegimeCell K) (hJ : K) : K :=
  let jScale := sMax (sQ 1 1000000)
    (sAdd (sAdd rc.txJitScaleS rc.rxJitScaleR) (sAdd rc.ownJitScale rc.pktJitScale))
  let pMac2 := sMul rc.macFailQuiet rc.macFailQuiet
  let pMac5 := sMul (sMul pMac2 pMac2) rc.macFailQuiet
  let capD := sDiv (AlgScalar.ofNat dep.capBlock) dep.rate
  let retxMinH := sAdd (sMul kn.retxRttMult rc.baseRtt) capD
  repairRisk kn.immediateCopy (sAdd rc.dropProb pMac5) rc.macFailQuiet rc.macRetrySlot
    jScale retxMinH hJ

/-- Fraction of slack left for packet jitter and feedback after queues.
Keep the allocation meaningful for every choice of the input. -/
def forecastJitterShare (kn : EvalKnobs K) : K :=
  sMax s0 (sMin s1 kn.jitterShare)

/-- Blind delivery forecast for a fixed allocation of the slack between
shared queues and jitter including the price of delayed MAC successes. -/
def lateDeliveryAt (dep : EvalDep K) (kn : EvalKnobs K) (rc : RegimeCell K)
    (L eSync queue jitter : K) : K :=
  let dBase := deliveryBaseDelay dep rc
  let h := sSub (sSub L dBase) eSync
  if AlgScalar.le h s0 then s1
  else
    let hQ := sMul queue h
    let hJ := sMul jitter h
    let pHostS := queueForecast rc.hostPauseRhoS rc.hostPauseWS rc.hostPauseM1S rc.hostPauseM2S hQ
    let pHostR := queueForecast rc.hostPauseRhoR rc.hostPauseWR rc.hostPauseM1R rc.hostPauseM2R hQ
    let pLinkP := queueForecast rc.linkPauseRho rc.linkPauseW rc.linkPauseM1 rc.linkPauseM2 hQ
    let pOut := queueForecast rc.outageRho rc.outageW rc.outageM1 rc.outageM2 hQ
    let pMed := queueForecast rc.medStormRhoS rc.medStormWS rc.medStormM1S rc.medStormM2S
      (sDiv hQ (sMax (sQ 1 100) rc.stormCoupS))
    let pCh := queueForecast rc.chStormRho rc.chStormW rc.chStormM1 rc.chStormM2
      (sDiv hQ (sMax (sQ 1 100) rc.chCoup))
    let pHol := mh2Tail rc.macHolRho rc.macHolM rc.macHolM hQ
    let pLoss := packetMissForecast dep kn rc hJ
    let pStormGate := sMul (sMin s1 (sAdd rc.medStormRhoS rc.chStormRho))
      (queueForecast rc.stormLossRho rc.stormLossW rc.stormLossM1 rc.stormLossM2 hQ)
    sMin s1 (sAdd (sAdd (sAdd pHostS pHostR) (sAdd pLinkP pOut))
      (sAdd (sAdd pMed pCh) (sAdd (sAdd pHol pStormGate) pLoss)))

/-- Both attempts reserve the same amount of time for shared queues.
Only the remaining jitter allowance can cover feedback and a retry. -/
def lateDeliveryProb (dep : EvalDep K) (kn : EvalKnobs K) (rc : RegimeCell K)
    (L eSync : K) : K :=
  let j := forecastJitterShare kn
  lateDeliveryAt dep kn rc L eSync (sSub s1 j) j

/-- Renewal-reward crossing rate of level `L` (discontinuities/s). -/
def lateCrossingRate (dep : EvalDep K) (kn : EvalKnobs K) (rc : RegimeCell K)
    (L eSync : K) : K :=
  let dBase := deliveryBaseDelay dep rc
  let h := sSub (sSub L dBase) eSync
  if AlgScalar.le h s0 then sDiv dep.rate (AlgScalar.ofNat (max 1 dep.outBlock))
  else
    let j := forecastJitterShare kn
    let hQ := sMul (sSub s1 j) h
    let r1 := mh2CrossingRate rc.hostPauseRhoS rc.hostPauseWS rc.hostPauseM1S rc.hostPauseM2S hQ
    let r2 := mh2CrossingRate rc.hostPauseRhoR rc.hostPauseWR rc.hostPauseM1R rc.hostPauseM2R hQ
    let r3 := mh2CrossingRate rc.linkPauseRho rc.linkPauseW rc.linkPauseM1 rc.linkPauseM2 hQ
    let r4 := mh2CrossingRate rc.outageRho rc.outageW rc.outageM1 rc.outageM2 hQ
    let r5 := mh2CrossingRate rc.chStormRho rc.chStormW rc.chStormM1 rc.chStormM2
      (sDiv hQ (sMax (sQ 1 100) rc.chCoup))
    let rX := mh2CrossingRate rc.hostPauseRhoR rc.hostPauseWR rc.hostPauseM1R rc.hostPauseM2R
      (sDiv dep.speakerLead (sQ 2 1))
    -- Independent loss crossing rate (not total queue duration!)
    let hJ := sMul j h
    let pLoss := packetMissForecast dep kn rc hJ
    let blkRate := sDiv dep.rate (AlgScalar.ofNat (max 1 dep.outBlock))
    sAdd (sAdd (sAdd r1 r2) (sAdd r3 r4)) (sAdd (sAdd r5 rX) (sMul pLoss blkRate))

/-- Legacy static diagnostic at level L. Its queue term now uses the
same two-duration forecast as the sender. Neither that prediction nor the
resulting diagnostic is a proved upper bound on physical playback. -/
def cellUpperAtLevel (dep : EvalDep K) (kn : EvalKnobs K) (rc : RegimeCell K) (L : K) :
    CostVec K :=
  let eSync := syncRmsUpper kn rc
  let pSyncFail := syncFailProb kn rc
  let pX := rxXrunFrac dep rc
  let pLate := lateDeliveryProb dep kn rc L eSync
  let pMute := sMin s1 (sAdd (sAdd pX pLate) pSyncFail)
  let rOut := sMul dep.rate (sExp maxClockLogRateK)
  let dClk := sSub (sExp (sMul (sQ 2 1) maxClockLogRateK)) s1
  let disc := lateCrossingRate dep kn rc L eSync
  -- Exact `missedAt`: `0` on continuous steps, `1` on muted samples, plus at most
  -- `dClk * pMute` clock-drift excess during gaps + `(2 * eSync * rate + 2) * disc` resume skip!
  let resumeSkip := sMul (sAdd (sMul (sMul (sQ 2 1) eSync) dep.rate) (sQ 2 1)) disc
  let missedCore := sAdd (sMul rOut (sMul (sAdd s1 dClk) pMute)) resumeSkip
  -- Roughness/s: jump roughness `(2u + 2κ)² * rOut * disc` + continuous pace term `O(u²)`
  let e2k := sExp (sMul (sQ 2 1) maxClockLogRateK)
  let em2k := sExp (sNeg (sMul (sQ 2 1) maxClockLogRateK))
  let stepSpan := sSub (sMul (sAdd s1 kn.speedBound) e2k) (sMul (sSub s1 kn.speedBound) em2k)
  let jumpRoughCap := sMul (sMul stepSpan stepSpan) rOut
  let rough := sAdd (sMul jumpRoughCap disc) (sQ 1 10)
  -- Sync cost (s²): when `syncFailProb` triggers, host sets `ready := false` and MUTES
  -- (`plays = none`), so `syncCost = 0`, `latencyCost = 0`, `trackingCost = 0` on unsynced blocks!
  -- Only played (synced) blocks incur `syncCost ≤ ((R - 1) / (2 * R)) * (2 * eSync)²`.
  let rFac := if dep.numSpeakers ≤ 1 then s0
    else sDiv (AlgScalar.ofNat (dep.numSpeakers - 1)) (AlgScalar.ofNat (2 * dep.numSpeakers))
  let pairErr := sMul (sQ 2 1) eSync
  let sync := sMul rFac (sMul pairErr pairErr)
  -- Latency (s) & tracking (s²): bounded by `L + eSync` on played blocks (0 on muted blocks)
  let lat := sAdd L eSync
  let trkDiff := sAdd (AlgScalar.abs (sSub L rc.targetLat)) eSync
  let trk := sMul trkDiff trkDiff
  { sync := sync, latency := lat, tracking := trk
    roughness := rough, missed := sMin rOut missedCore, discontinuities := disc }

/-- Heuristic grid, sampling and adaptation costs for the static diagnostic.
These estimates play no role in the full-prior proof. -/
def onlineErmRegret (dep : EvalDep K) (kn : EvalKnobs K) (rc : RegimeCell K) (L : K) :
    CostVec K :=
  let gN := AlgScalar.ofNat (max 1 kn.latGrid)
  let dGrid := sDiv (sMul (sQ 2 1) (AlgScalar.sqrt (sMul (sMax (sQ 1 1000) L) kn.maxLat))) gN
  let eSync := syncRmsUpper kn rc
  let pLate := lateDeliveryProb dep kn rc L eSync
  let rOut := sMul dep.rate (sExp maxClockLogRateK)
  -- Localized relative-Bernstein excess risk from finite ERM window + `wn` posterior spread `±0.35`
  let nEff := sMax s1 (sDiv kn.ermWindowDur (sQ 1 4))
  let relUnc := sMin s1 (sAdd (sDiv (sQ 1 2) (AlgScalar.sqrt nEff)) (sQ 1 3))
  let pRegMiss := sMul relUnc pLate
  -- Regime-switching lag: `minRtt`/jitter re-estimate in `min(ermWindowDur, 2 s)`, live `targetLat`
  -- tracks in 1 RTT (so `target` switches incur `O(baseRtt)`, not `maxLat²`!)
  let lamNet := sAdd (sAdd rc.swRateHost rc.swRateLink) rc.swRateCh
  let adaptLag := sMin kn.ermWindowDur (sQ 2 1)
  let swNetFrac := sMin (sQ 1 4) (sMul lamNet adaptLag)
  let swTgtFrac := sMin (sQ 1 4) (sMul rc.swRateTarget (sAdd rc.baseRtt (sQ 1 20)))
  let missReg := sMul rOut (sAdd pRegMiss (sMul swNetFrac (sMin s1 (sMul (sQ 2 1) pLate))))
  let latReg := sAdd dGrid (sMul swNetFrac (sAdd L (sQ 1 20)))
  let trkDiff := AlgScalar.abs (sSub L rc.targetLat)
  let trkReg := sAdd (sMul dGrid (sAdd dGrid (sMul (sQ 2 1) trkDiff)))
    (sAdd (sMul swNetFrac (sMul trkDiff trkDiff))
      (sMul swTgtFrac (sMul rc.targetLat rc.targetLat)))
  let discReg := sMul (sAdd lamNet rc.swRateTarget) (sQ 2 1)
  { sync := s0, latency := latReg, tracking := trkReg
    roughness := s0, missed := missReg, discontinuities := discReg }

/-- Minimize the diagnostic score over the delay grid. The optional
heuristic overhead does not certify the resulting score. -/
def optimalLevelGrid (dep : EvalDep K) (w : EvalWeights K) (kn : EvalKnobs K)
    (rc : RegimeCell K) (includeRegret : Bool := true) : K × CostVec K :=
  let gN := max 1 kn.latGrid
  let evalAt (L : K) : CostVec K :=
    let base := cellUpperAtLevel dep kn rc L
    if includeRegret then base.add (onlineErmRegret dep kn rc L) else base
  let c0 := evalAt s0
  let res := (List.range gN).foldl (fun (acc : K × CostVec K × K) (idx : Nat) =>
    let i := idx + 1
    let frac := sDiv (AlgScalar.ofNat i) (AlgScalar.ofNat gN)
    let L := sMul kn.maxLat (sMul frac frac)
    let c := evalAt L
    let v := c.weightedSum w
    if AlgScalar.lt v acc.2.2 then (L, c, v) else acc) (s0, c0, c0.weightedSum w)
  (res.1, res.2.1)

/-- Tighter per-cell causal + gauge oracle lower bound `F_cell(dep, w, rc)`:
1. Irreducible receiver xruns (`hostPaused(R) + devCbJitter > speakerLead`),
2. Irreducible gauge asymmetry sync variance (`((R-1)/(2R)) * gaugeAsymRmsLower²`),
3. Irreducible causal newsvendor floor `inf_{L ≥ 0} [c.latency * (1-p) * L +
   c.tracking * (1-p) * (L - target)² + c.missed * rLo * P_causal(D > L)]`,
   where `P_causal(D > L)` uses the maximum of ALL 5 independent causal queues
   (`outage`, `linkPause`, `hostPause(S)`, `stormCoup * medStorm`, `chCoup * chStorm`)
   plus `hostPause(R)` xruns and base propagation + block delay! -/
def cellLowerBound (dep : EvalDep K) (w : EvalWeights K) (kn : EvalKnobs K)
    (rc : RegimeCell K) : CostVec K :=
  let rLo := sMul dep.rate (sExp (sNeg maxClockLogRateK))
  let pHostX := mh2TailLower rc.hostPauseRhoR rc.hostPauseWR rc.hostPauseM1R rc.hostPauseM2R
    dep.speakerLead
  let pCbX := sExp (sNeg (sDiv dep.speakerLead rc.devCbScaleR))
  let pXLo := sMin s1 (sMax pHostX pCbX)
  let rFac := if dep.numSpeakers ≤ 1 then s0
    else sDiv (AlgScalar.ofNat (dep.numSpeakers - 1)) (AlgScalar.ofNat (2 * dep.numSpeakers))
  let gRms := gaugeAsymRmsLower rc
  let syncLo := sMul rFac (sMul gRms gRms)
  let capD := sDiv (AlgScalar.ofNat dep.capBlock) dep.rate
  let dMin := sAdd (sAdd capD dep.speakerLead)
    (sAdd (sMul rc.baseSplit rc.baseRtt) (sAdd rc.txNicS rc.rxNicR))
  let gN := max 1 kn.latGrid
  let evalL (L : K) : CostVec K :=
    if AlgScalar.lt L dMin then
      { sync := syncLo, latency := s0, tracking := s0, roughness := s0
        missed := rLo, discontinuities := s0 }
    else
      let h := sSub L dMin
      let pOut := mh2TailLower rc.outageRho rc.outageW rc.outageM1 rc.outageM2 h
      let pLp  := mh2TailLower rc.linkPauseRho rc.linkPauseW rc.linkPauseM1 rc.linkPauseM2 h
      let pHs  := mh2TailLower rc.hostPauseRhoS rc.hostPauseWS rc.hostPauseM1S rc.hostPauseM2S h
      let pMed := mh2TailLower rc.medStormRhoS rc.medStormWS rc.medStormM1S rc.medStormM2S
        (sDiv h (sMax (sQ 1 100) rc.stormCoupS))
      let pCh  := mh2TailLower rc.chStormRho rc.chStormW rc.chStormM1 rc.chStormM2
        (sDiv h (sMax (sQ 1 100) rc.chCoup))
      -- Independent causal queues: `1 - ∏ (1 - p_i) ≥ max p_i` (exact union by independence!)
      let pNet := sSub s1 (sMul (sMul (sMul (sSub s1 pOut) (sSub s1 pLp))
        (sMul (sSub s1 pHs) (sSub s1 pMed))) (sSub s1 pCh))
      let pMissLo := sSub s1 (sMul (sSub s1 pXLo) (sSub s1 pNet))
      let trkDiff := sSub L rc.targetLat
      { sync := syncLo
        latency := sMul (sSub s1 pMissLo) L
        tracking := sMul (sSub s1 pMissLo) (sMul trkDiff trkDiff)
        roughness := s0
        missed := sMul rLo pMissLo
        discontinuities := s0 }
  let c0 := evalL s0
  ((List.range gN).foldl (fun (acc : CostVec K × K) (idx : Nat) =>
    let i := idx + 1
    let frac := sDiv (AlgScalar.ofNat i) (AlgScalar.ofNat gN)
    let L := sMul kn.maxLat (sMul frac frac)
    let c := evalL L
    let v := c.weightedSum w
    if AlgScalar.lt v acc.2 then (c, v) else acc) (c0, c0.weightedSum w)).1

end Calculations

end Unisono.Solutions.Adaptive.UnifiedBoundKernel
