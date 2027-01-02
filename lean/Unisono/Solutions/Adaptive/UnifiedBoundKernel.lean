-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Spec.Models.UnifiedWorldKernel

/-!
# Shared cost formulas and delivery forecasts

The native evaluator uses `Float` and the proofs use `ℝ`. The controller
estimates deadline risk from observed link statistics. Its forecasts are
inputs to its decisions. A bound on their accuracy requires a separate proof.
-/

@[expose] public section

namespace Unisono.Solutions.Adaptive.UnifiedBoundKernel

open Unisono.Spec.UnifiedWorldKernel

/-- Deployment parameters shared between proofs and evaluator. -/
structure EvalDep (K : Type) where
  rate : K
  capBlock : Nat
  outBlock : Nat
  capBuffer : Nat
  speakerLead : K
  lookahead : Nat

/-- All five objective weights (always symbolic/parametric, never hardcoded). -/
structure EvalWeights (K : Type) where
  sync : K
  latency : K
  tracking : K
  roughness : K
  missed : K

/-- Forecast inputs. -/
structure EvalKnobs (K : Type) where
  syncWin : K
  syncTick : K
  syncUpdatePeriod : K
  devWin : Nat
  retxRttMult : K
  jitterShare : K
  /-- Derived from the two wire budgets and the handover span. -/
  immediateCopy : Bool

/-- Per-objective cost breakdown across all five canonical `Objectives.lean` components. -/
structure CostVec (K : Type) where
  sync : K
  latency : K
  tracking : K
  roughness : K
  missed : K

section Calculations

variable {K : Type} [WorldScalar K] [prior : Unisono.Spec.WorldPrior K]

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

/-- Limit the price gradient so a miss can pay for all earlier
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

/-- Grid for the offline miss budget, including both endpoints. -/
def advanceBudgetAt (available : K) (parts i : Nat) : K :=
  sMul available (sDiv (AlgScalar.ofNat i) (AlgScalar.ofNat (max 1 parts)))

/-- The credited total already caps every frame at z. The deficit
is paid once, independently of the number of deadline intervals. -/
def cappedAdvanceValue (cost forced early deficit z budget total : K) : K :=
  sAdd (forcedPrice cost budget forced early) (sMax s0 (sSub total (sMul z deficit)))

def CostVec.weightedSum (w : EvalWeights K) (c : CostVec K) : K :=
  sAdd (sAdd (sAdd (sAdd
    (sMul w.sync c.sync)
    (sMul w.latency c.latency))
    (sMul w.tracking c.tracking))
    (sMul w.roughness c.roughness))
    (sMul w.missed c.missed)

def CostVec.add (a b : CostVec K) : CostVec K :=
  ⟨sAdd a.sync b.sync, sAdd a.latency b.latency, sAdd a.tracking b.tracking,
   sAdd a.roughness b.roughness, sAdd a.missed b.missed⟩

def CostVec.scale (s : K) (a : CostVec K) : CostVec K :=
  ⟨sMul s a.sync, sMul s a.latency, sMul s a.tracking,
   sMul s a.roughness, sMul s a.missed⟩

def CostVec.zero : CostVec K := ⟨s0, s0, s0, s0, s0⟩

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

/- Inputs for the analytical reports. Derive these from the same population
as the simulator. -/

def squared (x : K) : K := sMul x x

def networkVariance : K :=
  sAdd (squared prior.sharedNetwork) (squared prior.privateNetwork)

/-- Variance of a Gaussian response plus independent noise. -/
def responseVariance (slope variance sd : K) : K :=
  sAdd (sMul (squared slope) variance) (squared sd)

/-- A pair shares the route innovation and uses independent residual marks. -/
def pairVariance (slope route sd : K) : K :=
  responseVariance slope (sAdd networkVariance (squared route)) sd

def rttLogVariance : K := pairVariance prior.rtt.slope prior.routeRtt prior.rtt.logSd

def rttPrivateLoad : K := sMul prior.rtt.slope prior.privateNetwork

def inverseRttMedian : K := sDiv s1 prior.rtt.median

def endpointRttMeanScale : K := sMul (sQ 2 1) prior.rtt.median

def endpointRttSqScale : K := sMul (sQ 2 1) (squared prior.rtt.median)

def rttZ (b : K) : K :=
  sDiv (sLog (sMul inverseRttMedian b)) (AlgScalar.sqrt rttLogVariance)

/-- Upper tail of one endpoint's propagation delay at a positive ceiling. -/
def endpointRttTail (pi b : K) (pairs : Nat) : K :=
  sMin s1 (centralCdfUpper pi (sNeg (rttZ b)) pairs)

/-- Standard deviation of the common part of the two log round trips.
Keep the three contributions separate to avoid subtracting variances. -/
def sharedRttSd : K :=
  AlgScalar.sqrt (sAdd (sAdd (squared (sMul prior.rtt.slope prior.sharedNetwork))
    (squared (sMul prior.rtt.slope prior.routeRtt))) (squared prior.rtt.logSd))

/-- Private normal thresholds run from √n to −√n in steps of 1/√n.
At zero resolution only the central threshold is used. -/
def rttNode (pairs i : Nat) : K :=
  sDiv (sSub (AlgScalar.ofNat pairs) (AlgScalar.ofNat i))
    (AlgScalar.sqrt (AlgScalar.ofNat (max 1 pairs)))

/-- Lower sum for the expected squared positive part of a minus the
conditional pass probability. At a private threshold v, a common log
delay above t − load × v implies conditional probability at most Φ(v).
Charge only the increase over the greatest previous squared deviation. -/
def rttDeviationSum (pi t a : K) (pairs : Nat) : Nat → K × K
  | 0 => (s0, s0)
  | i+1 =>
    let (prev, paid) := rttDeviationSum pi t a pairs i
    let v := rttNode pairs i
    let limit := sDiv (sSub t (sMul rttPrivateLoad v)) sharedRttSd
    let mass := sMax s0 (sSub s1 (centralCdfUpper pi limit pairs))
    let next := sMax prev (squared (sMax s0 (sSub a (centralCdfUpper pi v pairs))))
    (next, sAdd paid (sMul (sSub next prev) mass))

/-- Both sides of the squared deviation. Reflect the common and
private normals to price a conditional pass probability above a. -/
def rttDeviation (pi b a : K) (pairs : Nat) : K :=
  if AlgScalar.le (rttPrivateLoad : K) s0 then s0 else
    let t := sLog (sMul inverseRttMedian b)
    let n := 2 * pairs + 1
    sAdd (rttDeviationSum pi t a pairs n).2 (rttDeviationSum pi (sNeg t) (sSub s1 a) pairs n).2

/-- Given the shared network and route innovations, the two private
scores are independent. Use the square of the marginal pass bound
plus the conditional deviation. A nonpositive slope needs only one
endpoint. Keep the small tail in factored form. -/
def forcedMuteProbUpper (pi b : K) (pairs : Nat) : K :=
  if AlgScalar.le b s0 then s1 else
    let q := endpointRttTail pi b pairs
    if AlgScalar.le prior.rtt.slope s0 then q else
      sMax s0 (sSub (sMul q (sSub (sQ 2 1) q)) (rttDeviation pi b (sSub s1 q) pairs))

/-- The directional amplitude and base RTT use the same Gaussian route draw.
Tilting that draw moves the RTT cutoff in the opposite direction. -/
def directionGate (gate tilt : K) : K :=
  sMul gate (sExp (sNeg (sMul (sMul prior.rtt.slope prior.routeRtt) tilt)))

/-- Weight admission by exp(α × one host score). Exponential tilting
shifts this endpoint by its variance and its peer only by the shared
variance, both times α. A decreasing RTT response admits either
endpoint, so bound the union as well as the untruncated moment. -/
def admittedNetExpUpper (pi α b : K) : K :=
  if AlgScalar.le b s0 then s0 else
    let mass := fun covariance =>
      let shift := sMul prior.rtt.slope (sMul α covariance)
      let z := sDiv (sSub (sLog (sMul inverseRttMedian b)) shift) (AlgScalar.sqrt rttLogVariance)
      normalCdfUpper pi z
    let own := mass networkVariance
    let prob := if AlgScalar.le s0 prior.rtt.slope then own
      else sMin s1 (sAdd own (mass (squared prior.sharedNetwork)))
    sMul (sExp (sDiv (sMul (squared α) networkVariance) (sQ 2 1))) prob

/-- Mean and second moment bounds for half the round-trip NIC delay,
with zero charge above the propagation gate. The two directions at each
host share one scale and split it into complementary fractions. -/
def admittedNicMoments (pi b : K) : K × K :=
  let scale := sMul prior.nicShare prior.nic.median
  let moment := fun k =>
    let noise := sExp (sDiv (squared (sMul k prior.nic.logSd)) (sQ 2 1))
    sMul noise (admittedNetExpUpper pi (sMul k prior.nic.slope) b)
  (sMul scale (moment s1), sMul (squared scale) (moment (sQ 2 1)))

/-- Exponential work and start-rate envelopes for one queue. The same
latent score drives the load and durations, so subtract their slopes
before integrating. The two inverse durations cover any mixture weight.
Count two endpoints only for the maximum used by directed links. -/
def queueMoments (cap endpoints variance : K) (load : Unisono.Spec.Logit K)
    (lengths : Unisono.Spec.Durations K) : K × K :=
  let scale := sMul cap endpoints
  let bound := sAdd load.intercept s1
  let workVar := responseVariance load.slope variance load.sd
  let rateVar := sAdd (responseVariance (sSub load.slope lengths.slope) variance load.sd)
    (squared lengths.logSd)
  let freq := sAdd (sDiv s1 lengths.first) (sDiv s1 lengths.second)
  (sMul scale (sExp (sAdd bound (sDiv workVar (sQ 2 1)))),
   sMul (sMul scale freq) (sExp (sAdd bound (sDiv rateVar (sQ 2 1)))))

/-- One sign of the half-logit in the geometric mean bound on
two-phase queue starts. The score moment accounts for the shared
dependence of load, durations and mixture on the environment. -/
def mixedQueueTerm (cap score a : K) (l : Unisono.Spec.Logit K)
    (d : Unisono.Spec.Durations K) : K :=
  let two := sAdd s1 s1
  let center := sSub (sAdd (sAdd l.intercept s1) (sMul a prior.mixtureCenter))
    (sDiv (sAdd (sLog d.first) (sLog d.second)) two)
  let variance := sAdd (sAdd (squared l.sd) (squared (sMul a prior.mixtureWidth)))
    (sDiv (squared d.logSd) two)
  sMul (sMul cap score) (sExp (sAdd center (sDiv variance two)))

/-- The OS score has unit variance. Only the load and durations
depend on it, so the same score moment works for both signs. -/
def hostMixTerm (a : K) : K :=
  let diff := sSub prior.osLoad.slope prior.osPause.slope
  let score := sExp (sDiv (squared diff) (sAdd s1 s1))
  mixedQueueTerm prior.hostLoadCap score a prior.osLoad prior.osPause

/-- Host work and start rate before time modulation. For skewed
mixtures the sum of reciprocal durations can still be smaller. -/
def hostPauseMoments : K × K :=
  let os := queueMoments prior.hostLoadCap s1 s1 prior.osLoad prior.osPause
  let two := sAdd s1 s1
  let half := sDiv s1 two
  let mixed := sDiv (sAdd (hostMixTerm half) (hostMixTerm (sNeg half))) two
  (os.1, sMin os.2 mixed)

/-- Persistent timestamp bias. A regime draws an episode load, an
independent duration mean, and an independent signed amplitude. The
duration and its reciprocal have the same lognormal spread factor.
The outputs are work per second, episode starts per second, the bound
on load times mean duration, and the second moment of the amplitude. -/
def biasMoments : K × K × K × K :=
  let l := prior.biasLoad
  let d := prior.biasDuration
  let a := prior.biasSize
  let two := sQ 2 1
  let halfVariance (s : K) := sDiv (squared s) two
  let base := sAdd (sAdd l.intercept (halfVariance l.slope)) (halfVariance l.sd)
  let shifted := sExp (sAdd base (halfVariance d.logSd))
  (sMul prior.biasCap (sExp base),
   sMul (sMul prior.biasCap (sDiv s1 d.median)) shifted,
   sMul (sMul prior.biasCap d.median) shifted,
   sMul (squared a.median) (sExp (sMul two (squared a.logSd))))

/-- The backward maximum charges each increment's variance once. The
exponential mark second moment contributes two, and the linear boundary
has slope equal to the spare capacity. -/
def backlogFactor (cap : K) : K :=
  sDiv (sQ 2 1) (sSub s1 cap)

/-- Count the initial regime and all subsequent redraws over a fixed interval.
The squared intensity has a different lognormal tilt from the mean. -/
def regimeCountMoments (law : Unisono.Spec.Scale K) (width : K) : K × K :=
  let rate := scaleDrawK law (sDiv law.logSd (sQ 2 1))
  let rateSq := squared (scaleDrawK law law.logSd)
  let changes := sMul rate width
  (sAdd s1 changes, sAdd (sAdd s1 (sMul (sQ 3 1) changes)) (sMul rateSq (squared width)))

/-- The logit obeys sigmoid(x)^k ≤ exp(βx) for any 0 ≤ β ≤ k.
Minimize the ungated Gaussian exponential moment before accounting
for the correlation of the load score with admission. -/
def beaconTilt (k : Nat) : K :=
  let law := prior.beaconLoad
  let v := responseVariance law.slope networkVariance law.sd
  sMin (AlgScalar.ofNat k) (sMax s0 (sDiv (sNeg law.intercept) v))

/-- On a deterministic window, charge the largest buffering amplitude.
Bounding the maximum of powers by their sum costs one expected regime
count for any order. The period persists across switches. -/
def beaconWindowMoment (pi b width : K) (k : Nat) : K :=
  let two := sQ 2 1
  let n : K := AlgScalar.ofNat k
  let period := prior.beaconPeriod
  let law := prior.beaconLoad
  let horizon := (regimeCountMoments prior.linkSwitchRate width).1
  let β : K := beaconTilt k
  let mass := sMul two (admittedNetExpUpper pi (sMul β law.slope) b)
  let tilt := sExp (sDiv (squared (sMul β law.sd)) two)
  let factor := sMul (sMul (sExp (sMul β law.intercept)) tilt) (sMul horizon mass)
  let base := sExp (sAdd (sMul n (sLog period.median))
    (sDiv (squared (sMul n period.logSd)) two))
  let cap := sExp (sMul n (sLog prior.beaconCap))
  sMul (sMul base cap) (sMin (admittedNetExpUpper pi s0 b) factor)

/-- Bound the weighted active fraction and squared timestamp excursion for a
window of the given duration. Activity may span multiple host regimes. -/
def biasWindow (width : K) : K × K :=
  let (_, rate, workDuration, amplitudeSq) : K × K × K × K := biasMoments
  let variance := sMul (backlogFactor prior.biasCap) workDuration
  let overlap := sMul (sQ 2 1) (AlgScalar.sqrt (sMul variance rate))
  let active := sMin s1 (sAdd overlap (sMul rate width))
  let count := (regimeCountMoments prior.hostSwitchRate width).1
  (active, sMul (sMul amplitudeSq active) count)

/-- Fourth moment envelope for exponential callback jitter. The factorial
is the fourth moment of a unit exponential. Volatility contributes at
most exp(4), and the fourth power tilts the Gaussian by four. -/
def callbackFourth : K :=
  let v := responseVariance prior.callback.slope s1 prior.callback.logSd
  let power := sQ 4 1
  sMul (sMul (sQ 24 1) (squared (squared prior.callback.median)))
    (sExp (sAdd power (sDiv (sMul (squared power) v) (sQ 2 1))))

/-- Fourth-power tail coefficient after integrating the unit exponential
at fixed callback scale. The maximum of x⁴ exp(-x) is at x = 4. The
factorial removes the exponential moment already in callbackFourth. -/
def callbackTailFourth : K :=
  let four := AlgScalar.ofNat 4
  sMul callbackFourth
    (sDiv (sMul (squared (squared four)) (sExp (sNeg four))) (AlgScalar.ofNat 24))

def disruptionMoments : K × K × K :=
  let os : K × K := hostPauseMoments
  let link := queueMoments prior.linkLoadCap (sQ 2 1) networkVariance prior.linkLoad prior.linkPause
  let outage := queueMoments prior.linkLoadCap (sQ 2 1) networkVariance prior.outageLoad prior.outage
  let medium := queueMoments prior.hostLoadCap s1 networkVariance prior.mediumLoad prior.mediumStorm
  let channel := queueMoments prior.channelLoadCap s1 s1 prior.channelLoad prior.channelStorm
  let total (f : K × K → K) :=
    sAdd (sAdd (sAdd (sAdd (f os) (f link)) (f outage)) (f medium)) (f channel)
  (total Prod.fst, total Prod.snd, callbackFourth)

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

/-- For standard normal Z, E[tanh(Z)²] ≤ 1 − E[exp(−Z²)].
The factor three comes from adding the Gaussian exponents. -/
def pauseSignSq : K :=
  sSub s1 (sDiv s1 (AlgScalar.sqrt (sQ 3 1)))

def reflectedModulation (a : K) : K :=
  sDiv (sAdd (sExp a) (sExp (sNeg a))) (sQ 2 1)

/-- If the mean of cosh(A) is bounded by m, reflection of the independent
Gaussian driver G bounds the mean of exp(A tanh G) by this amount.
Only the excess over one is multiplied by the second moment. -/
def stationaryGain (m : K) : K :=
  sAdd s1 (sMul (sSub m s1) pauseSignSq)

def tanhMeanGain (a : K) : K := stationaryGain (reflectedModulation a)

/-- Reflect the active regime amplitude around 1/2 and bound its
centered cosh moment by both its range and the sigmoid derivative.
Average the stationary driver before converting from peak load. -/
def queueModulationAt (width : K) : K :=
  let two := sQ 2 1
  let center := reflectedModulation (sQ 1 2)
  let slope := sDiv width (sQ 4 1)
  let moment := sMul center (sMin center (sExp (sDiv (squared slope) two)))
  sMul (sExp (sNeg s1)) (stationaryGain moment)

/-- The squared pause coefficient and the host queue share the OS score.
Combine their slopes before taking Gaussian moments. Duration adds a
third loading on the same score when bounding old work. The four terms
are the independent device factor, peak weighted load, mean weighted
load cap and weighted load times duration cap. -/
def pauseMoments : K × K × K × K :=
  let two := sQ 2 1
  let halfVar (v : K) := sDiv (squared v) two
  let pb := prior.pauseBias
  let l := prior.osLoad
  let d := prior.osPause
  let device := sMul (sMul pauseSignSq (squared pb.median)) (sExp (halfVar (sMul two pb.logSd)))
  let shift := sAdd (sMul two pb.slope) l.slope
  let base := sAdd l.intercept s1
  let tilt (a : K) := sAdd (sAdd base (halfVar a)) (halfVar l.sd)
  let peak := sMul prior.hostLoadCap (sExp (tilt shift))
  let weighted := sMul (sMul prior.hostLoadCap (sAdd d.first d.second))
    (sExp (sAdd (tilt (sAdd shift d.slope)) (halfVar d.logSd)))
  (device, peak, sMul (queueModulationAt prior.loadModulationWidth) peak, weighted)

/-- If x seconds were queued at the start and y arrived later, the
clipped backlog q obeys q² ≤ x q + B y. Here old bounds the second
moment of x clipped to B, and added bounds the mean of 2 B y. -/
def pauseWorkSq (old added : K) : K :=
  let root := AlgScalar.sqrt (sAdd old (sAdd added added))
  sDiv (squared (sAdd (AlgScalar.sqrt old) root)) (sQ 4 1)

/-- Squared envelope in seconds squared. The spans are respectively the
backlog cap B, time span of regime selection, and time span of added work. -/
def pauseWindow (spans : K × K × K) : K :=
  let (b, regimes, work) := spans
  let (device, _, avg, weighted) : K × K × K × K := pauseMoments
  let count := (regimeCountMoments prior.hostSwitchRate regimes).1
  let twice := sMul (sQ 2 1) b
  let tail := sMul twice (sMul (backlogFactor prior.hostLoadCap) weighted)
  let added := sMul (sMul twice work) avg
  sMul (sMul device count) (pauseWorkSq tail added)

/-- Worst modulation at a report. The modulation coefficient can have
either sign. The host and independent device scores have unit variance. -/
def outlierIntercept : K := sAdd prior.outlier.intercept (AlgScalar.abs prior.outlierMod)

def outlierVariance : K := sAdd (squared prior.outlier.slope) (squared prior.outlier.sd)

/-- For a positive factorial order m, minimize the Gaussian exponential
bound on sigmoid(x) ≤ exp(η x) over 0 ≤ η ≤ 1. -/
def outlierTilt (m : Nat) : K :=
  sMin s1 (sMax s0 (sDiv (sNeg outlierIntercept) (sMul (AlgScalar.ofNat m) outlierVariance)))

def outlierLogMoment (m : Nat) (η : K) : K :=
  let n := AlgScalar.ofNat m
  let t := sMul n η
  sAdd (sMul n (sLog prior.outlierCap))
    (sAdd (sMul outlierIntercept t) (sDiv (sMul outlierVariance (squared t)) (sQ 2 1)))

/-- Prefix minimum for a majority among 2h+1 reports. The first entry
tracks log(choose(2h+1,m) / choose(h+1,m)) using consecutive ratios.
Order zero contributes the probability cap one. Keep the earliest order
on ties. Call through `outlierMajority` so that m ≤ h+1. -/
def outlierScan (h : Nat) : Nat → K × K × Nat
  | 0 => (s0, s0, 0)
  | m + 1 =>
    let (r, best, order) : K × K × Nat := outlierScan h m
    let next := sAdd r (sLog (sDiv (AlgScalar.ofNat (2*h+1-m)) (AlgScalar.ofNat (h+1-m))))
    let score := sAdd next (outlierLogMoment (m+1) (outlierTilt (m+1)))
    (next, sMin best score, if AlgScalar.lt score best then m+1 else order)

/-- Probability cap for one median window. -/
def outlierMajority (h : Nat) : K := sExp (outlierScan h (h+1)).2.1

/-- Union over the candidate capture reference blocks within radius D. -/
def captureOutlierRisk (h D : Nat) : K :=
  sMin s1 (sMul (AlgScalar.ofNat (2*D+1)) (outlierMajority h))

/-- Tilt the normal density to integrate the retry power. With zero retries
or a very narrow distribution use the exponential moment alone. -/
def retryDensity (pi variance : K) (n : Nat) : K :=
  if n == 0 then s1
  else
    let norm := AlgScalar.sqrt (sMul (sMul (sQ 2 1) pi) variance)
    sMin s1 (sDiv s1 (sMul (AlgScalar.ofNat n) norm))

/-- Bound a monotone volatility response by its range and by the
Gaussian positive-part moment using the sigmoid derivative bound. -/
def volatilityUpper (response : K → K) (k : K) : K :=
  let two := sQ 2 1
  let a := sDiv (sMul k prior.volatilityWidth) (sQ 4 1)
  let center := response (sMul k (sigmoidK prior.volatilityCenter))
  let factor := sAdd (sExp (sDiv (squared a) two)) (sDiv a two)
  sMin (response k) (sMul center factor)

/-- Report noise uses reflection symmetry of the independent driver. -/
def reportVolatilitySixth : K := stationaryGain (volatilityUpper reflectedModulation (sQ 6 1))

/-- Jitter estimates use the largest possible modulation for a given regime. -/
def jitterVolatility (k : K) : K := volatilityUpper sExp k

/-- Moment of the multiplicative report scale relative to its median. -/
def reportScaleMoment (q : K) : K :=
  sExp (sDiv (squared (sMul q prior.report.logSd)) (sQ 2 1))

/-- Sixth moment of a single report with q powers of the scale draw.
The GP and its modulation still enter with all six powers. -/
def reportTiltedSixth (q : K) : K :=
  let g2 := squared prior.report.median
  sMul (sMul (sMul (sQ 15 1) (sMul g2 (squared g2))) (reportScaleMoment q))
    reportVolatilitySixth

/-- The report scale is redrawn only at host switches. In the bound on
the maximum, charge its second moment once per possible regime and
keep two scale powers with each report. Retain the marginal estimate
for long windows with many switches. -/
def reportWindowSixth (width : K) : K :=
  let regimes := (regimeCountMoments prior.hostSwitchRate width).1
  let two := sQ 2 1
  let scales := sMul regimes (reportScaleMoment two)
  sMin (reportTiltedSixth (sQ 6 1)) (sMul (squared scales) (reportTiltedSixth two))

/-- Squared half-step, second and sixth moment bounds for the Gaussian
report error, and the pause coefficient's squared envelope. The sixth
moment of a standard normal is 15. These terms omit outliers and bias episodes. -/
def reportMoments : K × K × K × K :=
  let two := sQ 2 1
  let q := prior.quantization
  let g := prior.report
  let b := prior.pauseBias
  let g2 := squared g.median
  let tilt (z : K) := sDiv (squared z) two
  (sMul (squared (sDiv q.median two)) (sExp (tilt (sMul two q.logSd))),
   sMul g2 (sExp (sAdd two (tilt (sMul two g.logSd)))),
   reportTiltedSixth (sQ 6 1),
   sMul (squared b.median) (sExp (sAdd (tilt (sMul two b.slope)) (tilt (sMul two b.logSd)))))

/-- Squared sum of RMS amplitudes for the persistent skew and the two
wander bands. Each lognormal scale uses its own second-moment tilt. -/
def oscillatorEnvelopeSq : K :=
  let skew := skewScaleK prior.skew.logSd
  let wander := wanderAmpK prior.wander.logSd
  squared (sAdd (sAdd skew wander) wander)

/-- RMS of the Lipschitz bound 2A/T on one bounded wander band. The
amplitude and time scale have independent normal marks. -/
def wanderBandRms (duration : Unisono.Spec.Scale K) : K :=
  let a := prior.wander
  let center := sSub (sLog a.median) (sLog duration.median)
  let variance := sAdd (squared a.logSd) (squared duration.logSd)
  sMul (sQ 2 1) (sExp (sAdd center variance))

/-- Each endpoint has host and device oscillators. The sum of their
four RMS envelopes allows for endpoints that share a clock. -/
def wanderPairSq : K :=
  let bands := sAdd (wanderBandRms prior.shortBand) (wanderBandRms prior.longBand)
  squared (sMul (sQ 4 1) bands)

/-- Host plus device drift over a nominal interval. A device can follow
its own oscillator or the host, so its squared envelope costs at most
the sum of the two second moments. -/
def timestampClockRms (blocks : Nat) (block : K) : K :=
  let elapsed := sMul (sMul (sExp (sMul (sQ 2 1) maxClockLogRateK)) (AlgScalar.ofNat blocks)) block
  sMul elapsed (sMul (sAdd s1 (AlgScalar.sqrt (sQ 2 1))) (AlgScalar.sqrt oscillatorEnvelopeSq))

/-- RMS contributions in seconds. A separate probability bound handles
windows where the outliers can control the median. -/
structure TimestampTerms (K : Type) where
  quantization : K
  noise : K
  pause : K
  bias : K
  clock : K

/-- Use a sixth moment for the maximum noise over a nonempty set of reports.
The bias and queue calculations can cover different time intervals. -/
def timestampTerms (reports driftBlocks : Nat) (block biasWidth : K)
    (pauseSpans : K × K × K) : TimestampTerms K :=
  let (step, _, _, _) : K × K × K × K := reportMoments
  let sixth := reportWindowSixth biasWidth
  let maxSq := sExp (sMul (sLog (sMul (AlgScalar.ofNat reports) sixth)) (sQ 1 3))
  ⟨AlgScalar.sqrt step, AlgScalar.sqrt maxSq, AlgScalar.sqrt (pauseWindow pauseSpans),
   AlgScalar.sqrt (biasWindow biasWidth).2, timestampClockRms driftBlocks block⟩

def TimestampTerms.rms (t : TimestampTerms K) : K :=
  sAdd (sAdd (sAdd (sAdd t.quantization t.noise) t.pause) t.bias) t.clock

/-- Second moment after filling the window. The deterministic clamp
bounds the error on a corrupted majority, even if all reports fail. -/
def TimestampTerms.fullWindowSq (t : TimestampTerms K) (clamp risk : K) : K :=
  sAdd (squared t.rms) (sMul (squared clamp) risk)

/-- One release has two possible endpoint scores. Integrate the link
and channel drivers at their respective random times. Drop and MAC
share a driver, so we add the charges without factoring their risks. -/
def densityLossCaps (pi : K) : K × K :=
  let two := sQ 2 1
  let vd := responseVariance prior.drop.slope networkVariance prior.drop.sd
  let vm := responseVariance prior.failure.slope networkVariance prior.failure.sd
  let d := sExp (sAdd (sAdd prior.drop.intercept s1) (sDiv vd two))
  let m := sExp (sAdd prior.failure.intercept (sDiv vm two))
  let drivers := sMul (tanhMeanGain prior.linkFailureMod)
    (tanhMeanGain prior.channelFailureMod)
  let tilt := sMul m (retryDensity pi vm prior.retryLimit)
  let cap := macExhaustionK prior.failureCap
  (sMin s1 (sMul two (sMul d (queueModulationAt prior.dropModWidth))),
   sMin cap (sMul two (sMul cap (sMul tilt drivers))))

def queueModulationRatio : K := queueModulationAt prior.loadModulationWidth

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
(1 - exp (-(spread * x / 2)^2)) / 4 of the squared logistic displacement. -/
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
of the two private innovations has variance two. -/
def rttOrderCap (pi : K) (pairs : Nat) : K :=
  let two := sQ 2 1
  centralCdfUpper pi (sDiv (sMul two rttPrivateLoad) (AlgScalar.sqrt two)) pairs

/-- A negative second-power tilt reverses the shift in the endpoint
comparison. Both hosts share the route and pair innovations. -/
def inverseRttSqUpper (pi : K) (pairs : Nat) : K :=
  let two := sQ 2 1
  let z := sDiv (sMul (sNeg two) rttPrivateLoad) (AlgScalar.sqrt two)
  let order := centralCdfUpper pi z pairs
  sMul (squared inverseRttMedian) (sMul (sMul two (sExp (sMul two rttLogVariance))) order)

/-- Bound on the chance that the clock-rate envelope can exhaust a
round trip over an interval of the given physical duration. -/
def driftRttRisk (pi rateRms elapsed : K) (pairs : Nat) : K :=
  let factor := sExp (sMul (sQ 2 1) maxClockLogRateK)
  sMin s1 (sMul (squared (sMul (sMul rateRms factor) elapsed)) (inverseRttSqUpper pi pairs))

/-- Each host contributes a signed persistent skew and a nonnegative
bound on its two wander bands. A common skew cancels before clamping. -/
def pairRateEnvelope (src dst : K × K) : K :=
  let factor := sExp (sMul (sQ 2 1) maxClockLogRateK)
  let relative := sAdd (AlgScalar.abs (sSub dst.1 src.1)) (sAdd dst.2 src.2)
  sMin (sSub factor s1) (sMul factor relative)

/-- With a nonnegative loading the cutoff and winning the comparison
are oppositely ordered. With a negative loading bound the cutoff alone. -/
def productRttSqUpper (pi b : K) (pairs : Nat) : K :=
  if AlgScalar.le b s0 then s0
  else
    let tilt := sMul (sQ 2 1) (AlgScalar.sqrt rttLogVariance)
    let order := if AlgScalar.le s0 (rttPrivateLoad : K) then rttOrderCap pi pairs else s1
    let moment := sMul (sMul endpointRttSqScale order)
      (sExp (sMul (sQ 2 1) rttLogVariance))
    sMin (sMul b b) (sMul moment (centralCdfUpper pi (sSub (rttZ b) tilt) pairs))

/-- Variance of the average of the two endpoint log scores. The shared
terms survive averaging. The private variance is halved. -/
def midpointRttLogVariance : K :=
  sSub rttLogVariance (sDiv (squared rttPrivateLoad) (sQ 2 1))

/-- Admitted mass of the midpoint under its squared exponential tilt.
This lower bound is used only for the endpoint that loses the comparison. -/
def midpointMassLower (pi b : K) (pairs : Nat) : K :=
  if AlgScalar.le b s0 then s0
  else
    let sd := AlgScalar.sqrt midpointRttLogVariance
    let z := sSub (sDiv (sLog (sMul inverseRttMedian b)) sd) (sMul (sQ 2 1) sd)
    sMax s0 (sSub s1 (centralCdfUpper pi (sNeg z) pairs))

/-- For increasing RTT subtract the smaller delay whenever the geometric
mean clears the cutoff. For decreasing RTT the selected delay is already
the smaller one. Use its full second moment under the selection law. -/
def midpointRttSqUpper (pi b : K) (pairs : Nat) : K :=
  if AlgScalar.le b s0 then s0
  else
    let two := sQ 2 1
    let moment := sMul endpointRttSqScale (sExp (sMul two rttLogVariance))
    let order := rttOrderCap pi pairs
    if AlgScalar.le s0 (rttPrivateLoad : K) then
      let marginal := centralCdfUpper pi (sSub (rttZ b)
        (sMul two (AlgScalar.sqrt rttLogVariance))) pairs
      let credit := sMul (sMax s0 (sSub s1 order)) (midpointMassLower pi b pairs)
      sMul moment (sMax s0 (sSub marginal credit))
    else sMul moment order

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

/-- Private loading for the first RTT moment tilt. -/
def firstOrderZ : K :=
  sDiv rttPrivateLoad (AlgScalar.sqrt (sQ 2 1))

/-- Lower bound on E[RTT 1{RTT ≤ b}], in seconds. Subtract the entire
upper tail of each endpoint from the mean of the maximum. -/
def admittedRttMeanLower (pi b : K) (pairs : Nat) : K :=
  if AlgScalar.le b s0 then s0
  else
    let order := sSub s1 (centralCdfUpper pi (sNeg firstOrderZ) pairs)
    let tail := centralCdfUpper pi (sSub (AlgScalar.sqrt rttLogVariance) (rttZ b)) pairs
    let mean := sMul endpointRttMeanScale (sExp (sDiv rttLogVariance (sQ 2 1)))
    sMul mean (sMax s0 (sSub order tail))

/-- The split response and the RTT may have different slope, route
and residual parameters. Tilt the split odds by their own variance. -/
def splitOddsExponent : K :=
  let v := pairVariance prior.split.slope prior.routeSplit prior.split.sd
  sAdd prior.split.intercept (sDiv v (sQ 2 1))

def splitOrderZ : K :=
  sDiv (sMul prior.split.slope prior.privateNetwork) (AlgScalar.sqrt (sQ 2 1))

def splitOddsBudget (pi : K) (pairs : Nat) : K :=
  sAdd s1 (sMul (sExp splitOddsExponent) (centralCdfUpper pi splitOrderZ pairs))

/-- Lower bound on both endpoint log delays passing the cutoff.
The conditional squared deviation supplements the marginal square. -/
def bothRttLower (pi b : K) (pairs : Nat) : K :=
  if AlgScalar.le b s0 then s0 else
    let a := sSub s1 (endpointRttTail pi b pairs)
    sMin s1 (sAdd (squared a) (rttDeviation pi b a pairs))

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
  sMul (splitCreditSlope prior.splitCap) (sDiv (sMul m m) (splitOddsBudget pi pairs))

/-- A joint lower bound on the discounted RTT second moment.
The two factors can depend on the same host and route innovations. -/
def splitCredit (pi b : K) (pairs : Nat) : K :=
  let m := admittedRttMeanLower pi b pairs
  sMul (splitCreditSlope prior.splitCap) (sDiv (sMul m m) (adjustedSplitBudget pi b pairs))

/-- Per-remote propagation error in seconds squared. -/
def staticOffsetSqUpper (pi b : K) (pairs : Nat) : K :=
  let cap := sMul (splitMomentCap prior.splitCap) (truncatedRttSqUpper pi b pairs)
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
  sMul (truncatedRttSqUpper pi b pairs) (splitChargeError prior.splitCap)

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

/-- Link and device statistics used by the sender's deadline forecast. -/
structure LinkForecast (K : Type) where
  baseRtt : K
  splitSpread : K
  baseSplit : K
  nicScaleS : K
  nicScaleR : K
  txNicS : K
  rxNicR : K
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
  txJitScaleS : K
  rxJitScaleR : K
  ownJitScale : K
  pktJitScale : K
  txJitRateS : K
  ownJitRate : K
  macFailQuiet : K
  macRetrySlot : K
  dropProb : K
  devRepStd : K
  devQuantStep : K

/-- Log of the mean unnormalized OS pause odds before the GP modulation.
The host score and the regime's load innovation are independent. -/
def pauseLogOdds : K :=
  let a := prior.osLoad
  sAdd a.intercept (sDiv (sAdd (squared a.slope) (squared a.sd)) (sQ 2 1))

/-- Weight the durations by the same odds. The host score drives both
load and duration, hence the covariance term in the exponent. -/
def pausePhaseMean (median : K) : K :=
  let d := prior.osPause
  let shift := sMul prior.osLoad.slope d.slope
  let variance := sAdd (squared d.slope) (squared d.logSd)
  logNormK (sAdd (sLog median) shift) variance (sQ 1 2)

/-- Normalize the mean OS odds together with the medium forecast.
This approximates the normalized load, whose denominator is random. -/
def forecastHostLoad (network : K) (storm : Bool) : K :=
  let medium := prior.mediumLoad
  let other := sAdd medium.intercept (sMul medium.slope network)
  sMul prior.hostLoadCap (softmaxLoad2K pauseLogOdds other storm)

/-- Without any medium activity the predicted host load is largest.
Two such hosts bound the contribution to any remote deadline. -/
def pauseRiskLimit : K :=
  let host := sMul prior.hostLoadCap (sigmoidK pauseLogOdds)
  sMin s1 (sAdd host host)

/-- Use observed network evidence for both endpoints and the shared
channel. The hidden OS scores are independent of this network prior. -/
def linkForecast (network : K) : LinkForecast K :=
  let bRtt := baseRttK network s0 s0
  let sp := splitSpreadK network s0 s0
  let nicS := hostNicScaleK network s0
  let nicR := hostNicScaleK network s0
  { baseRtt := bRtt, splitSpread := sp, baseSplit := sigmoidK s0, nicScaleS := nicS
    nicScaleR := nicR, txNicS := txNicBaseK nicS s0, rxNicR := rxNicBaseK nicR s0
    hostWanderAmp := wanderAmpK s0
    hostPauseRhoS := forecastHostLoad network false
    hostPauseM1S := pausePhaseMean prior.osPause.first, hostPauseM2S := pausePhaseMean prior.osPause.second
    hostPauseWS := hostPauseWeightK s0
    hostPauseRhoR := forecastHostLoad network false
    hostPauseM1R := pausePhaseMean prior.osPause.first, hostPauseM2R := pausePhaseMean prior.osPause.second
    hostPauseWR := hostPauseWeightK s0
    medStormRhoS := forecastHostLoad network true
    medStormM1S := hostStormMean1K network s0, medStormM2S := hostStormMean2K network s0
    medStormWS := hostStormWeightK network s0, stormCoupS := stormCouplingK network s0 s0
    linkPauseRho := linkBlockLoadK network s0 s0 s0 s0 s0 s0 false
    linkPauseM1 := linkPauseMean1K network s0, linkPauseM2 := linkPauseMean2K network s0
    linkPauseW := linkPauseWeightK s0
    outageRho := linkBlockLoadK network s0 s0 s0 s0 s0 s0 true, outageM1 := outageMean1K network s0
    outageM2 := outageMean2K network s0, outageW := outageWeightK network s0
    stormLossRho := stormLossLoadK network s0 s0 s0, stormLossM1 := stormLossMean1K s0
    stormLossM2 := stormLossMean2K s0, stormLossW := stormLossWeightK s0
    chStormRho := channelStormLoadK network s0 s0 s0, chStormM1 := channelStormMean1K network s0
    chStormM2 := channelStormMean2K network s0, chStormW := channelStormWeightK network s0
    chCoup := channelCouplingK network s0 s0, macHolRho := macHolLoadK network s0
    macHolM := macHolMeanK s0, beaconPer := beaconPeriodK s0, beaconAmp := beaconAmpK network s0
    dynPairAmp := dynBasePairAmpK network s0, dynDirAmp := dynBaseDirAmpK network s0 s0
    dynJmpScale := dynBaseJmpScaleK network s0, txJitScaleS := txJitScaleK network s0
    rxJitScaleR := txJitScaleK network s0, ownJitScale := ownJitScaleK network s0
    pktJitScale := pktJitScaleK network s0, txJitRateS := txJitRateK network s0
    ownJitRate := ownJitRateK network s0, macFailQuiet := macFailProbK network s0 s0 s0 s0
    macRetrySlot := macRetrySlotK network s0, dropProb := dropProbK network s0 s0 s0
    devRepStd := devRepStdK s0, devQuantStep := devQuantStepK s0 }

/-- Irreducible gauge asymmetry RMS on link `(s, h)`:
`std((baseSplit - 1/2) * baseRtt) + std((txNic - rxNic)/2)`.
For `η = ν G`, `G ~ N(0,1)`, `sigmoid(η) - 1/2` has exact variance `≤ (ν/4)²` and lower bound
`≥ (ν / (4 * (1 + ν²)))²` (matching `UnifiedWorldGauge`). -/
def gaugeAsymRms (rc : LinkForecast K) : K :=
  let propAsym := sMul (sDiv rc.splitSpread (sQ 4 1)) rc.baseRtt
  -- Each NIC's centered split varies by at most half its shared
  -- scale. The one-way estimate takes half the difference.
  let nicAsym := sMul (sDiv prior.nicShare (sQ 4 1)) (sAdd rc.nicScaleS rc.nicScaleR)
  sAdd propAsym nicAsym

/-- Sum the two moving-average bands' rate variations at the population
medians. Each contributes at most 2 × amplitude × window / timescale
at those parameters, by the moving integral's endpoint difference. -/
def forecastWander (amp window : K) : K :=
  let movement := sMul (sMul (sQ 2 1) amp) window
  sAdd (sDiv movement prior.shortBand.median) (sDiv movement prior.longBand.median)

/-- Offset, slope extrapolation, timestamp noise and asymmetry used by
the sender. This is a forecast, not a guarantee over random oscillator
amplitudes and timescales. Count at least the probe used for a minimum. -/
def syncRmsUpper (kn : EvalKnobs K) (rc : LinkForecast K) : K :=
  let nProbes := sMax s1 (sDiv kn.syncWin kn.syncTick)
  let busyFrac := sAdd (sAdd (sAdd (sAdd rc.hostPauseRhoS rc.hostPauseRhoR) rc.linkPauseRho)
    rc.outageRho) (sAdd rc.medStormRhoS rc.chStormRho)
  let quietFrac := sMax s0 (sSub s1 busyFrac)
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
    (forecastWander rc.hostWanderAmp kn.syncWin)
  let eExtrap := sMul slopeErr kn.syncUpdatePeriod
  let eDev := sAdd (sDiv rc.devQuantStep (AlgScalar.sqrt (AlgScalar.ofNat (max 1 kn.devWin))))
    rc.devRepStd
  sAdd (sAdd (gaugeAsymRms rc) (sAdd eMin eDyn)) (sAdd eExtrap eDev)

/-- Baseline non-queue delivery delay `D_base`. -/
def deliveryBaseDelay (dep : EvalDep K) (rc : LinkForecast K) : K :=
  let capD := sDiv (AlgScalar.ofNat dep.capBlock) dep.rate
  let outD := sDiv (AlgScalar.ofNat dep.outBlock) dep.rate
  let laD := sDiv (AlgScalar.ofNat dep.lookahead) dep.rate
  let prop := sAdd (sMul rc.baseSplit rc.baseRtt) (sAdd rc.txNicS rc.rxNicR)
  let dyn := sAdd (sAdd rc.dynPairAmp rc.dynDirAmp) rc.dynJmpScale
  let bcn := sMul rc.beaconAmp rc.beaconPer
  sAdd (sAdd (sAdd (sAdd capD outD) (sAdd dep.speakerLead laD)) prop) (sAdd dyn bcn)

/-- Build the binary exponential delay tail from the largest retry slot
back to the first. Halving the slot squares its survival probability. -/
def retrySeries (p x : K) : Nat → K × K
  | 0 => (x, x)
  | n + 1 =>
    let prev := retrySeries p x n
    let shorter := sMul prev.1 prev.1
    (shorter, sAdd shorter (sMul p prev.2))

/-- Probability of a delayed success after one or more retries.
Exhaustion is separate. -/
def retryDelayMass (p slot slack : K) : K :=
  match prior.retryLimit with
  | 0 => s0
  | n + 1 =>
    let x := sExp (sNeg (sDiv slack (sMul (sQ (2 ^ n) 1) slot)))
    sMul (sMul p (sSub s1 p)) (retrySeries p x n).2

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
def packetMissForecast (dep : EvalDep K) (kn : EvalKnobs K) (rc : LinkForecast K) (hJ : K) : K :=
  let jScale := sAdd (sAdd rc.txJitScaleS rc.rxJitScaleR) (sAdd rc.ownJitScale rc.pktJitScale)
  let exhaustion := macExhaustionK rc.macFailQuiet
  let capD := sDiv (AlgScalar.ofNat dep.capBlock) dep.rate
  let retxMinH := sAdd (sMul kn.retxRttMult rc.baseRtt) capD
  repairRisk kn.immediateCopy (sAdd rc.dropProb exhaustion) rc.macFailQuiet rc.macRetrySlot
    jScale retxMinH hJ

/-- Fraction of slack left for packet jitter and feedback after queues.
Keep the allocation meaningful for every choice of the input. -/
def forecastJitterShare (kn : EvalKnobs K) : K :=
  sMax s0 (sMin s1 kn.jitterShare)

/-- Over one source block a workload can release at most one block
of work. With the threshold held fixed, an exceedance can end only
in this window of residual work. The exponential tail is a forecast. -/
def queueWindow (span : Option K) (rho w m1 m2 h : K) : K :=
  match span with
  | none => queueForecast rho w m1 m2 h
  | some dt =>
    let a := shortWorkShare rho w m1 m2
    let phase := fun m =>
      let endProb := sMax s0 (sSub s1 (sExp (sNeg (sDiv (sMul (sSub s1 rho) dt) m))))
      sMul (mh2Tail rho m m h) endProb
    sAdd (sMul a (phase (sMin m1 m2))) (sMul (sSub s1 a) (phase (sMax m1 m2)))

/-- Blind delivery forecast for a fixed allocation of the slack between
shared queues and jitter including the price of delayed MAC successes. -/
def deliveryAt (span : Option K) (dep : EvalDep K) (kn : EvalKnobs K) (rc : LinkForecast K)
    (L eSync queue jitter : K) : K :=
  let dBase := deliveryBaseDelay dep rc
  let h := sSub (sSub L dBase) eSync
  if AlgScalar.le h s0 then s1
  else
    let hQ := sMul queue h
    let hJ := sMul jitter h
    let pHostS := queueWindow span rc.hostPauseRhoS rc.hostPauseWS rc.hostPauseM1S rc.hostPauseM2S hQ
    let pHostR := queueWindow span rc.hostPauseRhoR rc.hostPauseWR rc.hostPauseM1R rc.hostPauseM2R hQ
    let pLinkP := queueWindow span rc.linkPauseRho rc.linkPauseW rc.linkPauseM1 rc.linkPauseM2 hQ
    let pOut := queueWindow span rc.outageRho rc.outageW rc.outageM1 rc.outageM2 hQ
    let pMed := queueWindow span rc.medStormRhoS rc.medStormWS rc.medStormM1S rc.medStormM2S
      (sDiv hQ rc.stormCoupS)
    let pCh := queueWindow span rc.chStormRho rc.chStormW rc.chStormM1 rc.chStormM2
      (sDiv hQ rc.chCoup)
    let pHol := mh2Tail rc.macHolRho rc.macHolM rc.macHolM hQ
    let pLoss := packetMissForecast dep kn rc hJ
    let pStormGate := sMul (sMin s1 (sAdd rc.medStormRhoS rc.chStormRho))
      (queueForecast rc.stormLossRho rc.stormLossW rc.stormLossM1 rc.stormLossM2 hQ)
    sMin s1 (sAdd (sAdd (sAdd pHostS pHostR) (sAdd pLinkP pOut))
      (sAdd (sAdd pMed pCh) (sAdd (sAdd pHol pStormGate) pLoss)))

def lateDeliveryAt (dep : EvalDep K) (kn : EvalKnobs K) (rc : LinkForecast K)
    (L eSync queue jitter : K) : K :=
  deliveryAt none dep kn rc L eSync queue jitter

/-- Both attempts reserve the same amount of time for shared queues.
Only the remaining jitter allowance can cover feedback and a retry. -/
def lateDeliveryProb (dep : EvalDep K) (kn : EvalKnobs K) (rc : LinkForecast K)
    (L eSync : K) : K :=
  let j := forecastJitterShare kn
  lateDeliveryAt dep kn rc L eSync (sSub s1 j) j

end Calculations

end Unisono.Solutions.Adaptive.UnifiedBoundKernel
