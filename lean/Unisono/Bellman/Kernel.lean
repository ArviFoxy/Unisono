-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Spec.TraceObjectives
public import Unisono.Solutions.Adaptive.UnifiedTightWindowKernel

/-! Prices for removing clipping from the finite Bellman comparison.
The scale z is in seconds squared and only enters the analysis. -/
@[expose] public section

namespace Unisono.Solutions.Tight.Bellman
open Unisono.Spec.UnifiedWorldKernel Unisono.Spec.TraceObjectives
open Unisono.Solutions.Adaptive.UnifiedBoundKernel

variable {K : Type} [WorldScalar K] [prior : Unisono.Spec.WorldPrior K]

/-- One backward step of the play/mute relaxation. The first component
is the increment to the value starting muted. The second is the extra
continuation cost starting in play. A compulsory mute terminates a run.
The optional terminal break outside the window is accounted separately. -/
def gapStep (miss stop : K) (closed : Bool) (next : K) : K × K :=
  if closed then (miss, stop) else (sMin miss next, sMax s0 (sSub next miss))

/-- A stop costs h full misses and a remainder r. A zero miss price
makes every service credit zero, even at the terminal boundary. -/
def serviceSpan (m d : K) : Nat × K :=
  if AlgScalar.lt s0 m then
    let h := AlgScalar.floorNat (sDiv d m)
    (h, sMin m (sMax s0 (sSub d (sMul (AlgScalar.ofNat h) m))))
  else (0, s0)

/-- The distance to the next closure includes the current slot when it
is open. No closure before the scoring boundary leaves all tests clear. -/
def clearThrough (h : Nat) (distance : Option Nat) : Bool :=
  distance.all fun n => decide (h < n)

/-- Credit relative to silence. With h whole misses in a break price,
test h+1 and h+2 slots, including the slot under consideration. -/
def cleanCredit (m : K) (span : Nat × K) (distance : Option Nat) : K :=
  let a := if clearThrough span.1 distance then sSub m span.2 else s0
  let b := if clearThrough (span.1+1) distance then span.2 else s0
  sAdd a b

/-- Pick the closer of the two full-price tests. Keep the shorter test
on a tie. No rounding of the objective or of the decision is required. -/
def singleSpan (m : K) (span : Nat × K) : Nat :=
  if AlgScalar.lt (sSub m span.2) span.2 then span.1 + 1 else span.1

/-- A discrepancy needs a unique closing slot after h+1 open slots.
Successive occurrences are separated by at least h+2 slots. -/
def windowError (m : K) (span : Nat × K) : K :=
  sDiv (sMin span.2 (sSub m span.2)) (AlgScalar.ofNat (span.1+2))

/-- Reverse sweep over a finite receipt sequence. Saturate the distance
once both tests are clear. The two returned amounts are service bills. -/
def windowBills (m d : K) (closed : Nat → Bool) (n : Nat) : K × K :=
  let span := serviceSpan m d
  let h := singleSpan m span
  let step := fun (k : Nat) (s : Option Nat × K × K) =>
    let dist := if closed k then some 0 else s.1.bind fun j =>
      if j ≤ span.1 then some (j+1) else none
    let x := sSub m (cleanCredit m span dist)
    let y := if clearThrough h dist then s0 else m
    (dist, sAdd x s.2.1, sAdd y s.2.2)
  ((List.range n).foldr step (none,s0,s0)).2

/-- Unpaid break price after n guaranteed plays, including the first. -/
def runShortfall (m d : K) (n : Nat) : K :=
  sMax s0 (sSub d (sMul (AlgScalar.ofNat n) m))

/-- Residual break price after observing n further slots. One
additional open slot reduces the largest possible premium by one
miss price. The timing envelope converts this to cost per second. -/
def positionTailRate (rate m d : K) (n : Nat) : K :=
  sMul (sMul (runShortfall m d n) rate) (sExp maxClockLogRateK)

/-- Value an ordered availability history in one pass. The outstanding
credit is the smaller of the price of ending playback and the value of
the open run so far. Only a forced mute settles this credit. Return
the incremental cost and the credit to carry across the next boundary. -/
def gapAdvance (miss stop : K) (closed : Bool) (credit : K) : K × K :=
  if closed then (sAdd miss credit, s0) else (s0, sMin stop (sAdd credit miss))

/-! ## A deadline evaluated on successive receipts

Keep the forecast's timing, synchronization and transition prices.
Replace its service charge at the two tested bins by the optimal
play/mute charge on the same ordered receipts. The final open run
retains its credit, so an unknown terminal break is never assumed.
-/
section ReceiptWindow
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedTightWindowKernel

variable {H : Type} {R : Nat}

/-- First component is the settled bill. The second is the largest
additional bill if the next block is unavailable. -/
def receiptScan (m d : K) (closed : Nat → Bool) (n : Nat) : K × K :=
  (List.range n).foldl (fun a i =>
    let step := gapAdvance m d (closed i) a.2
    (sAdd a.1 step.1, step.2)) (s0, s0)

/-- Prices have units of cost per second of source blocks. On a miss
retain exactly the timing credit of the sender's price table. -/
def receiptPrices (cfg : AlgConfig H R K) (p : DerivedParams K) (target : K)
    (j : Nat) : K × K :=
  let level := gridPoint (max 1 p.knobs.latGrid) p.knobs.maxLat j
  (sMul (forecastMissPrice cfg p) (missPriceShare cfg p target level),
   sMul p.weights.discontinuities (sDiv cfg.rate (AlgScalar.ofNat cfg.capBlock)))

/-- The bin's observed service bill less its entire predicted charge,
including both the model and the history of reported deliveries. -/
def receiptAdjustment (cfg : AlgConfig H R K) (p : DerivedParams K) (target : K)
    (j : Nat) (factor : K) (closed : Nat → Bool) (n : Nat) : K :=
  let prices := receiptPrices cfg p target j
  let bill := (receiptScan prices.1 prices.2 closed n).1
  sSub (sDiv bill (AlgScalar.ofNat (max 1 n))) (sMul (forecastMissPrice cfg p) factor)

/-- Positive favors the alternative. Both commands use the actual
limiter. Equal deadline tests on a speaker cancel before reading any
future block. The mask is for evaluation only. -/
def receiptGain [DecidableEq H] [BEq K] (cfg : AlgConfig H R K) (p : DerivedParams K)
    (old st : AlgState H R K) (closed : Fin R → Nat → Nat → Bool) (n : Nat) : K :=
  let alt := timerProposal cfg p old st
  let g := reservedGain (timerGain cfg p old st alt) (bridgePair cfg p old.levels st.levels alt)
  let add := (List.finRange R).foldl (fun acc r =>
    let i := timerBin p r st.levels
    let j := timerBin p r alt
    if i == j then acc else
      let row := speakerMissFactor cfg p st.edges st.lastTarget r (decisionStats p old st r)
      let change := fun k =>
        receiptAdjustment cfg p st.lastTarget k (row.getD k s1) (closed r k) n
      sAdd acc (sSub (change i) (change j))) s0
  sAdd g (sDiv add (AlgScalar.ofNat (max 1 R)))

/-- Retain both signs before conditioning. Excess beyond this cap
remains in the comparison with the actual continuation. -/
def receiptSignal (limit gain : K) : K :=
  sMax (sNeg limit) (sMin limit gain)

/-- Number of closed deadlines and number of transitions from open
to closed. A closed first block has no preceding play in this window. -/
def runCounts (closed : Nat → Bool) (n : Nat) : Nat × Nat :=
  (List.range n).foldl (fun x k =>
    if closed k then (x.1 + 1, if k == 0 || closed (k-1) then x.2 else x.2 + 1)
    else x) (0,0)

/-- Apply the sender's actual entry tariff to exact marginal and
adjacent counts. Return its cost per block and the largest possible
overcharge from discarding the lengths of the individual runs. -/
def pairBill (m d : K) (closed : Nat → Bool) (n : Nat) : K × K :=
  let counts := runCounts closed n
  let denom := AlgScalar.ofNat (max 1 n)
  let q := sDiv (AlgScalar.ofNat counts.1) denom
  let h := sDiv (AlgScalar.ofNat counts.2) denom
  (entryFactor m d q (sSub q h), sMul h (sMax s0 (sSub d m)))

end ReceiptWindow

/-- Marginal cost of forcing a previously open slot to be silent.
Use the credit from the already restricted past and the continuation
premium of the original future. A nearby stop can absorb the charge. -/
def closurePrice (miss credit premium : K) : K :=
  sMax s0 (sSub (sAdd miss credit) premium)

/-- The causal version takes a *forecast* of the extra continuation
cost. An already playing device never benefits from a voluntary break
in this relaxation. Ties favor playback. -/
def gapAction (miss : K) (closed playing : Bool) (forecast : K) : Bool :=
  !closed && (playing || AlgScalar.le forecast miss)

/-- A missing frame inside the minimum forward sweep makes unbroken
playback impossible in this callback. A frame exactly at the far
lookahead boundary is still outside the open resampler window. -/
def crossesAbsent (u x : K) (la n frame : Nat) : Bool :=
  let start := sAdd x (AlgScalar.ofNat la)
  let finish := sAdd start (sMul (AlgScalar.ofNat n) (sSub s1 u))
  AlgScalar.le start (AlgScalar.ofNat frame) && AlgScalar.lt (AlgScalar.ofNat frame) finish

/-- Only probe the leading frame of each source block. A positive
witness is sufficient even without assuming atomic delivery. -/
def bufferBarrier (u x : K) (la n block : Nat) (held : Nat → Bool) : Bool :=
  let start := sAdd x (AlgScalar.ofNat la)
  let finish := sAdd start (sMul (AlgScalar.ofNat n) (sSub s1 u))
  let lo := AlgScalar.floorNat start / block
  let hi := AlgScalar.floorNat finish / block
  (List.range' lo (hi + 1 - lo)).any fun b =>
    crossesAbsent u x la n (b * block) && !held (b * block)

/-- A late output always costs a miss. Each witnessed *timely*
callback costs a break and a separate miss. -/
def bufferBill (miss stop : K) (late barriers : Nat) : K :=
  sAdd (sMul miss (AlgScalar.ofNat late)) (sMul (sAdd miss stop) (AlgScalar.ofNat barriers))

/-- A receiver can observe the sequence of positions it issues, even
when a late callback prevents the device from playing them. Keep two
probabilities of issuing silence, indexed by the preceding command. -/
structure CommandRisk (K : Type) where
  afterPlay : K
  afterMute : K
  deriving Inhabited

/-- Initially predict persistence. A window starts with no preceding play. -/
def CommandRisk.init : CommandRisk K := ⟨s0, s1⟩

def CommandRisk.read (q : CommandRisk K) (playing : Bool) : K :=
  if playing then q.afterPlay else q.afterMute

/-- Discounted Bernoulli counts with fixed total prior mass in slots.
Only a visit to the corresponding state ages its history. No output
time, delivery oracle or future proposal is required. -/
def CommandRisk.observe (q : CommandRisk K) (mass : Nat) (playing mute : Bool) : CommandRisk K :=
  let p := q.read playing
  let y := if mute then s1 else s0
  let next := sAdd p (sDiv (sSub y p) (AlgScalar.ofNat (mass+1)))
  if playing then ⟨next, q.afterMute⟩ else ⟨q.afterPlay, next⟩

/-- The next mute incurs an interruption only after a play. -/
def CommandRisk.price (q : CommandRisk K) (m d : K) (playing : Bool) : K :=
  sMul (if playing then sAdd m d else m) (q.read playing)

/-- A cut at the first output needs a final command on the preceding
block and no timely first command. Only the accounting sees timeliness. -/
def boundaryCut (prev first timely : Bool) : Bool :=
  prev && !(first && timely)

/-- Predict the missing-command part before seeing the current block.
Keep the after-play coordinate of the command filter, in callback units. -/
def boundaryRead (q : K) (prev : Bool) : K := if prev then q else s0

/-- Update only the coordinate used in the boundary charge. -/
def boundaryUpdate (mass : Nat) (q : K) (prev first : Bool) : K :=
  (CommandRisk.observe ⟨q,s1⟩ mass prev (!first)).afterPlay

/-- Maximum undercharge on a whole prefix, independent of the
number of runs. The error disappears in the long-run rate. -/
def commandReserve (m d : K) (mass : Nat) : K :=
  sMul (AlgScalar.ofNat (mass+1)) (sAdd m d)

/-- Duplicate charges when a device erases commands. A requested mute
at a late slot is already paid by the callback. A requested stop after
an erased play cannot interrupt audio. An entry into lateness costs an
additional stop only if the commands on both sides are plays.
Used only in the proof and replay, never by the receiver. -/
def callbackRefund (m d : K) (prev play wasTimely timely : Bool) : K :=
  let mute := !play && !timely
  let hidden := prev && !play && !wasTimely
  let duplicate := wasTimely && !timely && !(prev && play)
  sAdd (if mute then m else s0) (if hidden || duplicate then d else s0)

/-- Price a group of missing slots together. In the upper estimate
a run can create a break at entry. In the lower estimate it can absorb
a break at exit. Both counts exclude the outer window boundary. -/
def deliveryPrice (m d slots entries exits : K) : K :=
  sAdd (sMul m slots) (sMul d (sSub entries exits))

/-- Entries that can be supported by a whole capture block on each
side. Use a fractional count so adjacent windows can share a boundary. -/
def pairedBlocks (block slots missing : K) : K :=
  sDiv (sMin missing (sSub slots missing)) block

/-- The posted interruption budget survives only to the extent that the
observed output has both played and muted blocks. It cannot spend more
than the value of the slots saved relative to silence. A short run that
actually costs more gets charged separately. -/
def backedBreaks (m d block slots missing posted : K) : K :=
  let played := sSub slots missing
  let pairs := sMul (sDiv d block) (sMin missing played)
  sMin posted (sMin pairs (sMul m played))

/-- Worst possible unused charge per output, maximizing over coverage.
The two bounds cross when a break costs one block of missed output. -/
def transferCap (m d block : K) : K :=
  let u := sDiv d block
  let half := sDiv u (sAdd s1 s1)
  if AlgScalar.lt s0 (sAdd m u) then sMin half (sMul m (sDiv u (sAdd m u))) else s0

/-- Restore the signed coverage error once. Refund unbacked charges and
pay only the shortfall for breaks that actually occurred. The latter
and the coverage error are realized quantities, not forecasts. -/
def deliveryAllowance (m d block slots missing entries predicted posted : K) : K :=
  let price := sAdd (sMul m predicted) posted
  let correction := sMul m (sSub missing predicted)
  let kept := backedBreaks m d block slots missing posted
  let refund := sSub posted kept
  let shortfall := sMax s0 (sSub (sMul d entries) kept)
  sAdd (sSub (sAdd price correction) refund) shortfall

/-- Maximum mean of the two loops and the play/mute cycle. -/
def slotPrice (mute stop step : K) : K :=
  sMax (sMax mute step) (sDiv (sAdd mute stop) (sAdd s1 s1))

/-- Potential at a playing sample, relative to a muted sample. -/
def playBias (mute stop step : K) : K :=
  sMax s0 (sSub stop (slotPrice mute stop step))

def stepPrice (rate u : K) (c : EvalWeights K) : K :=
  sMul c.roughness (sMul (sMul (speedChangeSq u) rate) (sExp maxClockLogRateK))

def outputPrice (rate u : K) (c : EvalWeights K) : K :=
  slotPrice c.missed c.discontinuities (stepPrice rate u c)

/-- Price the cycles mute, play/mute and play/play/mute. A speed change
across a mute spans at least three sample periods. Changes on three
consecutive plays are accounted for separately. -/
def runPrice (mute stop step : K) : K :=
  let three := sAdd (sAdd s1 s1) s1
  let pair := sAdd mute stop
  sMax (sMax mute (sDiv pair (sAdd s1 s1))) (sDiv (sAdd pair (sDiv step three)) three)

/-- Spare price per covered source frame. A pair of adjacent plays can
cross two integers. For the run comparison, both a continuous loop and
the play/play/mute cycle must be able to pay for the pair. -/
def crossingCredit (byRuns : Bool) (mute stop step : K) : K :=
  let two := sAdd s1 s1
  let room := if byRuns then
    let three := sAdd two s1
    let a := runPrice mute stop step
    sMin a (sSub (sMul three a) (sAdd (sAdd mute stop) (sDiv step three)))
  else sSub (slotPrice mute stop step) step
  sDiv (sMax s0 room) two

/-- Convert a credit at the slowest capture rate to the fastest
possible output clock, leaving the two rates distinct. -/
def slotDiscount (credit : K) : K :=
  let stretch := sExp maxClockLogRateK
  sDiv (sDiv credit stretch) stretch

/-- Three ways of charging the same output trace. The last two account
for roughness on uninterrupted triples separately. -/
inductive OutputCharge where
  | uniform
  | restart
  | advance

def OutputCharge.separatesSmooth : OutputCharge → Bool
  | .uniform => false
  | .restart | .advance => true

/-- A run with n continuous steps crosses at most (1+u)n+1 integers.
Charge the extra frame once, on the last step of the run. The four
cycle means are mute, play/mute, play/play/mute and continuous play. -/
def runAdvancePrice (mute stop step u credit : K) : K :=
  let two := sAdd s1 s1
  let three := sAdd two s1
  let pair := sAdd mute stop
  let restart := sAdd pair (sDiv step three)
  let interrupted := sDiv (sAdd restart (sMul (sAdd two u) credit)) three
  sMax (sMax mute (sDiv pair two)) (sMax interrupted (sMul (sAdd s1 u) credit))

/-- Minimize the price after the slow-clock discount. If the interrupted
cycle rises faster than the discount, stop where the constant cycles
cease to dominate. Otherwise stop where continuous play dominates. -/
def runAdvanceCredit (mute stop step u : K) : K :=
  let two := sAdd s1 s1
  let three := sAdd two s1
  let pair := sAdd mute stop
  let fixed := sMax mute (sDiv pair two)
  let restart := sAdd pair (sDiv step three)
  let loop := sDiv fixed (sAdd s1 u)
  if AlgScalar.lt (sMul three (slotDiscount s1)) (sAdd two u) then
    sMin loop (sDiv (sMax s0 (sSub (sMul three fixed) restart)) (sAdd two u))
  else
    sMax loop (sDiv restart (sAdd s1 (sMul two u)))

def OutputCharge.limit (mode : OutputCharge) (mute stop step u : K) : K :=
  match mode with
  | .uniform => crossingCredit false mute stop step
  | .restart => crossingCredit true mute stop step
  | .advance => runAdvanceCredit mute stop step u

def OutputCharge.price (mode : OutputCharge) (mute stop step u credit : K) : K :=
  match mode with
  | .uniform => slotPrice mute stop step
  | .restart => runPrice mute stop step
  | .advance => runAdvancePrice mute stop step u credit

/-- At latency in [-period, drain] and a positive target, the worst
error occurs at an endpoint. Budget the early endpoint up to √z. -/
def trackingBudget (period drain z : K) : K :=
  sMax (square drain) (square (sAdd period (AlgScalar.sqrt z)))

/-- The sync objective is bounded by the mean squared distance to any
common time. The midpoint of [-period, drain] minimizes the maximum
distance, including when some speakers never cover the frame. -/
def framePrice (rate drain : K) (c : EvalWeights K) (z : K) : K :=
  let period := sDiv (sExp maxClockLogRateK) rate
  let radius := sDiv (sAdd drain period) (sAdd s1 s1)
  sMul period (sAdd (sAdd (sMul c.sync (square radius)) (sMul c.latency drain))
    (sMul c.tracking (trackingBudget period drain z)))

/-- Coefficient of the fourth moment in the excess over the budget.
The factor 1 + period/√z comes from the tangent to the early endpoint
as a function of squared target latency. -/
def fourthPrice (rate : K) (c : EvalWeights K) (z : K) : K :=
  let period := sDiv (sExp maxClockLogRateK) rate
  let slope := sAdd s1 (sDiv period (AlgScalar.sqrt z))
  let two := sAdd s1 s1
  sDiv (sMul (sMul period c.tracking) slope) (sMul (sMul two two) z)

/-- E[X⁴] for the target law equals its quantile at two log spreads,
raised to the fourth power. -/
def targetFourth : K := square (square (targetLatencyK (sMul (sAdd s1 s1) targetLogSpreadK)))

/-- Switched target moments at the capture of any given frame. -/
def targetMean : K := targetLatencyK (sDiv targetLogSpreadK (sAdd s1 s1))

def targetSecond : K := square (targetLatencyK targetLogSpreadK)

def targetCenteredSq (x : K) : K :=
  sAdd (square (sSub x targetMean)) (sSub targetSecond (square targetMean))

/-- The farther endpoint is half the span plus the target's distance
from the midpoint. Only the random part pays for clock stretch. -/
def targetEndpointRms (g period : K) : K :=
  let two := sAdd s1 s1
  let center := sDiv (sSub g period) two
  sAdd (sDiv (sAdd g period) two)
    (sMul (sExp maxClockLogRateK) (AlgScalar.sqrt (targetCenteredSq center)))

/-- One source skip budget in addition to the per-output and per-frame prices. -/
def prefixPrice (rate u drain : K) (c : EvalWeights K) (z : K) : K :=
  sAdd (sAdd c.missed (outputPrice rate u c)) (framePrice rate drain c z)

def comparisonThreshold (rate u drain : K) (c : EvalWeights K) (z : K) : K :=
  sMul (sMul rate (sExp maxClockLogRateK)) (prefixPrice rate u drain c z)

def overflowTail (rate : K) (c : EvalWeights K) (z : K) : K :=
  sMul (sMul rate (sExp maxClockLogRateK)) (sMul (fourthPrice rate c z) targetFourth)

/-- The uniform cap and the remaining tracking tail give a coarse
finiteness bound. The cap alone already covers the cost of silence. -/
def coarseRate (rate u drain : K) (c : EvalWeights K) (z : K) : K :=
  let cap := sMax (playbackRateCap c.missed rate) (comparisonThreshold rate u drain c z)
  sAdd cap (sMax s0 (overflowTail rate c z))

section Timing

open Unisono.Solutions.Adaptive.UnifiedAlgKernel

variable {H : Type} {R : Nat} [DecidableEq H]

/-- Reasons a callback cannot be certified before generating its samples.
Only a positive result implies anything about the eventual commands. -/
inductive RunCheck where
  | inactive
  | entry
  | gap
  | switch
  | timing
  | ready
  deriving DecidableEq, BEq, Repr

/-- The open resampler window fits in [a,b) precisely on a closed
interval of positions. A cache starting at zero has no left neighbour.
Keep a negative upper endpoint when even position zero lacks lookahead. -/
def positionSpan (la : Nat) (iv : Nat × Nat) : K × K :=
  (AlgScalar.ofNat (if iv.1 == 0 then 0 else iv.1 + (la-1)),
    sSub (AlgScalar.ofNat iv.2) (AlgScalar.ofNat la))

/-- Invert the affine timing guard on one side of the schedule change.
At a restart keep the receiver's monotone lower limit. A continuous
step must also satisfy the upper and lower speed limits. -/
def positionBand (cfg : AlgConfig H R K) (p : DerivedParams K) (h : H)
    (st : AlgState H R K) (r : Fin R) (orig : K) (ref : Nat) (read : K)
    (k : Nat) (last : Option (PlayMemory K)) (old : Bool) : K × K :=
  let sp := stepAskedSyncPair cfg h st orig
  let out := sAdd sp.1 (sMul sp.2 (sMul (AlgScalar.ofNat k) (sDiv s1 cfg.rate)))
  let levels := if old then st.prevLevels else st.levels
  let level := sMax s0 (sMin (assocGet levels r s0) p.knobs.maxLat)
  let gate := sMul p.knobs.lqrGateFrac p.syncErrGate
  let limit := sAdd p.knobs.maxLat p.knobs.lqrClampDur
  let width := sMul (sAdd limit cfg.capBufDur) cfg.rate
  let x := fun age => sAdd (AlgScalar.ofNat ref) (sMul (sSub (sSub out read) age) cfg.rate)
  let lo := sMax (sSub (AlgScalar.ofNat ref) width) (x (sMin limit (sAdd level gate)))
  let hi := sMin (sAdd (AlgScalar.ofNat ref) width) (x (sMax s0 (sSub level gate)))
  let sw := AlgScalar.ofNat st.switchFrame
  let anchor := if old then sSub sw (AlgScalar.ofNat (levelSwitchCooldown cfg p.knobs)) else sw
  let low := sMax anchor lo
  match last with
  | none => (low,hi)
  | some (i,y,_,_) =>
    let u := p.knobs.speedBound
    if k == i+1 then
      (sMax low (sSub (sAdd y s1) u), sMin hi (sAdd (sAdd y s1) u))
    else (sMax low (sAdd y (sAdd s1 u)),hi)

/-- Leftmost position in this intersection. Equality is permitted
at a resampler edge. The switch frame belongs to the new schedule. -/
def positionIn (la sw : Nat) (old : Bool) (band : K × K) (iv : Nat × Nat) : Option K :=
  let span := positionSpan la iv
  let x := sMax band.1 span.1
  if AlgScalar.le x (sMin band.2 span.2) && (!old || AlgScalar.lt x (AlgScalar.ofNat sw))
    then some x else none

/-- Search the entire cache with constant auxiliary storage. This is
the feasibility set before pricing starts, choosing a pace or rounding
a retry. It uses no knowledge of later arrivals or device deadlines. -/
def positionOpen (cfg : AlgConfig H R K) (p : DerivedParams K) (h : H)
    (st : AlgState H R K) (r : Fin R) (orig : K) (ref : Nat) (read : K)
    (k : Nat) (last : Option (PlayMemory K)) : Bool :=
  let side (old : Bool) :=
    let band := positionBand cfg p h st r orig ref read k last old
    st.held.any fun iv => (positionIn p.lookahead st.switchFrame old band iv).isSome
  side true || side false

/-- Receiver-local eligibility for the position search. The device's
physical deadline is checked separately on the realized trajectory. -/
def positionAllowed (cfg : AlgConfig H R K) (p : DerivedParams K) (h : H)
    (st : AlgState H R K) (now : K) (r : Fin R) (orig : K)
    (last : Option (PlayMemory K)) (k : Nat) : Bool :=
  syncIsFresh cfg p.knobs h st now && stepAskedFenceOk cfg p h st now &&
    match st.capRef with
    | none => false
    | some (ref,read,_) => positionOpen cfg p h st r orig ref read k last


/-- Cover all open resampling windows from x through y by one cached
interval. At an integral y the frame y + lookahead is unnecessary. -/
def cachedSpan (la : Nat) (held : List (Nat × Nat)) (x y : K) : Bool :=
  let left := AlgScalar.floorNat x - (la - 1)
  let right := ceilSlots y + la
  held.any fun a => decide (a.1 ≤ left ∧ right ≤ a.2)

/-- After the first issued position x, bound every possible regulated
position for n more samples. With a fixed deadline all timing limits
reduce to affine inequalities at three vertices. -/
def sweepCheck (u : K) (la sw : Nat) (held : List (Nat × Nat))
    (guard : Nat → K → Bool) (k n : Nat) (x : K) : RunCheck :=
  let slow := sAdd x (sMul (AlgScalar.ofNat n) (sSub s1 u))
  let fast := sAdd x (sMul (AlgScalar.ofNat n) (sAdd s1 u))
  let cut := AlgScalar.ofNat sw
  if !cachedSpan la held x fast then .gap
  else if AlgScalar.lt x cut && AlgScalar.le cut fast then .switch
  else if guard k x && guard (k+n) slow && guard (k+n) fast then .ready
  else .timing

/-- A scheduled switch need not interrupt playback. If the swept region
straddles it, test each deadline on the entire region. The actual switch
frame still enters the cooldown constraint in both guards. -/
def callbackSweep (cfg : AlgConfig H R K) (p : DerivedParams K) (h : H)
    (st : AlgState H R K) (r : Fin R) (orig : K) (ref : Nat) (read : K)
    (start n : Nat) (x : K) : RunCheck :=
  let test sw state := sweepCheck p.knobs.speedBound p.lookahead sw st.held
    (stepAskedGuard cfg p h state r orig ref read) start n x
  let single := test st.switchFrame st
  if single = .switch then
    if test 0 {st with levels := st.prevLevels} = .ready ∧
        test 0 {st with prevLevels := st.levels} = .ready then .ready else .switch
  else single

/-- Keep a witnessed lower endpoint. A failed test need not rule out
a longer run, especially at a schedule change. Only successes count. -/
def searchSweep (test : Nat → RunCheck) (lo hi : Nat) : Nat → Nat
  | 0 => lo
  | fuel+1 =>
    if hi ≤ lo+1 then lo else
    let mid := (lo+hi)/2
    if test mid = .ready then searchSweep test mid hi fuel
    else searchSweep test lo mid fuel

/-- Number of further samples certified without running the regulator.
The common case takes one test. The fallback uses logarithmic work. -/
def sweptSteps (test : Nat → RunCheck) (n : Nat) : Nat :=
  if test n = .ready then n else searchSweep test 0 n (n.log2 + 1)

/-- After issuing x at slot k, price the uninterrupted part of this
callback. The position comes from the real regulator. No future
arrivals, future proposals or device times enter the test. -/
def callbackReach (cfg : AlgConfig H R K) (p : DerivedParams K) (h : H)
    (st : AlgState H R K) (r : Fin R) (orig : K) (k stop : Nat) (x : K) : Nat :=
  match st.capRef with
  | none => 1
  | some (ref,read,_) =>
    sweptSteps (fun n => callbackSweep cfg p h st r orig ref read k n x) (stop-(k+1)) + 1

/-- Only callback inputs enter this test. The first proposal uses the
real controller, including its restart decision. The remaining samples
need no trajectory rollout. Device timeliness is charged separately. -/
def callbackCheck (cfg : AlgConfig H R K) (p : DerivedParams K) (h : H)
    (st : AlgState H R K) (now : K) (r : Fin R) (orig : K) (start len : Nat) : RunCheck :=
  if syncIsFresh cfg p.knobs h st now && stepAskedFenceOk cfg p h st now then
    match st.capRef with
    | none => .inactive
    | some (ref, read, _) =>
      let init := assocGet st.lastPlayed r none
      let g := guardedAt cfg p h st r orig ref read start init
      let target := stepAskedTarget cfg p h st r orig ref read start
      match (playSampleStep p.knobs.speedBound p.playout g target init start).2 with
      | none => .entry
      | some x => callbackSweep cfg p h st r orig ref read start (len-1) x
  else .inactive

/-- Can this callback start or continue a run? Up to its first accepted
position the incoming playback memory cannot change. Test each slot
with that same memory, without advancing the receiver or the device. -/
def callbackOffer (cfg : AlgConfig H R K) (p : DerivedParams K) (h : H)
    (st : AlgState H R K) (now : K) (r : Fin R) (orig : K) (start len : Nat) : Bool :=
  if syncIsFresh cfg p.knobs h st now && stepAskedFenceOk cfg p h st now then
    match st.capRef with
    | none => false
    | some (ref, read, _) =>
      let init := assocGet st.lastPlayed r none
      (List.range' start len).any fun k =>
        let g := guardedAt cfg p h st r orig ref read k init
        let target := stepAskedTarget cfg p h st r orig ref read k
        (playSampleStep p.knobs.speedBound p.playout g target init k).2.isSome
  else false

/-- Saving with no peer contribution. Positive values favor playback. -/
def admissionSaving (rate risk x : K) (w : EvalWeights K) : K :=
  sSub (sMul w.missed rate) (sMul x (sAdd w.latency (sMul (sMul risk w.tracking) x)))

/-- Width of the pair price interval. The peer may be following a
previous announcement anywhere inside the common radius, including
when the incoming offer has a much better clock. -/
def overlapPrice (R : Nat) (risk limit x : K) (w : EvalWeights K) : K :=
  sMul (peerPrice R w) (squared (sAdd (sMul (AlgScalar.sqrt risk) x) limit))

def admissionMargin (R : Nat) (rate risk limit x : K) (w : EvalWeights K) : K :=
  sSub (admissionSaving rate risk x w) (sDiv (overlapPrice R risk limit x w) (sAdd s1 s1))

/-- Largest signed saving from reversing the bit over the pair price
interval. At a negative value all proxy prices favor keeping the bit. -/
def admissionSwitchUpper (R : Nat) (ready : Bool) (rate risk limit x : K) (w : EvalWeights K) : K :=
  let hi := admissionSaving rate risk x w
  if ready then sSub (overlapPrice R risk limit x w) hi else hi

/-- An alternative exists only on a current estimate with a schedule
inside the latency horizon. Retain the implemented comparison, including
its zero miss price convention and floating-point boundary behavior. -/
def admissionOffer (p : DerivedParams K) (st : AlgState H R K) (dst : H) (now : K) :
    Option (Bool × K) := do
  let e ← lookupEdge st.edges dst
  let radius := edgeRadius p e now
  guard (!st.levels.isEmpty && AlgScalar.le (sSub now e.refTime) p.fenceAge &&
    AlgScalar.le radius p.knobs.maxLat)
  return (AlgScalar.le radius p.syncBudget, radius)

/-- Change only the ready bit on this handover's already scheduled
packets for one host, including any simultaneous repair and copy. -/
def setAdmission (dst : H) (ready : Bool) (a : AlgAction H R K) : AlgAction H R K :=
  {a with sends := a.sends.map fun (h,msg,code) =>
    (h, if h = dst then match msg with
      | .audio b first cap target fresh info =>
        .audio b first cap target fresh {info with ready}
      | other => other
    else msg, code)}

/-- Both the absolute deadline and the distance to the selected
level constrain the estimated latency of an emitted sample. -/
def guardLatency (p : DerivedParams K) : K :=
  sAdd p.knobs.maxLat (sMin p.knobs.lqrClampDur (sMul p.knobs.lqrGateFrac p.syncErrGate))

def guardSeconds (p : DerivedParams K) : K :=
  sMul (sExp maxClockLogRateK) (guardLatency p)

/-- Keep enough of the fixed clock allowance to cover an unplayed
frame through the sync price alone. If even the full allowance falls
short, leave it intact for the joint timing and skip calculation. -/
def clockReserve (fixed rate : K) (c : EvalWeights K) : K :=
  if AlgScalar.lt s0 c.sync then
    sMin fixed (AlgScalar.sqrt (sDiv (playbackRateCap c.missed rate) c.sync))
  else fixed

/-- Outside the central expansion (x²/2 ≤ 1) use the Komatsu lower
bound with denominator x + √(x² + 2²). Subtracting the rounded CDF
from one can erase a small positive tail. -/
def endpointTailLower (pi x : K) (pairs : Nat) : K :=
  let two := sAdd s1 s1
  if AlgScalar.le s0 x && AlgScalar.lt two (square x) then
    gaussianRatio pi (square two) x
  else sMax s0 (sSub s1 (centralCdfUpper pi x pairs))

/-- Lower probability that the round trip exceeds a positive threshold.
One long endpoint suffices for increasing delay. For decreasing delay
use the second moment of the conditional probability of a long endpoint. -/
def longRttMass (pi threshold : K) (pairs : Nat) : K :=
  let tail := endpointTailLower pi (rttZ threshold) pairs
  if AlgScalar.le s0 (rttPrivateLoad : K) then tail else sMul tail tail

/-- A lower bound on E[min(b, RTT)]. Paths above the cap still contribute b. -/
def clippedRttMeanLower (pi b : K) (pairs : Nat) : K :=
  if AlgScalar.le b s0 then s0 else
    sAdd (admittedRttMeanLower pi b pairs) (sMul b (longRttMass pi b pairs))

/-- Mean smaller one-way propagation, clipped at the available room.
The smaller share is at most half, so the RTT can be capped at twice the room. -/
def propagationMeanLower (pi room : K) (pairs : Nat) : K :=
  let half := sDiv s1 (sAdd s1 s1)
  let share := sMax s0 (sSub half (AlgScalar.sqrt (splitMomentCap prior.splitCap)))
  let rtt := clippedRttMeanLower pi (sAdd room room) pairs
  sMul (sExp (sSub s0 maxClockLogRateK)) (sMul rtt share)

/-- Twice the trapezoid sum for the clipped propagation mean.
Each path gives a concave function of the cap. -/
def clockArea (step : K) (mean : K → K) : Nat → K
  | 0 => s0
  | n+1 =>
    let x := sMul (AlgScalar.ofNat n) step
    sAdd (clockArea step mean n) (sMul step (sAdd (mean x) (mean (sAdd x step))))

/-- Squared clock error saved by a deduction d is (2 fixed − d) d.
Integrate clipped means up to fixed − reserve, retaining the single
chord if its endpoint bound is stronger. Zero pairs gives one interval. -/
def clockSaving (fixed reserve : K) (pairs : Nat) (mean : K → K) : K :=
  let room := sSub fixed reserve
  let step := sDiv room (AlgScalar.ofNat (pairs+1))
  let top := mean room
  let layers := sAdd (sMul (sAdd reserve reserve) top) (clockArea step mean (pairs+1))
  sMax (sMul (sAdd fixed reserve) top) layers

def fixedClockRms (pi fixed reserve : K) (pairs : Nat) : K :=
  let saved := clockSaving fixed reserve pairs (fun cap => propagationMeanLower pi cap pairs)
  AlgScalar.sqrt (sMax (square reserve) (sSub (square fixed) saved))

/-- RMS excess over the guard, after converting the sender clock
to physical time. Include both device timestamps in the estimate. -/
def lateRms (cfg : AlgConfig H R K) (p : DerivedParams K) (c : EvalWeights K)
    (pi : K) (pairs : Nat) (r : Fin R) : K :=
  let t := clockTerms cfg p r
  let fixed := sAdd t.network t.slope
  let rms := fixedClockRms pi fixed (clockReserve fixed cfg.rate c) pairs
  sMul (sExp maxClockLogRateK) (timingFrameRms cfg p r s1 rms)

def speakerMean (f : Fin R → K) : K :=
  sDiv ((List.finRange R).foldl (fun acc r => sAdd acc (f r)) s0) (AlgScalar.ofNat R)

/-- Per-output-slot charges. Source skips are priced on the capture timeline. -/
def outputRate (rate u : K) (c : EvalWeights K) : K :=
  sMul (sMul rate (sExp maxClockLogRateK)) (outputPrice rate u c)

/-- The receiver retains its previous pace across callbacks. All
continuous triples pay the same change limit and clock wander. -/
def smoothRoughRate (cfg : AlgConfig H R K) (p : DerivedParams K) : K :=
  let u := p.knobs.speedBound
  let width := sAdd u u
  let delta := sMin width (sMul p.playout.gain width)
  -- Each pace sees two clocks. Square the stretch and divide by
  -- the minimum period, adding one more clock factor.
  let stretch (powers : Nat) := sExp (sMul (AlgScalar.ofNat (2 * powers + 1)) maxClockLogRateK)
  let pace := sMul (sMul (sAdd cfg.rate cfg.rate) (stretch 2))
    (square delta)
  -- Two steps of less than two frames plus the interpolation endpoint.
  -- Compare both clock averages with the same endpoint and apply
  -- (a+b)² ≤ 2(a²+b²). The ratio difference uses one numerator
  -- stretch, two from wander and two inverse denominator factors.
  let captureSpan := 2 * 2 + 1
  let wanderFactor := AlgScalar.ofNat (2 * (2 * captureSpan)^2)
  let wander := sMul (sMul (sMul wanderFactor (square (sAdd s1 u)))
    (stretch (1 + 2 + 2))) (sMul (AlgScalar.ofNat R) wanderPairSq)
  sMul (sAdd pace (sDiv wander cfg.rate)) (sMul cfg.rate (sExp maxClockLogRateK))

def interruptedRate (rate u : K) (c : EvalWeights K) : K :=
  sMul (sMul rate (sExp maxClockLogRateK))
    (runPrice c.missed c.discontinuities (stepPrice rate u c))

def controllerOutputRate (cfg : AlgConfig H R K) (p : DerivedParams K) (c : EvalWeights K) : K :=
  let u := p.knobs.speedBound
  sMin (outputRate cfg.rate u c)
    (sAdd (interruptedRate cfg.rate u c) (sMul c.roughness (smoothRoughRate cfg p)))

/-- Upper bound on one speaker's latency charge when the zero deadline
costs at most `price` per speaker. The group can spend its entire budget
on one speaker. With positive sync price, moving away from the common
anchor also spends part of that budget. -/
def commandPriceLimit (count : Nat) (latency sync price : K) : K :=
  let total := sMul (AlgScalar.ofNat count) price
  if AlgScalar.lt s0 sync then
    let two := sAdd s1 s1
    let excess := sDiv (sMul (AlgScalar.ofNat (count-1)) (square latency))
      (sMul (square two) sync)
    sMin total (sAdd price excess)
  else total

/-- Bound every command, including a retained older deadline. A positive
tracking price makes the zero offer depend on an unbounded target. In
that case the uniform comparison keeps the configured horizon.
At zero delay the capped miss and entry charge never exceeds silence. -/
def commandLimit (cfg : AlgConfig H R K) (p : DerivedParams K) : K :=
  let w := p.weights
  if AlgScalar.lt s0 w.latency && AlgScalar.le w.tracking s0 then
    let bound := commandPriceLimit R w.latency w.sync (sMul w.missed cfg.rate)
    sMin p.knobs.maxLat (sDiv bound w.latency)
  else p.knobs.maxLat

/-- At opening the sender pays the opening price. On subsequent
rounds every positive rise is at most the largest possible proposal. -/
def holdBudget (cfg : AlgConfig H R K) (p : DerivedParams K) : K :=
  let top := fun _ : Fin R => commandLimit cfg p
  let renewal := sMax s0 (renewalShare p.knobs.ermRoundDur)
  sMax (capPrice cfg p renewal [] top) (sMax s0 (jumpThreshold cfg p [] top))

/-- When each proposed level serves once as the common alternative,
latency and tracking cancel in the average. Only one ordering of each
distinct pair can raise the miss forecast, by at most one speaker’s
silence price including the charge for interruption. -/
def missSpreadBudget (cfg : AlgConfig H R K) (p : DerivedParams K) : K :=
  sDiv (sMul (AlgScalar.ofNat (R-1)) (sMul p.weights.missed cfg.rate)) (sAdd s1 s1)

/-- Compare the commands both with their maximum and with the average
cost of assigning each one to the whole group. The former gives a
quadratic inequality in the square root of the sync charge. The latter
caps the charge independently of the tracking and latency weights. -/
def commandRadiusCap (cfg : AlgConfig H R K) (p : DerivedParams K) : K :=
  let w := p.weights
  let two := sAdd s1 s1
  let full := sDiv (commandLimit cfg p) two
  if AlgScalar.lt s0 w.sync then
    let slope := sAdd w.latency (sMul (sMul two w.tracking) p.knobs.maxLat)
    let count := sMul (AlgScalar.ofNat R) (AlgScalar.ofNat (R-1))
    let b := sMul slope (AlgScalar.sqrt count)
    let h := holdBudget cfg p
    let shift := sDiv b (sMul two (AlgScalar.sqrt w.sync))
    let root := sAdd shift (AlgScalar.sqrt (sAdd (square shift) h))
    let limit := sMin (square root) (sAdd (missSpreadBudget cfg p) h)
    sMin full (AlgScalar.sqrt (sDiv limit (sMul two w.sync)))
  else full

/-- On the quadratic grid, changing from x to y can increase the
zero-target timing cost by at most this price times (x-y)².
The grid denominator is always positive, even for a zero grid knob. -/
def gridTimingPrice (p : DerivedParams K) : K :=
  let g := AlgScalar.ofNat (max 1 p.knobs.latGrid)
  sAdd (sMul p.weights.latency (sDiv (square g) p.knobs.maxLat))
    (sMul p.weights.tracking g)

/-- If the latest proposal is y and some speaker receives an earlier
proposal, moving everyone to y cannot raise forecast misses. In units
of the spread, at most R-1 speakers pay the timing slope at y. The two
extreme speakers already pay at least half the squared spread in the
anchor objective. Keep the latest grid point that can pass that test. -/
def splitCeiling (count : Nat) (p : DerivedParams K) : K :=
  let g := max 1 p.knobs.latGrid
  let G := gridPoint g p.knobs.maxLat
  let w := p.weights
  (List.range g).foldr (fun i z =>
    let y := G (i+1)
    let slope := sAdd w.latency (sMul w.tracking (sAdd y y))
    let total := sMul (AlgScalar.ofNat (count-1)) slope
    if AlgScalar.lt (sAdd total total) (sMul w.sync (sSub y (G i)))
    then z else sMax y z) s0

/-- A rounded rise starting anywhere below b must either stay below b
or reach the same grid point as a rise from zero. Otherwise repeated
partial steps could amplify a small disagreement. -/
def preservesSplit (p : DerivedParams K) (b : K) : Bool :=
  let step := drainStep p
  let top := sAdd b step
  AlgScalar.le top p.knobs.maxLat &&
    AlgScalar.le (gridSnap p top) (sMax b (gridSnap p step))

/-- Strict grid dominance forces exact agreement. Otherwise intersect
the hold bound with the invariant low-deadline interval when applicable. -/
def commandRadius (cfg : AlgConfig H R K) (p : DerivedParams K) : K :=
  let price := sMul (AlgScalar.ofNat (R-1)) (gridTimingPrice p)
  if AlgScalar.lt price p.weights.sync then s0 else
    let cap := commandRadiusCap cfg p
    let b := splitCeiling R p
    if preservesSplit p b then sMin cap (sDiv b (sAdd s1 s1)) else cap

/-- Receiver allowance relative to its selected command, before the
endpoint clock and device reading errors. -/
def commandSlack (cfg : AlgConfig H R K) (p : DerivedParams K) : K :=
  let stretch := sExp maxClockLogRateK
  let gate := sMul p.knobs.lqrGateFrac p.syncErrGate
  let drift := sMul (sSub stretch s1) (commandLimit cfg p)
  sAdd (sMul stretch (sAdd gate drift)) (sDiv stretch cfg.rate)

def coordinatedRadius (cfg : AlgConfig H R K) (p : DerivedParams K) : K :=
  sAdd (commandRadius cfg p) (commandSlack cfg p)

/-- After startup both the absolute receiver guard and the actual
command constrain delay. The finite startup prefix is charged separately. -/
def latencySeconds (cfg : AlgConfig H R K) (p : DerivedParams K) : K :=
  sMin (guardSeconds p) (sAdd (commandLimit cfg p) (commandSlack cfg p))

def syncRadius (cfg : AlgConfig H R K) (p : DerivedParams K) : K :=
  let span := sAdd (guardSeconds p) (sDiv (sExp maxClockLogRateK) cfg.rate)
  sMin (sDiv span (sAdd s1 s1)) (coordinatedRadius cfg p)

/-- The earliest crossing is one period before capture, regardless of
the receiver's clock estimate. Include the largest fixed clock allowance
only at the late end of the common interval. -/
def crossingRadius (cfg : AlgConfig H R K) (p : DerivedParams K) : K :=
  let stretch := sExp maxClockLogRateK
  let fixed := (List.finRange R).foldr (fun r acc =>
    let t := clockTerms cfg p r
    sMax (sAdd t.network t.slope) acc) s0
  let span := sAdd (sAdd (latencySeconds cfg p) (sDiv stretch cfg.rate)) (sMul stretch fixed)
  sDiv span (sAdd s1 s1)

/-- Keep the skip credit already allocated to each speaker. The clock
drift and both timestamp errors remain outside the fixed interval. -/
def crossingFloor (cfg : AlgConfig H R K) (p : DerivedParams K) (c : EvalWeights K) : Fin R → K :=
  let a := crossingRadius cfg p
  let d := syncRadius cfg p
  fun r =>
    let t := clockTerms cfg p r
    let b := sMul (sExp maxClockLogRateK) (clockReserve (sAdd t.network t.slope) cfg.rate c)
    sMax a (sAdd d b)

/-- Compare common centers after taking the speaker mean. Choosing a
different center for each speaker would erase synchronization error. -/
def syncMeanSq (cfg : AlgConfig H R K) (p : DerivedParams K) (c : EvalWeights K)
    (pi : K) (pairs : Nat) (useCrossing : Bool) : K :=
  if useCrossing then
    let floor := crossingFloor cfg p c
    speakerMean fun r => square (sAdd (floor r)
      (sMul (sExp maxClockLogRateK) (timingFrameRms cfg p r s1 s0)))
  else
    let radius := syncRadius cfg p
    speakerMean fun r => square (sAdd radius (lateRms cfg p c pi pairs r))

/-- Deterministic part of a speaker's timing allowance, given a lower
bound on the radius used to price tracking. -/
def timingAtRadius (cfg : AlgConfig H R K) (p : DerivedParams K)
    (c : EvalWeights K) (r : Fin R) (d : K) : K :=
  let stretch := sExp maxClockLogRateK
  let t := clockTerms cfg p r
  let b := sMul stretch (clockReserve (sAdd t.network t.slope) cfg.rate c)
  let g := latencySeconds cfg p
  sAdd (sAdd (sMul c.sync (square (sAdd (syncRadius cfg p) b))) (sMul c.latency (sAdd g b)))
    (sMul c.tracking (square (sAdd d b)))

/-- The farther endpoint is at least half the span away. Use the
target moments only when this floor still pays for an unplayed frame. -/
def useTargetMoments (cfg : AlgConfig H R K) (p : DerivedParams K) (c : EvalWeights K) (r : Fin R) :
    Bool :=
  let g := guardSeconds p
  let period := sDiv (sExp maxClockLogRateK) cfg.rate
  let span := sAdd g period
  AlgScalar.lt (targetEndpointRms g period) span &&
    AlgScalar.le (playbackRateCap c.missed cfg.rate)
      (timingAtRadius cfg p c r (sDiv span (sAdd s1 s1)))

def trackingRadius (cfg : AlgConfig H R K) (p : DerivedParams K) (c : EvalWeights K) (r : Fin R) : K :=
  let g := guardSeconds p
  let period := sDiv (sExp maxClockLogRateK) cfg.rate
  if useTargetMoments cfg p c r then targetEndpointRms g period else sAdd g period

def trackingFloor (cfg : AlgConfig H R K) (p : DerivedParams K) (c : EvalWeights K) (r : Fin R) : K :=
  let span := sAdd (guardSeconds p) (sDiv (sExp maxClockLogRateK) cfg.rate)
  if useTargetMoments cfg p c r then sDiv span (sAdd s1 s1) else span

def timingBase (cfg : AlgConfig H R K) (p : DerivedParams K) (c : EvalWeights K) (r : Fin R) : K :=
  timingAtRadius cfg p c r (trackingFloor cfg p c r)

/-- A skipped source frame has no timing cost at the skipping speaker.
Only pay the positive shortfall in that speaker's timing allowance. -/
def skipRemainder (cfg : AlgConfig H R K) (p : DerivedParams K) (c : EvalWeights K) (r : Fin R) : K :=
  sMax s0 (sSub (playbackRateCap c.missed cfg.rate) (timingBase cfg p c r))

/-- Use one common center for synchronization and charge each speaker
its own RMS excess. The early endpoint for tracking includes one sample
period. Price the remaining target tail separately at the guard. -/
def timingCharges (cfg : AlgConfig H R K) (p : DerivedParams K) (c : EvalWeights K)
    (pi : K) (pairs : Nat) : K × K × K :=
  let g := latencySeconds cfg p
  let sync := syncMeanSq cfg p c pi pairs
  let e := lateRms cfg p c pi pairs
  (sMul c.sync (sMin (sync false) (sync true)),
   sMul c.latency (speakerMean fun r => sAdd g (e r)),
   sMul c.tracking (speakerMean fun r => square (sAdd (trackingRadius cfg p c r) (e r))))

/-- Shift the common comparison time later to cancel the linear latency
term in the square. This changes only the bound on the same playback. -/
def timingShift (c : EvalWeights K) : K :=
  if AlgScalar.lt s0 c.sync then sDiv c.latency (sAdd c.sync c.sync) else s0

/-- On a played frame the square leaves a constant after cancellation.
On a skip the squared crossing radius already covers part of the miss. -/
def crossingPremium (cfg : AlgConfig H R K) (p : DerivedParams K) (c : EvalWeights K) : K :=
  let mid := crossingRadius cfg p
  let played := sAdd (sMul c.latency mid) (sMul c.sync (square (timingShift c)))
  let skipped := sSub (playbackRateCap c.missed cfg.rate) (sMul c.sync (square mid))
  sMax played skipped

/-- Compare complete frame bills. Only the separate bill needs the
per-speaker skip supplement. Both cover the same tracking errors. -/
def timingFrameRate (cfg : AlgConfig H R K) (p : DerivedParams K) (c : EvalWeights K)
    (pi : K) (pairs : Nat) : K :=
  let (sync, latency, tracking) := timingCharges cfg p c pi pairs
  let skips := speakerMean (skipRemainder cfg p c)
  let separate := sAdd (sAdd (sAdd sync latency) tracking) skips
  if AlgScalar.lt s0 c.sync then
    let crossing := sMul c.sync (syncMeanSq cfg p c pi pairs true)
    sMin separate (sAdd (sAdd crossing (crossingPremium cfg p c)) tracking)
  else separate

/-- A skip must replace the credit for a delivered frame as well as
its original miss price. Use the least allowance across speakers and
both frame comparisons. -/
def skipRoom (cfg : AlgConfig H R K) (p : DerivedParams K) (c : EvalWeights K) : K :=
  let shifted := sAdd (sMul c.sync (square (crossingRadius cfg p))) (crossingPremium cfg p c)
  let floor := (List.finRange R).foldr (fun j a => sMin (timingBase cfg p c j) a) shifted
  let spare := sMax s0 (sSub floor (playbackRateCap c.missed cfg.rate))
  sDiv spare (sMul cfg.rate (sExp maxClockLogRateK))

def deliveryCredit (cfg : AlgConfig H R K) (p : DerivedParams K) (c : EvalWeights K)
    (mode : OutputCharge) : K :=
  let j := stepPrice cfg.rate p.knobs.speedBound c
  sMin (mode.limit c.missed c.discontinuities j p.knobs.speedBound) (skipRoom cfg p c)

def creditedSlot (cfg : AlgConfig H R K) (p : DerivedParams K) (c : EvalWeights K)
    (mode : OutputCharge) : K :=
  let u := p.knobs.speedBound
  let credit := deliveryCredit cfg p c mode
  sSub (mode.price c.missed c.discontinuities (stepPrice cfg.rate u c) u credit)
    (slotDiscount credit)

/-- Deduct the credit inside each output comparison before choosing
between them. The deferred smoothness charge belongs only to runs. -/
def creditedOutputRate (cfg : AlgConfig H R K) (p : DerivedParams K) (c : EvalWeights K) : K :=
  let v := sMul cfg.rate (sExp maxClockLogRateK)
  let smooth := sMul c.roughness (smoothRoughRate cfg p)
  let bill := fun mode => sMul v (creditedSlot cfg p c mode)
  sMin (bill .uniform) (sMin (sAdd (bill .restart) smooth) (sAdd (bill .advance) smooth))

def timingRate (cfg : AlgConfig H R K) (p : DerivedParams K) (c : EvalWeights K)
    (pi : K) (pairs : Nat) : K :=
  let fixed := creditedOutputRate cfg p c
  let tail := overflowTail cfg.rate c (square (guardSeconds p))
  sAdd (sAdd fixed tail) (timingFrameRate cfg p c pi pairs)

/-- The earliest second local start could occur at offset two.
Check whether the receiver would wait even then. -/
def waitsOnRepeat (m d : K) (block : Nat) : Bool :=
  AlgScalar.lt m d && AlgScalar.le (sMul (AlgScalar.ofNat (block - 1)) m) d

/-- A callback can end a carried run and a new run. -/
def refreshCapacity (m d : K) (block : Nat) : Nat :=
  if waitsOnRepeat m d block then min 2 block else block

/-- A second or later local start at offset i needs (block-i+1)*m > d
when m < d. Count the prefix where this is still possible. Recheck
the product used by the receiver in case division rounded up. -/
def repeatPrefix (m d : K) (block : Nat) : Nat :=
  if AlgScalar.lt m d then
    let n := if AlgScalar.lt s0 m then min (block+1) (AlgScalar.floorNat (sDiv d m))
      else block+1
    let paid := if AlgScalar.le (sMul (AlgScalar.ofNat n) m) d then n else n-1
    min block (block+1-paid)
  else block

/-- Two starts need an intervening mute. Only the first local start
can be outside the prefix, in which case it is the only one. -/
def commandStartCapacity (m d : K) (block : Nat) : Nat :=
  min block (max 1 ((repeatPrefix m d block + 1) / 2))

/-- Breaks inside a block require an offer in that block. A break on
entry requires the last command of the preceding block. Keep the counts
separate from uncovered slots and the one-off prefix charge. -/
def callbackRisk (m d u : K) (block slots uncovered internal boundary : Nat) : K :=
  let stops := AlgScalar.ofNat (internal * refreshCapacity m d block + boundary)
  let drift := sMul (sAdd clockExcess u) (AlgScalar.ofNat slots)
  sAdd (sMul m (sAdd (AlgScalar.ofNat (2 * uncovered)) drift)) (sMul (sAdd m d) stops)

/-- Squared error per change of the requested play/mute bit.
Valid even at zero history mass. -/
def commandScoreFactor (mass : Nat) : K :=
  sDiv (AlgScalar.ofNat (2 * (mass + 1))) (AlgScalar.ofNat (2 * mass + 1))

/-- Per-slot mean squared error ceiling relative to the conditional
mute probability. Compare with the fixed prediction 1/2 and with
persistence. Each stop can be paired with a preceding start. -/
def commandScoreLimit (m d : K) (block mass : Nat) : K :=
  let perBlock := AlgScalar.ofNat (2 * commandStartCapacity m d block)
  let f : K := commandScoreFactor mass
  let half := sDiv f (AlgScalar.ofNat 2)
  sMin (sMul half half) (sMul f (sDiv perBlock (AlgScalar.ofNat block)))

/-- At most one partially scored callback remains. Its possible
starts are paid once, independently of the number of full blocks. -/
def commandScoreReserve (m d : K) (block mass : Nat) : K :=
  sMax (AlgScalar.ofNat (mass+1)) (sMul (commandScoreFactor mass)
    (AlgScalar.ofNat (2 * commandStartCapacity m d block)))

/-- A break replaces one slot's mute or roughness charge. Reserve its
excess for each possible break, allowing different device block sizes. -/
def refreshSlot (cfg : AlgConfig H R K) (u : K) (c : EvalWeights K) : K :=
  let a := sMax c.missed (stepPrice cfg.rate u c)
  let extra := sMax s0 (sSub c.discontinuities a)
  let share := fun r => sDiv
    (sMul extra (AlgScalar.ofNat (refreshCapacity c.missed c.discontinuities (cfg.outBlock r))))
    (AlgScalar.ofNat (cfg.outBlock r))
  sAdd a ((List.finRange R).foldr (fun r b => sMax (share r) b) s0)

def refreshTimingRate (cfg : AlgConfig H R K) (p : DerivedParams K) (c : EvalWeights K)
    (pi : K) (pairs : Nat) : K :=
  let fixed := sMul (sMul cfg.rate (sExp maxClockLogRateK)) (refreshSlot cfg p.knobs.speedBound c)
  let tail := overflowTail cfg.rate c (square (guardSeconds p))
  sAdd (sAdd fixed tail) (timingFrameRate cfg p c pi pairs)

end Timing

/-- The one-time charge is divided by the scoring horizon. The input
`early` is the upper endpoint of `preCaptureBounds` in samples. -/
def overflowBoundary (rate u drain : K) (c : EvalWeights K) (z early : K) : K :=
  let startup := sMul (outputPrice rate u c) early
  let bias := playBias c.missed c.discontinuities (stepPrice rate u c)
  sAdd (sAdd (sAdd startup bias) (prefixPrice rate u drain c z))
    (sMul (fourthPrice rate c z) targetFourth)

/-- Last frame that must have been captured to release the block holding
the far end of the open lookahead interval for frame j. -/
def captureLast (block lookahead j : Nat) : Nat :=
  ((j + (lookahead - 1)) / block + 1) * block - 1

/-- Charge for a first crossing. Allow one slow output period for
interpolation and use the shortest sample duration for both factors. -/
def capturePrice (rate latency : K) (block lookahead j : Nat) : K :=
  let short := sDiv (sExp (sNeg maxClockLogRateK)) rate
  let long := sDiv (sExp maxClockLogRateK) rate
  let wait := sMul (AlgScalar.ofNat (captureLast block lookahead j - j)) short
  sMul (sMul latency (sMax s0 (sSub wait long))) short

/-- The price cap per omitted crossing must fit the interruption budget.
The same break credit is used in the full trajectory comparison. -/
def captureCap (u : K) (c : EvalWeights K) : K :=
  let s := sSub s1 u
  let credit := sMul s (breakFraction s c.missed c.discontinuities)
  sDiv c.missed (crossingUnitLoss s credit)

/-- The source can lead minimum required playback by this many frames
per second in the clock envelope, even without interruptions. -/
def captureDeficit (rate u : K) : K :=
  let slow := sMul (sExp (sNeg maxClockLogRateK)) rate
  sSub (sMul (sExp maxClockLogRateK) rate) (sMul (sSub s1 u) slow)

def captureBlockPrice (rate latency : K) (block lookahead : Nat) (z : K) : K :=
  (List.range block).foldl (fun acc j =>
    sAdd acc (sMin z (capturePrice rate latency block lookahead j))) s0

def captureNet (rate u latency : K) (block lookahead : Nat) (z : K) : K :=
  let blocks := sDiv (sMul (sExp (sNeg maxClockLogRateK)) rate) (AlgScalar.ofNat block)
  let gross := sMul blocks (captureBlockPrice rate latency block lookahead z)
  sSub gross (sMul z (captureDeficit rate u))

/-- A long-run comparison for every price cap z in [0, captureCap].
One complete block is enough to evaluate it, regardless of run length. -/
def captureRate (rate u : K) (c : EvalWeights K) (block lookahead : Nat) (z : K) : K :=
  sMax s0 (captureNet rate u c.latency block lookahead z)

/-- Additional transit time that can be priced without exceeding the
miss budget. The capture block already uses z per omitted crossing. -/
def transitRoom (rate u : K) (c : EvalWeights K) (z : K) (remote : Bool) : K :=
  let unit := sMul c.latency (sDiv (sExp (sNeg maxClockLogRateK)) rate)
  if remote && AlgScalar.lt s0 unit then sDiv (sSub (captureCap u c) z) unit else s0

/-- Reflect the directional mark while holding the entire RTT fixed.
The two clipped forward delays together pay at least the clipped RTT.
The smaller-direction estimate can still win for very short caps. -/
def forwardMeanLower (pi room : K) (pairs : Nat) : K :=
  if AlgScalar.le room s0 then s0 else
    let clipped := clippedRttMeanLower pi room pairs
    sMax (propagationMeanLower pi room pairs) (sDiv clipped (sAdd s1 s1))

/-- Per speaker, charge both handover and unavoidable one-way transit.
Reserve one output period for interpolation. The omission price can
depend on the propagation time of the path, even for a policy that
preferentially skips expensive frames. -/
def transitRate (rate u : K) (c : EvalWeights K) (block lookahead : Nat) (z pi : K)
    (pairs : Nat) (remote : Bool) : K :=
  let room := transitRoom rate u c z remote
  let mean := forwardMeanLower pi room pairs
  let extra := sMax s0 (sSub mean (sDiv (sExp maxClockLogRateK) rate))
  let unit := sMul c.latency (sDiv (sExp (sNeg maxClockLogRateK)) rate)
  let count := sSub (sMul (sExp (sNeg maxClockLogRateK)) rate) (captureDeficit rate u)
  let base := captureNet rate u c.latency block lookahead z
  sMax s0 (sAdd base (sMul (sMax s0 count) (sMul unit extra)))

/-- Minimum one-way propagation sufficient to charge z on a frame
whose target is at most the median. Reserve one interpolation period. -/
def trackingDelayAt (rate : K) (c : EvalWeights K) (z : K) : K :=
  let period := sDiv (sExp maxClockLogRateK) rate
  let unit := sMul c.tracking (sDiv (sExp (sNeg maxClockLogRateK)) rate)
  if AlgScalar.lt s0 unit then
    sAdd (sAdd period prior.target.median) (AlgScalar.sqrt (sDiv z unit))
  else s0

/-- The final threshold exhausts the entire omission cap. -/
def lateTrackingDelay (rate u : K) (c : EvalWeights K) : K :=
  trackingDelayAt rate c (captureCap u c)

/-- Divide the available price into equal parts. Index zero charges
the first part and index pairs charges the whole cap. -/
def trackingLayer (rate u : K) (c : EvalWeights K) (pairs j : Nat) : K :=
  let fraction := sDiv (AlgScalar.ofNat (j+1)) (AlgScalar.ofNat (pairs+1))
  trackingDelayAt rate c (sMul (captureCap u c) fraction)

/-- The event at the full price is contained in every cheaper event.
Retain its bound even if numerical CDF estimates are nonmonotone. -/
def trackingMassAt (pi top d : K) (pairs : Nat) : K :=
  let tail (x : K) := longRttMass pi (sAdd x x) pairs
  sDiv (sMax (tail top) (tail d)) (sAdd s1 s1)

/-- Lower bound on the mean fraction of the cap forced by propagation
when the target is low. The same CDF resolution controls the price grid. -/
def trackingMass (rate u : K) (c : EvalWeights K) (pi : K) (pairs : Nat) : K :=
  let top := lateTrackingDelay rate u c
  if AlgScalar.lt s0 top then
    let total := (List.range (pairs+1)).foldl (fun acc j =>
      sAdd acc (trackingMassAt pi top (trackingLayer rate u c pairs j) pairs)) s0
    sDiv total (AlgScalar.ofNat (pairs+1))
  else s0

/-- A low target occurs at half the captures in expectation on each
path event. Debit the entire possible crossing deficit on the same
event. The sum of all increments never exceeds one omission cap. -/
def lateTrackingRate (rate u : K) (c : EvalWeights K) (pi : K) (pairs : Nat)
    (remote : Bool) : K :=
  if remote then
    let slow := sMul (sExp (sNeg maxClockLogRateK)) rate
    let count := sMax s0 (sSub (sDiv slow (sAdd s1 s1)) (captureDeficit rate u))
    sMul (sMul count (captureCap u c)) (trackingMass rate u c pi pairs)
  else s0

/-- Transfer this much latency weight to the tangent of the tracking
loss at a tracking deficit of v seconds. -/
def trackingSlope (tracking v : K) : K := sMul tracking (sAdd v v)

def trackingCredit (rate tracking v : K) : K :=
  sMul (sDiv (sExp (sNeg maxClockLogRateK)) rate) (trackingSlope tracking v)

/-- The degree of the moment used in `targetFourth` is the product
of two squarings. Its derivative determines both prices below. -/
def quarticDegree : K := square (sAdd s1 s1)

/-- The maximum of t - t⁴/(4w³) occurs at w. -/
def targetCut (w : K) : K := sSub w (sDiv w quarticDegree)

def targetDiscount (w : K) : K :=
  sDiv targetFourth (sMul quarticDegree (sMul (square w) w))

/-- Balance the fourth-moment discount against the price of omitted
crossings. This calculation uses the supplied law only during analysis. -/
def balancedTargetScale (rate u : K) : K :=
  let slow := sMul (sExp (sNeg maxClockLogRateK)) rate
  let share := sDiv (captureDeficit rate u) slow
  AlgScalar.sqrt (AlgScalar.sqrt (sDiv targetFourth share))

/-- Allow omissions even when the controller can see which targets
are expensive. Only the residual latency weight pays for handover. -/
def captureTargetRate (rate u : K) (c : EvalWeights K) (block lookahead : Nat) (z v w : K) : K :=
  let residual := sSub c.latency (trackingSlope c.tracking v)
  let base := captureNet rate u residual block lookahead z
  let slow := sMul (sExp (sNeg maxClockLogRateK)) rate
  let mean := sSub (sSub targetMean (targetDiscount w)) (sDiv v (sAdd s1 s1))
  let gain := sSub (sMul slow mean) (sMul (targetCut w) (captureDeficit rate u))
  sMax s0 (sAdd base (sMul (trackingCredit rate c.tracking v) gain))

/-- Variance of the log scale contributed by the shared OS draw and
the independent mark selected by the host switch. -/
def callbackVariance : K :=
  responseVariance prior.callback.slope s1 prior.callback.logSd

/-- In the least favorable modulation the scale is the unmodulated
draw times exp(-1). Work in log units even at very small medians. -/
def callbackLogRatio (threshold : K) : K :=
  sSub (sAdd (sLog threshold) s1) (sLog prior.callback.median)

/-- Shift the two Gaussian draws in proportion to their loadings.
A larger shift improves the jitter term and costs a quadratic penalty.
The comparison holds for every real tilt and positive time threshold. -/
def callbackMissLower (threshold tilt : K) : K :=
  let v : K := callbackVariance
  let two := sAdd s1 s1
  let mean := sAdd (callbackLogRatio threshold) (sMul v (sSub (sDiv s1 two) tilt))
  sExp (sSub (sNeg (sExp mean)) (sDiv (sMul v (square tilt)) two))

/-- Average forced misses per second at one receiver. Each sample in
the block has its own slack and may use its own analysis tilt. -/
def receiverRate (rate lead : K) (block : Nat) (tilt : K → K) : K :=
  let blocks := sDiv (sMul rate (sExp (sNeg maxClockLogRateK))) (AlgScalar.ofNat block)
  let misses := (List.range block).foldl (fun acc j =>
    let t := sMul (sExp maxClockLogRateK) (sAdd lead (sDiv (AlgScalar.ofNat j) rate))
    sAdd acc (callbackMissLower t (tilt t))) s0
  sMul blocks misses

/-- Late first outputs per second. Reserve part of the minimum true
lead for host pauses. Integrate the exponential jitter tail at
fixed scale, and charge disjoint busy intervals to modulated host work.
Both terms apply to the whole population, before imposing any
conditions on the receiver's commands. -/
def firstLateRates (rate lead : K) (block : Nat) (pause : K) : K × K :=
  let fast := sExp maxClockLogRateK
  let slow := sExp (sNeg maxClockLogRateK)
  let duration := sDiv (AlgScalar.ofNat block) rate
  let gap := sMul duration slow
  let tolerance := sSub (sMul slow lead) pause
  let busy := sMin pause gap
  let blocks := sDiv (sMul rate fast) (AlgScalar.ofNat block)
  let a := square tolerance
  -- Integrating the fourth-moment tail from earlier requests gives
  -- ∫[x,∞) t⁻⁴ dt = 1 / (3 x³).
  let jitter := sAdd (sDiv callbackTailFourth (square a))
    (sDiv callbackTailFourth (sMul (sMul (AlgScalar.ofNat 3) gap) (sMul a tolerance)))
  let load := sMul queueModulationRatio
    (queueMoments prior.hostLoadCap s1 s1 prior.osLoad prior.osPause).1
  (sMul blocks jitter, sMul blocks (sDiv (sMul load (sMul fast duration)) busy))

/-- A late first slot bounds every deadline failure of the block. -/
def firstLateLimit (rate lead : K) (block : Nat) (pause : K) : K :=
  let blocks := sDiv (sMul rate (sExp maxClockLogRateK)) (AlgScalar.ofNat block)
  let physical := firstLateRates rate lead block pause
  sMin blocks (sAdd physical.1 physical.2)

/-- Maximum number of source frames whose last required handover
can fall between two consecutive callback starts, after any fixed
translation. Capture groups can straddle an endpoint. -/
def leadExposure (capture output : Nat) : K :=
  let ratio := sDiv (sExp maxClockLogRateK) (sExp (sNeg maxClockLogRateK))
  sAdd (AlgScalar.ofNat (capture + 1)) (sMul (AlgScalar.ofNat output) ratio)

/-- Reserve e seconds of the device lead. Convert to true time at
the fastest clock, capped by what an omitted crossing can pay. -/
def leadCredit (rate u : K) (c : EvalWeights K) (z e : K) : K :=
  sMin (transitRoom rate u c z true) (sMul (sExp (sNeg maxClockLogRateK)) e)

/-- A request that eats into the reserve can forfeit the lead
credit on every exposed frame, even on paths with unusually long
propagation. The capture and forward parts are still payable. -/
def leadDebit (rate u : K) (c : EvalWeights K) (capture output : Nat)
    (z lead e pause : K) : K :=
  let unit := sMul c.latency (sDiv (sExp (sNeg maxClockLogRateK)) rate)
  let loss := sMul unit (leadCredit rate u c z e)
  sMul (sMul loss (leadExposure capture output))
    (firstLateLimit rate (sSub lead e) output pause)

/-- Charge capture, propagation and device lead jointly. Use only
the residual omission budget to clip the propagation distribution.
The reserve e and host allowance pause are analysis variables. -/
def leadRate (rate u : K) (c : EvalWeights K) (capture la output : Nat)
    (z lead e pause pi : K) (pairs : Nat) (remote : Bool) : K :=
  let unit := sMul c.latency (sDiv (sExp (sNeg maxClockLogRateK)) rate)
  let l := leadCredit rate u c z e
  let room := transitRoom rate u c (sAdd z (sMul unit l)) remote
  let mean := sAdd l (forwardMeanLower pi room pairs)
  let extra := sMax s0 (sSub mean (sDiv (sExp maxClockLogRateK) rate))
  let count := sSub (sMul (sExp (sNeg maxClockLogRateK)) rate) (captureDeficit rate u)
  let base := captureNet rate u c.latency capture la z
  let gross := sAdd base (sMul count (sMul unit extra))
  sMax s0 (sSub gross (leadDebit rate u c capture output z lead e pause))

/-- A request late for the first sample can still serve later samples.
Sum the exposure at each deadline. The same host allowance is valid
throughout the block because the available lead only increases. -/
def lateSlotLimit (rate lead : K) (block : Nat) (pause : K) : K :=
  (List.range block).foldl (fun acc j =>
    let slack := sAdd lead (sDiv (AlgScalar.ofNat j) rate)
    sAdd acc (firstLateLimit rate slack block pause)) s0

/-- Only the missed-frame credit on issued plays. -/
def lostCreditLimit (m rate lead : K) (block : Nat) (pause : K) : K :=
  sMul m (lateSlotLimit rate lead block pause)

/-- Playing every timely slot can cost one break per late first
deadline. A partially late block only loses the affected prefix. -/
def lateBlockPrice (m d rate lead : K) (block : Nat) (pause : K) : K :=
  sAdd (lostCreditLimit m rate lead block pause)
    (sMul d (firstLateLimit rate lead block pause))

/-- Starts in the command stream and the first deadlines missed by
the device are priced separately. Keep the direct break cap when the
receiver can restart without waiting for the next callback. -/
def interruptionLimit (m d rate lead : K) (block : Nat) (pause : K) : K :=
  let blocks := sDiv (sMul rate (sExp maxClockLogRateK)) (AlgScalar.ofNat block)
  let late := firstLateLimit rate lead block pause
  let starts := sMul blocks (AlgScalar.ofNat (commandStartCapacity m d block))
  sMin (sMul blocks (AlgScalar.ofNat (refreshCapacity m d block))) (sAdd starts late)

/-- A device can erase a prefix, creating one additional physical
start. A costly start either meets a late callback within the next n
blocks or pays the remaining premium after n complete timely blocks.
The horizon is for analysis only. -/
def startLimit (m d rate lead : K) (block : Nat) (pause : K) (n : Nat) : K :=
  let blocks := sDiv (sMul rate (sExp maxClockLogRateK)) (AlgScalar.ofNat block)
  let late := firstLateLimit rate lead block pause
  let cap := AlgScalar.ofNat (min block (commandStartCapacity m d block + 1))
  let tail := sMax s0 (sSub d (sMul (AlgScalar.ofNat (n*block+1)) m))
  let extra := sSub (sMax s0 (sSub d m)) tail
  sAdd (sMul blocks (sMul cap tail)) (sMul late (sMul (AlgScalar.ofNat n) (sMul cap extra)))

section RunTiming
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
variable {H : Type} {R : Nat} [DecidableEq H]

/-! Bound the sender-minus-receiver clock offset from a receiver's own
pong observations. The state stores intercepts only. Expanding both
sides at the current local time accounts for drift since each probe. -/
namespace ProbeBand

/-- The two clocks can drift in opposite directions. -/
def stretch : K := sExp (sAdd maxClockLogRateK maxClockLogRateK)

def drift : K := sSub stretch s1

def update (sender : H) (old : Option (K × K)) (ev : AlgEvent H R K) : Option (K × K) :=
  match ev.obs with
  | .received src (.pong t₁ t₂ t₃) _ stamp =>
    if src = sender then
      let lo := sAdd (sSub t₃ stamp) (sMul drift stamp)
      let hi := sSub (sSub t₂ t₁) (sMul drift t₁)
      match old with
      | none => some (lo, hi)
      | some (l, u) => some (sMax l lo, sMin u hi)
    else old
  | _ => old

/-- Distance from the actual affine correction to the more distant
edge of the interval. Include its variation across the callback. The
existing admission bound is the fallback even before the first pong. -/
def radius (cfg : AlgConfig H R K) (p : DerivedParams K) (r : Fin R)
    (b : Nat) (now orig : K) (sp : K × K) (band : Option (K × K)) : K :=
  if cfg.host r = cfg.sender then s0 else
  let cap := sMax s0 (startupClockError cfg p r)
  match band with
  | none => cap
  | some (l, u) =>
    let endRead := sAdd now (sMul stretch (sAdd (cfg.speakerLead r) (cfg.outBlockDur r)))
    let pad := sMul drift endRead
    let slope := sSub sp.2 s1
    let start := sDiv (AlgScalar.ofNat (b * cfg.outBlock r)) cfg.rate
    let delta := sAdd (sSub sp.1 orig) (sMul slope start)
    let err := sMax (sSub delta (sSub l pad)) (sSub (sAdd u pad) delta)
    sMin cap (sAdd (sMax s0 err) (sMul (AlgScalar.abs slope) (cfg.outBlockDur r)))

/-- Charge the worse of the two endpoints of the first covering step. -/
def energy (left right : K) : K := square (sMul (sExp maxClockLogRateK) (sMax left right))

/-- The command, controller slack and device timestamps retain their
own prices. This part does not depend on network delay. -/
def base (cfg : AlgConfig H R K) (p : DerivedParams K) : K :=
  speakerMean fun r =>
    let reads := sAdd (AlgScalar.sqrt (captureFrameSq cfg p.knobs))
      (AlgScalar.sqrt (playbackFrameSq cfg p.knobs r))
    square (sAdd (coordinatedRadius cfg p) (sMul (sExp maxClockLogRateK) reads))

/-- RMS triangle inequality after averaging over all speakers and
capture times. The second moment is weighted by covered duration. -/
def sync (fixed moment : K) : K :=
  square (sAdd (AlgScalar.sqrt fixed) (AlgScalar.sqrt moment))

end ProbeBand

namespace Readout

/-- The latency tested by stepAskedGuard at the rendered position x.
Both timestamps and the affine correction are local to this request. -/
@[inline] def delay (rate : K) (sp : K × K) (ref : Nat) (stamp : K) (k : Nat) (x : K) : K :=
  let inv := sDiv s1 rate
  let out := sAdd sp.1 (sMul sp.2 (sMul (AlgScalar.ofNat k) inv))
  positionDelay out (AlgScalar.ofNat ref) stamp inv x

/-- Convert the probe interval and the sender's rate uncertainty to
seconds. The final sample covers the interpolation to the right endpoint.
Device timestamp errors have a separate mean-square allowance. -/
@[inline] def uncertainty (rate z width : K) : K :=
  let e := sExp maxClockLogRateK
  sAdd (sMul e (sAdd width (sMul (sSub e s1) (AlgScalar.abs z)))) (sDiv e rate)

/-- Reference for auditing simultaneous playback. The controller
never observes the other receivers' estimates. -/
def center (xs : List (Option (K × K))) : K :=
  let total := xs.foldl (fun (a : K × Nat) x => match x with
    | none => a
    | some (z, _) => (sAdd a.1 z, a.2 + 1)) (s0, 0)
  sDiv total.1 (AlgScalar.ofNat (max 1 total.2))

/-- Three timing allowances before the device error. A frame
that was never covered earns no timing charge. -/
@[inline] def widths (mid target : K) : Option (K × K) → K × K × K
  | none => (s0, s0, s0)
  | some (z, u) =>
    (sAdd (AlgScalar.abs (sSub z mid)) u, sAdd (sMax s0 z) u,
      sAdd (AlgScalar.abs (sSub z target)) u)

/-- Combined capture and playback timestamp allowance in seconds. -/
def deviceSq (cfg : AlgConfig H R K) (kn : TightKnobs K) : K :=
  speakerMean fun r =>
    square (sMul (sExp maxClockLogRateK) (sAdd (AlgScalar.sqrt (captureFrameSq cfg kn))
      (AlgScalar.sqrt (playbackFrameSq cfg kn r))))

/-- First moment for latency, second moments for the two quadratic costs.
Pool over the prior and elapsed time before applying this function. -/
def charges (c : EvalWeights K) (device sync latency tracking : K) : K × K × K :=
  (sMul c.sync (ProbeBand.sync device sync),
    sMul c.latency (sAdd (AlgScalar.sqrt device) latency),
    sMul c.tracking (ProbeBand.sync device tracking))

end Readout

def stopRate (cfg : AlgConfig H R K) (c : EvalWeights K) (pause : Fin R → K) : K :=
  speakerMean fun r =>
    interruptionLimit c.missed c.discontinuities cfg.rate (cfg.speakerLead r) (cfg.outBlock r) (pause r)

/-- Charge only the excess of a break over a slot's existing allowance.
Each receiver uses its own block size, lead and analysis split. -/
def startOutputRate (cfg : AlgConfig H R K) (u : K) (c : EvalWeights K)
    (pause : Fin R → K) : K :=
  let base := sMax c.missed (stepPrice cfg.rate u c)
  let extra := sMax s0 (sSub c.discontinuities base)
  let rate := sMul cfg.rate (sExp maxClockLogRateK)
  sAdd (sMul rate base) (sMul extra (stopRate cfg c pause))

/-- A single play can end a run. With two plays there can also be a
terminal crossing and a speed change across the gap. After debiting
one mute price per slot, charge only the larger remaining deficit. -/
def runBreakPrice (m d j u q : K) : K :=
  let two := sAdd s1 s1
  let endStep := sAdd (sDiv j (sAdd two s1)) (sMul (sAdd two u) q)
  sMax (sMax s0 (sSub d m)) (sSub (sAdd d endStep) (sAdd m m))

/-- Each continuing step advances by at most 1+u. The credit is
limited by that step's mute price and by the replacement allowance
in the frame comparison. Above the kink in the break price, compare
the marginal break cost with the slow capture rate. -/
def runCredit (m d j u room slots stops : K) : K :=
  let cap := sMin room (sDiv m (sAdd s1 u))
  let two := sAdd s1 s1
  let span := sAdd two u
  if AlgScalar.lt (sMul slots (slotDiscount s1)) (sMul span stops) then
    let spare := sSub (sMax m (sSub (sAdd m m) d)) (sDiv j (sAdd two s1))
    sMin cap (sDiv (sMax s0 spare) span)
  else cap

/-- Use the same source-frame credit and actual interruptions on
one playback. Continuous triples retain the regulator charge. -/
def deliveredOutputRate (cfg : AlgConfig H R K) (p : DerivedParams K) (c : EvalWeights K)
    (pause : Fin R → K) : K :=
  let u := p.knobs.speedBound
  let j := stepPrice cfg.rate u c
  let v := sMul cfg.rate (sExp maxClockLogRateK)
  let stops := stopRate cfg c pause
  let q := runCredit c.missed c.discontinuities j u (deliveryCredit cfg p c .advance) v stops
  let fee := runBreakPrice c.missed c.discontinuities j u q
  sAdd (sAdd (sMul v (sSub c.missed (slotDiscount q))) (sMul stops fee))
    (sMul c.roughness (smoothRoughRate cfg p))

def startTimingRate (cfg : AlgConfig H R K) (p : DerivedParams K) (c : EvalWeights K)
    (pi : K) (pairs : Nat) (pause : Fin R → K) : K :=
  let fixed := sMin (startOutputRate cfg p.knobs.speedBound c pause) (deliveredOutputRate cfg p c pause)
  let tail := overflowTail cfg.rate c (square (guardSeconds p))
  sAdd (sAdd fixed tail) (timingFrameRate cfg p c pi pairs)

/-- Fastest possible capture minus the minimum source advance if
all outputs play at the slowest allowed pace and device clock. -/
def restartSkipRate (rate u m : K) : K :=
  sMul m (captureDeficit rate u)

/-- The source advance lost at a muted slot can reappear as extra
skips when playback resumes. -/
def skipPerMute (u m : K) : K := sMul m (sSub s1 u)

/-- Extra price per mute beyond the command predictor. The predictor
already charges the missed sample and the start of an interruption. -/
def forecastExtra (rate u : K) (c : EvalWeights K) : K :=
  sAdd (skipPerMute u c.missed) (sDiv (stepPrice rate u c) (sAdd (sAdd s1 s1) s1))

/-- One muted output can end one run and close the last continuous
pair before it. The corresponding speed change spans at least three
device periods. Uninterrupted triples have a separate rate. -/
def mutePrice (rate u : K) (c : EvalWeights K) : K :=
  sAdd (sAdd (sAdd c.missed c.discontinuities)
    (sDiv (stepPrice rate u c) (sAdd (sAdd s1 s1) s1))) (skipPerMute u c.missed)

/-- Cost remaining before any charge for actual muted outputs.
The timing charge uses no supplement for unplayed source frames. -/
def coverageFixed (cfg : AlgConfig H R K) (p : DerivedParams K) (c : EvalWeights K)
    (pi : K) (pairs : Nat) : K :=
  let tail := overflowTail cfg.rate c (square (guardSeconds p))
  let (sync, latency, tracking) := timingCharges cfg p c pi pairs
  let skip := restartSkipRate cfg.rate p.knobs.speedBound c.missed
  sAdd (sAdd (sAdd skip tail) (sAdd (sAdd sync latency) tracking))
    (sMul c.roughness (smoothRoughRate cfg p))

end RunTiming

/-- Six independent marks must lie within one standard deviation.
Use an upper bound on each one-sided tail before taking the product. -/
def centralMarkMass (pi : K) (pairs : Nat) : K :=
  sMax s0 (sSub s1 (sMul (sAdd s1 s1) (centralCdfUpper pi (sNeg s1) pairs)))

/-- Reference duration for the latency charge and for observing the
outage jump. This is the first component at zero network score and a
regime mark of minus one standard deviation. -/
def outageSpan : K := logNormK (sLog prior.outage.first) prior.outage.logSd (sNeg s1)

def outageExposure (net : K) : K :=
  let pause := prior.linkLoad
  let outage := prior.outageLoad
  let a := sAdd (sAdd (sAdd pause.intercept (sMul pause.slope net)) pause.sd) s1
  let b := sSub (sSub (sAdd outage.intercept (sMul outage.slope net)) outage.sd) s1
  let load := sMul prior.linkLoadCap (sDiv (sExp b) (sAdd (sAdd s1 (sExp a)) (sExp b)))
  let w := sigmoidK (sSub (sSub prior.mixtureCenter (sMul prior.stormMixSensitivity net))
    prior.mixtureWidth)
  let d := prior.outage
  let upper := logNormK (sAdd (sMax (sLog d.first) (sLog d.second)) (sMul d.slope net))
    d.logSd s1
  sMul (sDiv (sMul w load) upper) outageSpan

def outageSlots (u : K) : Nat :=
  Unisono.Solutions.Adaptive.UnifiedAlgKernel.ceilSlots (sDiv s1 (sSub s1 u)) + 1

/-- Rate of the guaranteed charge for a blocked remote output window.
The two branches charge missed samples and latency respectively. -/
def outagePrice (rate u missed latency : K) : K :=
  let two := sAdd s1 s1
  let bad := sDiv missed (sMul two (sAdd two (sDiv s1 (sSub s1 u))))
  let slow := sDiv (sMul (sMul latency outageSpan) (sExp (sNeg maxClockLogRateK))) rate
  sDiv (sMul (sMul (sMin bad slow) rate) (sExp (sNeg maxClockLogRateK)))
    (AlgScalar.ofNat (outageSlots u))

/-- Probability contribution of a long jump and no switch over the
same interval. The remaining integral is over the pair network score. -/
def outageProbability (rate u mass net : K) : K :=
  let slow := sExp maxClockLogRateK
  let lookback := sAdd outageSpan (sDiv slow rate)
  let block := sAdd lookback (sDiv (sMul slow (AlgScalar.ofNat (outageSlots u))) rate)
  let hazard := outageExposure net
  let duration := outageMean1K net (sNeg s1)
  let tail := sDiv (sAdd block outageSpan) duration
  let switches := sMul (swRateLinkK s1) outageSpan
  let marks := square (sMul (square mass) mass)
  sMul (sMul marks (sExp (sNeg switches))) (sMul hazard (sExp (sSub (sNeg hazard) tail)))

end Unisono.Solutions.Tight.Bellman
