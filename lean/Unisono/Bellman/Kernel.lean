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

open Unisono.Solutions.Adaptive.UnifiedAlgKernel in
/-- Static error of the sender's linear RTT estimate on a remote path.
The two-sided tail is evaluated once per route, across all decisions. -/
def rttScoreTail (pi radius : K) : K :=
  let σ := AlgScalar.sqrt (rttScoreRisk (rttScoreGain : K))
  let left := normalCdfUpper pi (sDiv (sNeg radius) σ)
  sMin s1 (sAdd left left)

/-- Decompose the larger endpoint score into its Gaussian average
and the absolute half-difference. The two terms are independent. -/
def rttAverageVar : K :=
  sAdd (squared prior.sharedNetwork)
    (sDiv (squared prior.privateNetwork) (sAdd s1 s1))

def rttNoiseVar : K :=
  sAdd (squared (sMul prior.rtt.slope prior.routeRtt)) (squared prior.rtt.logSd)

def rttAverageLogVar : K :=
  sAdd (sMul (squared prior.rtt.slope) rttAverageVar) rttNoiseVar

/-- If the endpoint difference were also revealed, subtract its
contribution before estimating the average from log propagation. -/
def rttAverageGain : K :=
  sDiv (sMul prior.rtt.slope rttAverageVar) rttAverageLogVar

/-- Irreducible mean square even with this extra observation. -/
def rttInformedRisk : K :=
  sDiv (sMul rttAverageVar rttNoiseVar) rttAverageLogVar

open Unisono.Solutions.Adaptive.UnifiedAlgKernel in
/-- Upper bound on the mean squared difference from the Bayes readout
of the base round trip. Use a sum of squares to avoid cancellation. -/
def rttPosteriorGap : K :=
  let g := (rttScoreGain : K)
  sAdd (sMul (squared (sSub rttAverageGain g)) rttAverageLogVar)
    (sMul (squared (sSub s1 (sMul g prior.rtt.slope)))
      (sDiv (squared prior.privateNetwork) (sAdd s1 s1)))

section Affine
open Unisono.Solutions.Adaptive.UnifiedAlgKernel

/-- The worse of two Gaussian endpoints is their average plus the
absolute half-difference. This is the mean of that difference. -/
def rttScoreMean (pi : K) : K :=
  sDiv prior.privateNetwork (AlgScalar.sqrt pi)

def rttCenteredVar (pi : K) : K :=
  sSub networkVariance (squared (rttScoreMean pi))

def rttCenteredLogVar (pi : K) : K :=
  sAdd (sMul (squared prior.rtt.slope) (rttCenteredVar pi)) rttNoiseVar

/-- Information benchmark on propagation alone. All coefficients
are derived from the population. No sampled mark enters the solution. -/
def rttAffineGain (pi : K) : K :=
  let v := rttCenteredLogVar pi
  if AlgScalar.lt s0 v then sDiv (sMul prior.rtt.slope (rttCenteredVar pi)) v else s0

def rttIntercept (pi gain : K) : K :=
  sMul (sSub s1 (sMul gain prior.rtt.slope)) (rttScoreMean pi)

def rttAffineScore (pi rtt : K) : K :=
  let a := rttAffineGain pi
  sAdd (rttIntercept pi a) (sMul a (sSub (sLog rtt) (sLog prior.rtt.median)))

/-- Population squared error of the affine readout with the given slope
and intercept. The last term is its squared mean error. -/
def rttAffineRisk (pi gain bias : K) : K :=
  sAdd (sAdd (sMul (squared (sSub s1 (sMul gain prior.rtt.slope))) (rttCenteredVar pi))
    (sMul (squared gain) rttNoiseVar)) (squared (sSub bias (rttIntercept pi gain)))

/-- Exact excess of the sender's through-origin estimate above the
affine benchmark on propagation. This is a lower bound on its excess
over the posterior. Evaluate both contributions without cancellation. -/
def rttExcessFloor (pi : K) : K :=
  let g := (rttScoreGain : K)
  sAdd (sMul (rttCenteredLogVar pi) (squared (sSub g (rttAffineGain pi))))
    (squared (rttIntercept pi g))

/-- The affine estimate removes the mean of the absolute contrast.
Only its centered variance remains in the loss above the informed floor. -/
def rttAffineGap (pi : K) : K :=
  let a := rttAffineGain pi
  let half := sDiv (squared prior.privateNetwork) (sAdd s1 s1)
  sAdd (sMul (squared (sSub rttAverageGain a)) rttAverageLogVar)
    (sMul (squared (sSub s1 (sMul a prior.rtt.slope))) (sSub half (squared (rttScoreMean pi))))

/-- One union bound across remote speakers for the discrepancy with
the propagation posterior. The same event covers all decision times. -/
def rttAffineTail (pi paths radius : K) : K :=
  if AlgScalar.lt s0 radius then
    sMin s1 (sMul paths (sDiv (rttAffineGap pi) (squared radius)))
  else s1

end Affine

/-- Two-sided exponential bound for the correction to the linear
readout, using a nonnegative exponential tilt. -/
def rttPosteriorTail (radius tilt : K) : K :=
  let half := sDiv (sMul tilt rttPosteriorGap) (sAdd s1 s1)
  sMin s1 (sMul (sAdd s1 s1) (sExp (sMul tilt (sSub half radius))))

/-! ## A deadline evaluated on successive receipts

Keep the forecast's timing, synchronization and transition prices.
Replace its service charge at the two tested bins by the optimal
play/mute charge on the same receipts.
-/
section ReceiptWindow
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedTightWindowKernel

variable {H : Type} {R : Nat}

/-- Cache visible to a request that can still supply at least one
output. Check the same clock, timestamp fence and capture reference as
`stepAsked`. An empty result precludes service. A cached frame alone
does not guarantee a feasible speed, position or resampling window. -/
def requestCache [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K)
    (h : H) (st : AlgState H R K) (now asked lastOutput : K) : List (Nat × Nat) :=
  if AlgScalar.lt asked lastOutput && syncIsFresh cfg p.knobs h st now &&
      stepAskedFenceOk cfg p h st now && st.capRef.isSome then st.held else []

/-- The packet deadline in `physicalDelay` already reserves one output
block for the next request. Spend that reserve once when testing the
actual callback. The packet still has to meet its earlier deadline. -/
def requestFits (cfg : AlgConfig H R K) (p : DerivedParams K) (r : Fin R)
    (capture asked level : K) : Bool :=
  AlgScalar.le (physicalDelay cfg p r capture asked) (sAdd level (cfg.outBlockDur r))

/-- Miss price on the observed block deadlines. The order of closed
slots and the state immediately before the window do not affect it. -/
def receiptScan (m : K) (closed : Nat → Bool) (n : Nat) : K :=
  (List.range n).foldl (fun a i => if closed i then sAdd a m else a) s0

/-- Cost per second of unavailable source blocks after accounting for
the timing credit of the sender's price table. -/
def receiptPrice (cfg : AlgConfig H R K) (p : DerivedParams K) (target : K)
    (j : Nat) : K :=
  let level := gridPoint (max 1 p.knobs.latGrid) p.knobs.maxLat j
  sMul (forecastMissPrice cfg p) (missPriceShare cfg p target level)

/-- Change in the timer gain from replacing just the model probabilities
at the two deadlines. Preserve the reported counts and all other prices.
Each speaker contributes with its own sign before the decision is scored. -/
def deliveryShift [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K)
    (old st : AlgState H R K) (proposal : List (Fin R × K)) (late : Fin R → Nat → K) : K :=
  let total := (List.finRange R).foldl (fun acc r =>
    let stats := decisionStats p old st r
    let change := fun j =>
      let level := gridPoint (max 1 p.knobs.latGrid) p.knobs.maxLat j
      let price := sMul (priorCharge cfg p r stats) (missPriceShare cfg p st.lastTarget level)
      sMul price (sSub (late r j) (forecastLate cfg p st.edges r stats j))
    sAdd acc (sSub (change (timerBin p r st.levels)) (change (timerBin p r proposal)))) s0
  sDiv total (AlgScalar.ofNat (max 1 R))

/-- Regret of the forecast sign under the revised gain. A tie keeps
the incumbent. Only the second branch can expose a missed switch. -/
def deliveryRegret (gain shift : K) : K :=
  timerDecisionRounding gain (if AlgScalar.lt s0 gain then sNeg shift else shift)

/-- Only a forecast that supported holding contributes to this part
of the continuation comparison. -/
def missedSwitch (gain shift : K) : K :=
  if AlgScalar.lt s0 gain then s0 else deliveryRegret gain shift

/-- The bin's observed service bill less its entire predicted charge,
including both the model and the history of reported deliveries. -/
def receiptAdjustment (cfg : AlgConfig H R K) (p : DerivedParams K) (target : K)
    (j : Nat) (factor : K) (closed : Nat → Bool) (n : Nat) : K :=
  let bill := receiptScan (receiptPrice cfg p target j) closed n
  sSub (sDiv bill (AlgScalar.ofNat (max 1 n))) (sMul (forecastMissPrice cfg p) factor)

/-- Positive favors the alternative. Both commands use the actual
limiter. Equal deadline tests on a speaker cancel before reading any
future block. The mask is for evaluation only. -/
def receiptGain [DecidableEq H] [BEq K] (cfg : AlgConfig H R K) (p : DerivedParams K)
    (old st : AlgState H R K) (closed : Fin R → Nat → Nat → Bool) (n : Nat) : K :=
  let alt := timerProposal cfg p old st
  let g := timerGain cfg p old st alt
  let add := (List.finRange R).foldl (fun acc r =>
    let i := timerBin p r st.levels
    let j := timerBin p r alt
    if i == j then acc else
      let row := speakerMissFactor cfg p st.edges st.lastTarget r (decisionStats p old st r)
      let change := fun k =>
        receiptAdjustment cfg p st.lastTarget k (row.getD k s1) (closed r k) n
      sAdd acc (sSub (change i) (change j))) s0
  sAdd g (sDiv add (AlgScalar.ofNat (max 1 R)))

/-- A sender can price the two extremes of nested eligibility before
any new requests arrive. Use the issued cutoff for the lower endpoint
and the proposed cutoff for the upper. A single repeated block suffices. -/
def receiptEndpoint [DecidableEq H] [BEq K] (cfg : AlgConfig H R K) (p : DerivedParams K)
    (old st : AlgState H R K) (upper : Bool) : K :=
  let lv := if upper then timerProposal cfg p old st else st.levels
  receiptGain cfg p old st (fun r j _ => decide (j < timerBin p r lv)) 1

/-- Worst missed opportunity of keeping and of switching over a
signed interval, in that order. A zero endpoint incurs no regret. -/
def receiptRegrets (lo hi : K) : K × K :=
  (sMax s0 hi, sMax s0 (sNeg lo))

/-- Cost of choosing the forecast sign in excess of the better robust
choice. Ties in the forecast keep the issued command. -/
def receiptSignGap (x : K) (risks : K × K) : K :=
  let paid := if AlgScalar.lt s0 x then risks.2 else risks.1
  sSub paid (sMin risks.1 risks.2)

/-- Marginal service value relative to treating every block as unavailable.
Prices are per block before averaging. The three entries separate service
gained, service lost and the signed change in timing credit on shared service. -/
def receiptChanges (issued proposed : K) (blocked nextBlocked : Nat → Bool) (n : Nat) : K × K × K :=
  (receiptScan proposed (fun k => blocked k && !nextBlocked k) n,
   receiptScan issued (fun k => nextBlocked k && !blocked k) n,
   receiptScan (sSub proposed issued) (fun k => !blocked k && !nextBlocked k) n)

/-- Retain both signs before conditioning. Excess beyond this cap
remains in the comparison with the actual continuation. -/
def receiptSignal (limit gain : K) : K :=
  sMax (sNeg limit) (sMin limit gain)

/-- Largest signed receipt signal allowed by any continuation value
after the next review. When a move to the proposal is possible, the
issued side can always buy that move. When it is blocked only the
signal limit remains, unless there is no future round. -/
def reviewCeiling (v : BufferReview K) (limit now : K) : K :=
  if v.toProposal.1 then
    receiptSignal limit (sAdd now (sMul v.survive (sMax s0 v.toProposal.2)))
  else if AlgScalar.lt s0 v.survive then limit else receiptSignal limit now

/-- Apply the same accounting cap to the continuation on the frozen
forecast and to both ends of the comparison with realized receipts. -/
def reviewSignal (v : BufferReview K) (limit now : K) : K :=
  receiptSignal limit (v.gain now)

/-- Use predicted net service only when either command could win.
The bounds and the score with no usable blocks include the same
continuation. The return value is for ranking only. -/
def serviceRank (lo hi empty net : K) : K :=
  if AlgScalar.lt s0 hi then
    if AlgScalar.lt lo s0 then sAdd empty net else hi
  else s0

/-- A correction to the predicted service can only change the
decision on a round whose feasible interval crosses zero. -/
def serviceRegret (lo hi empty forecast actual : K) : K :=
  if AlgScalar.lt s0 hi && AlgScalar.lt lo s0 then
    deliveryRegret (sAdd empty forecast) (sSub actual forecast)
  else s0

end ReceiptWindow

/-- A missing frame inside the minimum forward sweep makes unbroken
playback impossible in this callback. A frame exactly at the far
lookahead boundary is still outside the open resampler window. -/
def crossesAbsent (u x : K) (la n frame : Nat) : Bool :=
  let start := sAdd x (AlgScalar.ofNat la)
  let finish := sAdd start (sMul (AlgScalar.ofNat n) (sSub s1 u))
  AlgScalar.le start (AlgScalar.ofNat frame) && AlgScalar.lt (AlgScalar.ofNat frame) finish

/-- The first absent block boundary in the minimum forward sweep.
Use the same open endpoints as the one-callback test. -/
def firstBarrier (u x : K) (la n block : Nat) (held : Nat → Bool) : Option Nat :=
  let start := sAdd x (AlgScalar.ofNat la)
  let finish := sAdd start (sMul (AlgScalar.ofNat n) (sSub s1 u))
  let lo := AlgScalar.floorNat start / block
  let hi := AlgScalar.floorNat finish / block
  (List.range' lo (hi + 1 - lo)).find? fun b =>
    crossesAbsent u x la n (b * block) && !held (b * block)

/-- Only probe the leading frame of each source block. A positive
witness is sufficient even without assuming atomic delivery. -/
def bufferBarrier (u x : K) (la n block : Nat) (held : Nat → Bool) : Bool :=
  (firstBarrier u x la n block held).isSome

open Unisono.Solutions.Adaptive.UnifiedAlgKernel in
/-- Remaining behind the first missing frame costs at least the excess
demand divided by 1+s, where s is the minimum step. Jumping over the
hole costs at least its length. Stop probing as soon as the two bounds
agree. A recovered frame ends the hole, even inside a block. -/
def bufferShortage (u x : K) (la n block : Nat) (held : Nat → Bool) : Nat :=
  if AlgScalar.le s0 u && AlgScalar.le u s1 then
    match firstBarrier u x la n block held with
    | none => 0
    | some b =>
      let edge := b * block
      let pace := sSub s1 u
      let need := sAdd (sAdd x (AlgScalar.ofNat la)) (sMul (AlgScalar.ofNat n) pace)
      let slots := ceilSlots (sDiv (sSub need (AlgScalar.ofNat edge)) (sAdd s1 pace))
      ((List.range' edge slots).takeWhile fun j => !held j).length
  else 0

/-- Extra misses beyond cumulative late slots, and the last callback
ending in play (slot, position, total lower count through that slot). -/
structure BufferScan (K : Type) where
  extra : Nat := 0
  anchor : Option (Nat × K × Nat) := none
  deriving Inhabited

/-- At a callback end keep the best prefix certificate since the anchor.
Only a new anchor commits that credit for use in a disjoint interval.
Subtract all deadlines already counted, including those inside this gap. -/
def BufferScan.step (p : BufferScan K) (u : K) (la block k late : Nat)
    (held : Nat → Bool) (out : Option K) : BufferScan K :=
  let extra := match p.anchor with
    | none => p.extra
    | some (i,x,paid) => max p.extra (paid + bufferShortage u x la (k-i) block held - late)
  ⟨extra, match out with
    | some x => some (k,x,late + extra)
    | none => p.anchor⟩

/-- A demand at the first unavailable boundary already needs one
loss. The divisor is how many frames a single loss can offset. -/
def demandCount (divisor demand : K) (ceiling : Option Nat) : Nat :=
  match ceiling with
  | none => 0
  | some n =>
    let excess := sSub demand (AlgScalar.ofNat n)
    if AlgScalar.lt excess s0 then 0
    else AlgScalar.floorNat (sDiv excess divisor) + 1

/-- A missed sample can cost up to 1+s frames of forward progress
when a restart is allowed to replay older audio. -/
def paceCount (s demand : K) (ceiling : Option Nat) : Nat :=
  demandCount (sAdd s1 s) demand ceiling

/-- The largest projected position minus s times the slot index,
including credit for distinct misses proved before each anchor.
Only the offline comparison sees physical delivery times. -/
structure PaceScan (K : Type) where
  paid : Nat
  mark : K
  deriving Inhabited

/-- The incoming mark accounts for intervals ending here. A real
play can start a new interval only after all charges for this slot.
A late slot can coincide with a shortage, so take the maximum. -/
def PaceScan.charge (p : PaceScan K) (s divisor : K) (k : Nat) (forced : Bool)
    (ceiling : Option Nat) (out : Option K) : PaceScan K :=
  let offset := sMul s (AlgScalar.ofNat k)
  let due := demandCount divisor (sAdd p.mark offset) ceiling
  let paid := max (p.paid + forced.toNat) due
  let mark := match out with
    | none => p.mark
    | some x => sMax p.mark
        (sSub (sAdd x (sMul divisor (AlgScalar.ofNat paid))) offset)
  ⟨paid,mark⟩

def PaceScan.step (p : PaceScan K) (s : K) (k : Nat) (forced : Bool)
    (ceiling : Option Nat) (out : Option K) : PaceScan K :=
  p.charge s (sAdd s1 s) k forced ceiling out

/-- Between positions advancing at least s > 0, only silent slots
can reduce the minimum distance traveled, by s frames each. A shorter
advance starts a new interval at the rendered position. Prior payments
survive, but no projection across that step can claim another slot. -/
def PaceScan.forward (p : PaceScan K) (s : K) (k : Nat) (forced : Bool)
    (ceiling : Option Nat) (prev out : Option K) : PaceScan K :=
  match prev, out with
  | some x, some y =>
    if AlgScalar.lt y (sAdd x s) then
      ⟨p.paid, sSub (sAdd y (sMul s (AlgScalar.ofNat p.paid))) (sMul s (AlgScalar.ofNat k))⟩
    else p.charge s s k forced ceiling out
  | _, _ => p.charge s s k forced ceiling out

/-- A late slot and a witnessed missing frame on a timely callback
force distinct missed outputs. Count each such miss once. -/
def bufferBill (miss : K) (late barriers : Nat) : K :=
  sAdd (sMul miss (AlgScalar.ofNat late)) (sMul miss (AlgScalar.ofNat barriers))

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

/-- The previous command informs the probability of a miss. Every
miss has the same price regardless of the previous command. -/
def CommandRisk.price (q : CommandRisk K) (m : K) (playing : Bool) : K :=
  sMul m (q.read playing)

/-- Maximum undercharge on a whole prefix, independent of the
number of runs. The error disappears in the long-run rate. -/
def commandReserve (m : K) (mass : Nat) : K :=
  sMul (AlgScalar.ofNat (mass+1)) m

/-- A slot can be muted or begin a continuous step. -/
def slotPrice (mute step : K) : K := sMax mute step

def stepPrice (rate u : K) (c : EvalWeights K) : K :=
  sMul c.roughness (sMul (sMul (speedChangeSq u) rate) (sExp maxClockLogRateK))

def outputPrice (rate u : K) (c : EvalWeights K) : K :=
  slotPrice c.missed (stepPrice rate u c)

/-- Price the cycles mute and play/play/mute. A speed change
across a mute spans at least three sample periods. Changes on three
consecutive plays are accounted for separately. -/
def runPrice (mute step : K) : K :=
  let three := sAdd (sAdd s1 s1) s1
  sMax mute (sDiv (sAdd mute (sDiv step three)) three)

/-- Spare price per covered source frame. A pair of adjacent plays can
cross two integers. For the run comparison, both a continuous loop and
the play/play/mute cycle must be able to pay for the pair. -/
def crossingCredit (byRuns : Bool) (mute step : K) : K :=
  let two := sAdd s1 s1
  let room := if byRuns then
    let three := sAdd two s1
    let a := runPrice mute step
    sMin a (sSub (sMul three a) (sAdd mute (sDiv step three)))
  else sSub (slotPrice mute step) step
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
Charge the extra frame once, on the last step of the run. The relevant
cycle means are mute, play/play/mute and continuous play. -/
def runAdvancePrice (mute step u credit : K) : K :=
  let two := sAdd s1 s1
  let three := sAdd two s1
  let restart := sAdd mute (sDiv step three)
  let interrupted := sDiv (sAdd restart (sMul (sAdd two u) credit)) three
  sMax mute (sMax interrupted (sMul (sAdd s1 u) credit))

/-- Minimize the price after the slow-clock discount. If the interrupted
cycle rises faster than the discount, stop where the constant cycles
cease to dominate. Otherwise stop where continuous play dominates. -/
def runAdvanceCredit (mute step u : K) : K :=
  let two := sAdd s1 s1
  let three := sAdd two s1
  let fixed := mute
  let restart := sAdd mute (sDiv step three)
  let loop := sDiv fixed (sAdd s1 u)
  if AlgScalar.lt (sMul three (slotDiscount s1)) (sAdd two u) then
    sMin loop (sDiv (sMax s0 (sSub (sMul three fixed) restart)) (sAdd two u))
  else
    sMax loop (sDiv restart (sAdd s1 (sMul two u)))

def OutputCharge.limit (mode : OutputCharge) (mute step u : K) : K :=
  match mode with
  | .uniform => crossingCredit false mute step
  | .restart => crossingCredit true mute step
  | .advance => runAdvanceCredit mute step u

def OutputCharge.price (mode : OutputCharge) (mute step u credit : K) : K :=
  match mode with
  | .uniform => slotPrice mute step
  | .restart => runPrice mute step
  | .advance => runAdvancePrice mute step u credit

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
  | some (i,y,_) =>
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

/-- One closed interval of candidates for an output request. The old
schedule has a strict upper cut at the switch frame. Keep the endpoint
when enclosing the past, but exclude it when guaranteeing service. -/
structure ServiceBand (K : Type) where
  left : K
  right : K
  cut : Option K

structure ServiceOffer (K : Type) where
  target : K
  bands : List (ServiceBand K)

def serviceBand (la sw : Nat) (old : Bool) (timing : K × K) (iv : Nat × Nat) :
    ServiceBand K :=
  let span := positionSpan la iv
  let right := sMin timing.2 span.2
  let cut := AlgScalar.ofNat sw
  ⟨sMax timing.1 span.1, if old then sMin right cut else right,
    if old then some cut else none⟩

/-- Invert both timing guards and intersect with the buffered intervals.
This reads no previous playout position, velocity or jump balance. -/
def serviceOffer (cfg : AlgConfig H R K) (p : DerivedParams K) (h : H)
    (st : AlgState H R K) (now : K) (r : Fin R) (orig : K) (k : Nat) : ServiceOffer K :=
  if syncIsFresh cfg p.knobs h st now && stepAskedFenceOk cfg p h st now then
    match st.capRef with
    | some (ref,read,_) =>
        let side (old : Bool) := st.held.map (serviceBand p.lookahead st.switchFrame old
          (positionBand cfg p h st r orig ref read k none old))
        ⟨stepAskedTarget cfg p h st r orig ref read k, side true ++ side false⟩
    | none => ⟨s0,[]⟩
  else ⟨s0,[]⟩

/-- The actuator interval at the current request. Consecutive samples
obey both the speed limit and the regulator's change limit. On resumption
the lower edge allows the priced lag relative to the primary attempt.
The upper edge includes the jump credit earned through this slot. -/
def motionRange (u : K) (ctrl : Playout K) (target : K) (k : Nat)
    (mem : PlayMemory K) : K × K :=
  let (i,x,v,saved) := mem
  if k == i+1 then
    let radius := sMul ctrl.gain (sAdd u u)
    let edge := fun w => sAdd (sAdd x s1) (clampSymK u w)
    (edge (sSub v radius), edge (sAdd v radius))
  else
    let lo := sAdd x (sAdd s1 u)
    let hi := sAdd x (sMul (AlgScalar.ofNat (k-i)) (sAdd s1 u))
    (sMax lo (sSub (sMin hi target) (AlgScalar.ofNat ctrl.lagFrames)),
      sMax lo (sAdd hi (jumpRoom ctrl saved (k-i))))

/-- Intersect a cache and timing band with the actuator range. An open
schedule edge remains open, even for a singleton intersection. -/
def ServiceBand.firstIn (b : ServiceBand K) (bounds : Option (K × K)) : Option K :=
  let (x,y) := match bounds with
    | none => (b.left,b.right)
    | some (l,r) => (sMax b.left l,sMin b.right r)
  if AlgScalar.le x y && b.cut.elim true (AlgScalar.lt x) then some x else none

/-- Earliest feasible source position in one pass over the held ranges.
Only the information at the receiver is needed. -/
def ServiceOffer.firstIn (o : ServiceOffer K) (u : K) (ctrl : Playout K)
    (mem : Option (PlayMemory K)) (k : Nat) : Option K :=
  let bounds := mem.map (motionRange u ctrl o.target k)
  o.bands.foldl (fun best b => match b.firstIn bounds with
    | none => best
    | some x => some (best.elim x (sMin x))) none

/-- Misses for one candidate with a supplied previous output. For the
physical score that output can differ from the previous command. -/
def slotMisses (prev : Option (Nat × K)) (k : Nat) (y : Option K) : Nat :=
  match y with
  | none => 1
  | some x => prev.elim 0 fun (i,z) => extraMissed z x (k-1-i)

/-- Compare the earliest play with silence. A tie keeps the play. -/
def serviceChoice (prev : Option (Nat × K)) (k : Nat) (first : Option K) : Option K :=
  if slotMisses prev k first ≤ 1 then first else none

/-- The first coordinate bounds x − v i from below for all feasible past
positions x at slots i. The second bounds x from above. Use the speed
ceiling for first attempts and add the available refill for retries. -/
def ServiceBand.includePast (v : K) (k : Nat) (a : Option (K × K)) (b : ServiceBand K) :
    Option (K × K) :=
  if AlgScalar.le b.left b.right then
    let y := sSub b.left (sMul v (AlgScalar.ofNat k))
    some (match a with
      | none => (y,b.right)
      | some (l,r) => (sMin l y,sMax r b.right))
  else a

def ServiceOffer.containsRange (o : ServiceOffer K) (bounds : K × K) : Bool :=
  AlgScalar.le s0 bounds.1 && o.bands.any fun b =>
    AlgScalar.le b.left bounds.1 && AlgScalar.le bounds.2 b.right &&
      b.cut.elim true (fun x => AlgScalar.lt bounds.2 x)

/-- Test every possible last position before a run of silent commands.
If the first restart falls short, the retry can use at least the refill
since that position. No credit is assumed for the saved balance. -/
def ServiceOffer.covers (o : ServiceOffer K) (fast v : K) (k : Nat)
    (past : Option (K × K)) : Bool :=
  let (lo,hi) := match past with
    | none => (o.target,o.target)
    | some (l,r) => (sMin o.target (sAdd l (sMul v (AlgScalar.ofNat k))),
        sMax o.target (sAdd r fast))
  o.containsRange (lo,hi)

/-- Enclose the regulator coordinate x + (1-g)/g · v, where v is the
offset from nominal pace. At slot k, the lower endpoint includes forward
motion at the speed ceiling through k-1. The upper endpoint bounds all
previous plays. Keep the preceding upper endpoint separately for gaps. -/
structure PaceEnvelope (K : Type) where
  past : Option (K × K) := none
  older : Option K := none
  deriving Inhabited

namespace PaceEnvelope

/-- Maximum difference between the coordinate and the source position. -/
def radius (u g : K) : K :=
  if AlgScalar.lt s0 g then sMul (sDiv (sSub s1 g) g) u else s0

/-- The unclipped feedback contracts toward the target. Allow three
radii for its lag at the maximum speed, including the previous pace.
A restart can only take its minimum forward step from an older play. -/
def predict (a : PaceEnvelope K) (u d t : K) : K × K :=
  match a.past with
  | none => (t,t)
  | some (l,h) =>
    let fast := sAdd s1 u
    let lag := sAdd d (sAdd d d)
    let adjacent := sAdd h (sSub s1 u)
    let high := a.older.elim adjacent fun x => sMax adjacent (sAdd x fast)
    (sMin (sSub t lag) (sAdd l fast), sMax (sAdd t lag) high)

/-- Every first candidate must pass the same timing, cache and
switch guards. When position has zero price, use the interval count
without this additional test. -/
def forces (a : PaceEnvelope K) (u g : K) (o : ServiceOffer K) : Bool :=
  let d := radius u g
  let b := a.predict u d o.target
  AlgScalar.lt s0 g && AlgScalar.le g s1 &&
    o.containsRange (sSub b.1 d, sAdd b.2 d)

def merge (x y : Option (K × K)) : Option (K × K) :=
  match x, y with
  | none, z | z, none => z
  | some (l,h), some (l',h') => some (sMin l l', sMax h h')

/-- A rejected target can move the retry earlier. Its upper bound
still comes from ordinary motion, the minimum restart step, the
target itself or the clamp at zero. A nonnegative position at zero
can contribute at most one velocity radius to the coordinate. -/
def advance (a : PaceEnvelope K) (u g : K) (o : ServiceOffer K) : PaceEnvelope K :=
  let d := radius u g
  let old := a.past.map fun (l,h) => (sAdd l (sAdd s1 u),h)
  let play := if o.containsRange (o.target,o.target) then some (a.predict u d o.target)
    else if a.past.isNone then none
    else (o.bands.foldl (ServiceBand.includePast s0 0) none).map fun (l,h) =>
      (sSub l d,sMin (sAdd h d) (sMax d (a.predict u d o.target).2))
  ⟨merge old play, a.past.map Prod.snd⟩

end PaceEnvelope

namespace OfferCone

/-- The fastest lower edge uses ordinary forward motion. The upper
edge must allow the regulator's slow step and a minimum restart step
spread across at least two slots. -/
def slow (u : K) : K := sMax (sSub s1 u) (sDiv (sAdd s1 u) (sAdd s1 s1))

/-- An accepted target injects a new interval in the feedback
coordinate. Otherwise a command must belong to a guard band.
An empty request introduces no constraint on later requests. -/
def source (d : K) (o : ServiceOffer K) : Option (K × K) :=
  let lag := sAdd d (sAdd d d)
  if o.containsRange (o.target,o.target) then some (sSub o.target lag,sAdd o.target lag)
  else (o.bands.foldl (ServiceBand.includePast s0 0) none).map fun (l,h) =>
    (sSub l d,sAdd h d)

/-- Before the first admissible target there cannot be a saved
command. That first command has zero pace offset. -/
def entry (started : Bool) (d : K) (o : ServiceOffer K) : Option (K × K) :=
  if started then source d o
  else if o.containsRange (o.target,o.target) then some (o.target,o.target) else none

/-- After a rejected target the old upper endpoint need only cover
a restart at the next request. The next ordinary allowance contributes
`slow`, leaving just `1+u-slow` here. -/
def rise (u : K) (o : ServiceOffer K) : K :=
  if o.containsRange (o.target,o.target) then slow u else sSub (sAdd s1 u) (slow u)

/-- Move the two extrema into the coordinates of this request before
including its own offer. No slot counter or previous command is needed. -/
def add (past : Option (K × K)) (u g : K) (o : ServiceOffer K) : Option (K × K) :=
  let old := past.map fun (l,h) => (sAdd l (sAdd s1 u),sAdd h (rise u o))
  PaceEnvelope.merge old (entry past.isSome (PaceEnvelope.radius u g) o)

/-- One current guard band must cover every earlier contribution
and the target, with room for the current velocity. -/
def forces (past : Option (K × K)) (u g : K) (o : ServiceOffer K) : Bool :=
  let d := PaceEnvelope.radius u g
  let lag := sAdd d (sAdd d d)
  let lo := sSub o.target lag
  let hi := sAdd o.target lag
  let bounds := past.elim (lo,hi) fun (l,h) =>
    (sMin lo (sAdd l (sAdd s1 u)),sMax hi (sAdd h (slow u)))
  AlgScalar.lt s0 g && AlgScalar.le g s1 &&
    o.containsRange (sSub bounds.1 d,sAdd bounds.2 d)

/-- A proof witness for the service charge. The running interval uses
the preceding window and the current prefix. The second interval starts
empty at each boundary. Both are independent of the issued commands. -/
structure Window (K : Type) where
  bounds : K × K
  recent : Option (K × K)
  deriving Inhabited

/-- Largest violation of either one-sided comparison. The two endpoints
belong to separate inequalities and can cross. -/
def excess (outer inner : K × K) : K :=
  sMax s0 (sMax (sSub outer.1 inner.1) (sSub inner.2 outer.2))

/-- Adjustment at the beginning of a scored suffix. At startup there
are no older offers and the opening adjustment is zero. -/
def opening (step : K) (b : K × K) (past : Option (K × K)) : K :=
  let v := past.elim s0 (excess b)
  if AlgScalar.lt s0 v then sAdd step v else s0

/-- Widen both transported endpoints by step frames per request. At a
boundary retain only this window, using the supplied anchor if empty.
Charge the discarded portion once, whichever endpoint lost more. -/
def Window.advance (w : Window K) (u g step : K) (o : ServiceOffer K)
    (boundary : Option K) : Window K × K :=
  let shift := fun (x : K × K) =>
    (sAdd x.1 (sSub (sAdd s1 u) step), sAdd x.2 (sAdd (rise u o) step))
  let added := source (PaceEnvelope.radius u g) o
  let recent := PaceEnvelope.merge (w.recent.map shift) added
  let old := shift w.bounds
  match boundary with
  | none => (⟨(PaceEnvelope.merge (some old) added).getD old, recent⟩, s0)
  | some x =>
    let next := recent.getD (x,x)
    (⟨next,none⟩, excess next old)

end OfferCone

/-- Lower bounds for the feedback coordinate, split by the branch of
the next call. The older bound includes unused steps at speed 1+u.
The funded position includes saved jump balance and refill through
the preceding slot. The original envelope supplies the upper bound. -/
structure RestartReach (K : Type) where
  pace : PaceEnvelope K := {}
  adjacent : Option K := none
  older : Option K := none
  funded : K
  deriving Inhabited

namespace RestartReach

def empty : RestartReach K := { funded := s0 }

/-- A lower bound can only come from a possible history. -/
def lower (a b : Option K) : Option K :=
  match a,b with
  | none,x | x,none => x
  | some x,some y => some (sMin x y)

def adjacentLow (a : RestartReach K) (u d t : K) : K :=
  let limit := sSub t (sAdd d (sAdd d d))
  a.adjacent.elim limit fun l => sMin limit (sAdd l (sAdd s1 u))

def priorLow (a : RestartReach K) (u d t : K) : K :=
  let l := a.adjacentLow u d t
  a.older.elim l fun b => sMin l (sAdd b (sAdd s1 u))

def high (a : RestartReach K) (u d t : K) : K :=
  sAdd (a.pace.predict u d t).2 d

def adjacentOK (a : RestartReach K) (u d : K) (o : ServiceOffer K) : Bool :=
  a.adjacent.isNone ||
    o.containsRange (sSub (a.adjacentLow u d o.target) d, a.high u d o.target)

def funds (a : RestartReach K) (c : Playout K) : K :=
  sAdd a.funded (sMax s0 c.jumpRefill)

/-- If the ordinary ceiling is too low, the retry can reach at least
the funded position plus two steps at the speed ceiling, up to the
target. Use the ordinary ceiling as well when it gives more. -/
def gapOK (a : RestartReach K) (u d : K) (c : Playout K) (o : ServiceOffer K) : Bool :=
  a.older.elim true fun l =>
    let ceiling := sSub (sAdd l (sAdd s1 u)) d
    let step := sAdd s1 u
    let reach := sAdd (a.funds c) (sAdd step step)
    o.containsRange (sMin o.target (sMax ceiling reach), a.high u d o.target)

def forces (a : RestartReach K) (u : K) (c : Playout K) (o : ServiceOffer K) : Bool :=
  let d := PaceEnvelope.radius u c.gain
  AlgScalar.lt s0 c.gain && AlgScalar.le c.gain s1 &&
    o.containsRange (o.target,o.target) && a.adjacentOK u d o && a.gapOK u d c o

/-- Spending a frame of balance advances the source by that frame.
Bound their sum so the same potential jump cannot drain the reserve
on every slot. Credit at least 1-u when neither branch can stay put.
A cap on the new balance requires a separate bound from the guard. -/
def nextFunded (a : RestartReach K) (u d : K) (c : Playout K) (o : ServiceOffer K)
    (guard : Option (K × K)) : K :=
  let progress := if a.adjacentOK u d o && a.gapOK u d c o then sSub s1 u else s0
  let carry := sAdd (a.funds c) progress
  match guard with
  | none => carry
  | some (l,_) =>
    let start := sAdd l (sMax s0 c.jumpCap)
    if a.adjacent.isNone && a.older.isNone then start else sMin start carry

/-- Only the retry after a gap can go below the primary lower
bound. When the target itself is unavailable, account for the
configured fallback lag and the preserved velocity. -/
def issueLow (a : RestartReach K) (u d : K) (c : Playout K) (o : ServiceOffer K) : K :=
  let ordinary := a.priorLow u d o.target
  if o.containsRange (o.target,o.target) || a.older.isNone then ordinary
  else sMin ordinary (sSub (sSub o.target (AlgScalar.ofNat c.lagFrames)) d)

/-- Intersect the guard with the lower bound on issued positions.
A withheld command can only come from a branch that was not guaranteed
to issue a play. -/
def advance (a : RestartReach K) (u : K) (c : Playout K) (o : ServiceOffer K) : RestartReach K :=
  let d := PaceEnvelope.radius u c.gain
  let possible := o.bands.foldl (ServiceBand.includePast s0 0) none
  let current := possible.map fun b => sMax (sSub b.1 d) (a.issueLow u d c o)
  let hold (ok : Bool) (x : Option K) :=
    if ok then none else x.map fun l => sAdd l (sAdd s1 u)
  let past := lower (hold (a.adjacentOK u d o) a.adjacent) (hold (a.gapOK u d c o) a.older)
  ⟨a.pace.advance u c.gain o, current, past, a.nextFunded u d c o possible⟩

/-- If the receiver has issued nothing since the start of this interval,
its saved position and jump balance are unchanged. After a gap the retry
can use every elapsed step, including the step at the start. -/
def restartRange (a : RestartReach K) (u : K) (c : Playout K) (t : K) (elapsed : Nat) : K × K :=
  match a.pace.past with
  | none => (t,t)
  | some (l,h) =>
    let d := PaceEnvelope.radius u c.gain
    let f := sAdd s1 u
    let span : K := AlgScalar.ofNat (elapsed+1)
    let base := (lower a.adjacent a.older).elim l (sMax l)
    let ceiling := sSub (sAdd base (sMul span f)) d
    let reach := sAdd a.funded (sMul span (sAdd f (sMax s0 c.jumpRefill)))
    (sMin t (sMax ceiling reach), sMax t (sAdd (sAdd h d) f))

def resolves (a : RestartReach K) (u : K) (c : Playout K) (o : ServiceOffer K) (elapsed : Nat) :
    Bool :=
  decide (0 < elapsed) && AlgScalar.lt s0 c.gain && AlgScalar.le c.gain s1 &&
    o.containsRange (a.restartRange u c o.target elapsed)

end RestartReach

/-- The snapshot is taken immediately after each certified interval.
A command guaranteed on the last slot closes the interval just once. -/
structure RestartSeries (K : Type) where
  saved : RestartReach K
  start : Nat
  count : Nat
  deriving Inhabited

namespace RestartSeries

def initial : RestartSeries K := ⟨.empty,0,0⟩

def step (a : RestartSeries K) (u : K) (c : Playout K) (o : ServiceOffer K) (k : Nat)
    (forced : Bool) (next : RestartReach K) : RestartSeries K :=
  if forced || a.saved.resolves u c o (k - a.start) then ⟨next,k+1,a.count+1⟩ else a

end RestartSeries

/-- A finite replay of the regulator's two attempts. The counter limits
how long the information injected at a reset is used. Only the proof
and the evaluator run this extra copy of the receiver bounds. -/
structure RetryWindow (K : Type) where
  left : Nat
  reach : RestartReach K

namespace RetryWindow

def initial (span : Nat) : RetryWindow K := ⟨span,.empty⟩

/-- At a boundary allow both a consecutive step and a restart, with
unknown prior velocity and no guaranteed savings in the jump account.
Widen the coordinate range by one recovery step per future claim. -/
def seed (span : Nat) (step : K) (bounds : K × K) : RetryWindow K :=
  let pad := sMul step (AlgScalar.ofNat span)
  let l := sSub bounds.1 pad
  let h := sAdd bounds.2 pad
  ⟨span,⟨⟨some (l,h),some h⟩,some l,some l,s0⟩⟩

def advance (a : RetryWindow K) (u : K) (c : Playout K) (o : ServiceOffer K)
    (span : Nat) (step : K) (bounds : K × K) (boundary : Bool) : RetryWindow K :=
  if boundary then seed span step bounds
  else ⟨a.left - 1, a.reach.advance u c o⟩

/-- When the retry window expires, use only the original interval test. -/
def candidate (a : RetryWindow K) (u : K) (c : Playout K) (o : ServiceOffer K)
    (bounds : K × K) : Bool :=
  OfferCone.forces (some bounds) u c.gain o ||
    (0 < a.left && (a.reach.pace.forces u c.gain o || a.reach.forces u c o))

/-- Unrecovered displacement from discarded history, measured in frames.
A positive value at a slot may cost that slot. -/
def remaining (step debt fee : K) : K :=
  sMax s0 (sSub (sAdd debt fee) step)

def opening (step debt : K) : K :=
  if AlgScalar.lt s0 debt then sAdd step debt else s0

/-- The full offer history supplies just the two position limits for
this additional check. Even if the trial owes an arbitrarily large
correction, a command certified by those limits remains guaranteed. -/
def confirmed (candidate fromHistory : Bool) (debt : K) : Bool :=
  fromHistory || (candidate && !(AlgScalar.lt s0 debt))

end RetryWindow

/-- The speed interval limits the next step from every preceding play.
For older positions the first restart can reach x + (k-i) (1+u).
If it cannot reach the target, the retry can only advance farther.
When the target itself passes, a retry below it is unnecessary. -/
def ServiceOffer.rangeAt (o : ServiceOffer K) (u : K) (k : Nat)
    (reach : Option (K × K)) : K × K :=
  let fast := sAdd s1 u
  match reach with
  | none => (o.target,o.target)
  | some (l,h) => (sMin o.target (sSub (sAdd l (sMul fast (AlgScalar.ofNat k))) (sAdd u u)),
      sMax o.target (sAdd h fast))

/-- When the target is accepted, intersect the guard with the range
of possible commands before saving bounds for subsequent requests. -/
def ServiceOffer.reachable (o : ServiceOffer K) (bounds : K × K) : List (ServiceBand K) :=
  if o.containsRange (o.target,o.target) then
    o.bands.map fun b => {b with left := sMax b.left bounds.1, right := sMin b.right bounds.2}
  else o.bands

/-- Keep both x − (1+u)i for the first restart and x − v i for the
refill-assisted retry. A slot admitting every first candidate earns
credit immediately. Otherwise freeze the retry bounds at the start
of the interval until at least one play can be guaranteed. -/
structure ServiceScan (K : Type) where
  seen : Option (K × K) := none
  past : Option (K × K) := none
  reach : Option (K × K) := none
  start : Nat := 0
  count : Nat := 0
  deriving Inhabited

def ServiceScan.step (a : ServiceScan K) (u refill : K) (k : Nat) (o : ServiceOffer K) :
    ServiceScan K :=
  let fast := sAdd s1 u
  let v := sAdd fast (sMax s0 refill)
  let bounds := o.rangeAt u k a.reach
  let bands := o.reachable bounds
  let seen := bands.foldl (ServiceBand.includePast v k) a.seen
  let reach := bands.foldl (ServiceBand.includePast fast k) a.reach
  if o.containsRange bounds || (a.start < k && o.covers fast v k a.past) then
    ⟨seen,seen,reach,k+1,a.count+1⟩
  else {a with seen, reach}

/-- The regulator's first attempt before checking the cache and
timing guard. Only the previous play memory and current target enter. -/
def firstSourceRequest (p : DerivedParams K) (block k : Nat) (target : K)
    (last : Option (PlayMemory K)) : Option (Nat × K) :=
  (availablePosition p.knobs.speedBound p.playout target last k (fun _ => true)).map
    (fun x => (AlgScalar.floorNat x / block, x))

/-- Would a single source block cover this attempt? Keep the actual
clock, switch and timestamp fence. The sender count checks the cache
lifetime. This test only accounts for service after the fact. -/
def serviceFromBlock (cfg : AlgConfig H R K) (p : DerivedParams K) (h : H)
    (st : AlgState H R K) (now : K) (r : Fin R) (orig : K) (k handed b : Nat)
    (x : K) : Bool :=
  b < handed && handed ≤ b + 2*p.cacheCap &&
    (serviceOffer cfg p h {st with held := [(b*cfg.capBlock,(b+1)*cfg.capBlock)]}
      now r orig k).containsRange (x,x)

open Unisono.Solutions.Adaptive.UnifiedTightWindowKernel (blockRange)

/-- Test the clock and retention rules with the entire required range.
A late slot has one owner even if several originals are absent. The
predicate on blocks is used only by the analysis. -/
def windowOwner (cfg : AlgConfig H R K) (p : DerivedParams K) (h : H)
    (st : AlgState H R K) (now : K) (r : Fin R) (orig : K) (k handed : Nat)
    (overdue : Nat → Bool) (x : K) : Option Nat :=
  let (i,j) := blockRange cfg.capBlock p.lookahead x
  let span := (i*cfg.capBlock,(j+1)*cfg.capBlock)
  if j < handed && handed ≤ i + 2*p.cacheCap &&
      (serviceOffer cfg p h {st with held := [span]} now r orig k).containsRange (x,x)
  then (List.range' i (j+1-i)).find? overdue
  else none

/-- A missing block still waiting for capture handover can already be
overdue. Only the part of the requested window at or beyond the handover
counter is eligible. Keep the timing and cache lifetime checks. -/
def pendingOwner (cfg : AlgConfig H R K) (p : DerivedParams K) (h : H)
    (st : AlgState H R K) (now : K) (r : Fin R) (orig : K) (k handed : Nat)
    (overdue : Nat → Bool) (x : K) : Option Nat :=
  let (i,j) := blockRange cfg.capBlock p.lookahead x
  let first := max i handed
  let span := (i*cfg.capBlock,(j+1)*cfg.capBlock)
  if first ≤ j && handed ≤ i + 2*p.cacheCap &&
      (serviceOffer cfg p h {st with held := [span]} now r orig k).containsRange (x,x)
  then (List.range' first (j+1-first)).find? overdue
  else none

inductive WindowClaim where
  | ready
  | missing (block : Nat)
  | outside
  deriving BEq, DecidableEq, Repr

/-- Use the local request inputs and the actual incoming regulator
memory. Check both candidates against the cache before spending any
packet allowance. A successful retry needs no allowance even if the
first candidate lacked a complete window. -/
def windowClaim (p : DerivedParams K) (target : K) (k : Nat)
    (last : Option (PlayMemory K)) (guard : K → Bool) (owner : K → Option Nat) : WindowClaim :=
  let test := availablePosition p.knobs.speedBound p.playout target last k
  if (test guard).isSome then .ready
  else match (test (fun x => (owner x).isSome)).bind owner with
    | some b => .missing b
    | none => .outside

/-- Only a request left unassigned by both receiver attempts may use
a pre-handover deadline failure. Preserve all previous block assignments. -/
def pendingClaim (p : DerivedParams K) (target : K) (k : Nat)
    (last : Option (PlayMemory K)) (claim : WindowClaim) (owner : K → Option Nat) : WindowClaim :=
  match claim with
  | .outside =>
    let test := availablePosition p.knobs.speedBound p.playout target last k
    match (test (fun x => (owner x).isSome)).bind owner with
    | some b => .missing b
    | none => .outside
  | hit => hit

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
      let g := stepAskedGuard cfg p h st r orig ref read start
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
        let g := stepAskedGuard cfg p h st r orig ref read k
        let target := stepAskedTarget cfg p h st r orig ref read k
        (playSampleStep p.knobs.speedBound p.playout g target init k).2.isSome
  else false

/-- Saving with no peer contribution. Positive values favor playback. -/
def admissionSaving (rate risk x : K) (w : EvalWeights K) : K :=
  sSub (sMul w.missed rate) (sMul x (sAdd w.latency (sMul (sMul risk w.tracking) x)))

/-- The static offset variances add for distinct remote paths before
conditioning on playback. Use the observed radius for this offer and
the common cutoff for any peer still following an older announcement.
The forecast uses only the supplied scale. -/
def overlapPrice (R : Nat) (risk limit x : K) (w : EvalWeights K) : K :=
  sMul (peerPrice R w) (sMul risk (sAdd (squared x) (squared limit)))

/-- Largest pair price allowed by the two mean-square budgets when
conditioning can couple the errors. Used only to audit the decision. -/
def dependentOverlapPrice (R : Nat) (risk limit x : K) (w : EvalWeights K) : K :=
  sMul (peerPrice R w) (sMul risk (squared (sAdd x limit)))

def admissionMargin (R : Nat) (rate risk limit x : K) (w : EvalWeights K) : K :=
  sSub (admissionSaving rate risk x w) (sDiv (overlapPrice R risk limit x w) (sAdd s1 s1))

/-- Largest signed saving from reversing the bit over the pair price
interval. At a negative value all proxy prices favor keeping the bit. -/
def admissionSwitchUpper (R : Nat) (ready : Bool) (rate risk limit x : K) (w : EvalWeights K) : K :=
  let hi := admissionSaving rate risk x w
  if ready then sSub (overlapPrice R risk limit x w) hi else hi

/-- Worst regret of the same bit over the wider interval. Only the
full-overlap endpoint moves, so a decline retains its original price. -/
def dependentRegret (R : Nat) (ready : Bool) (rate risk limit x : K) (w : EvalWeights K) : K :=
  let hi := admissionSaving rate risk x w
  sMax s0 (if ready then sSub (dependentOverlapPrice R risk limit x w) hi else hi)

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

/-- Select the strictly positive maximum. Keep the first representative
on ties, including distinct speakers at the same host. -/
def bestRecovery (value : Fin R → K) : List (Fin R) → Option (Fin R) × K
  | [] => (none, s0)
  | r :: rs =>
    let best := bestRecovery value rs
    let v := value r
    if AlgScalar.lt s0 v && AlgScalar.le best.2 v then (some r,v) else best

/-- A local speaker, missing probe, expired offer or regular acceptance
prevents the sender from forecasting no simultaneous playback. -/
def allDeclined (cfg : AlgConfig H R K) (p : DerivedParams K) (st : AlgState H R K)
    (now : K) : Bool :=
  (List.finRange R).all fun r =>
    decide (cfg.host r ≠ cfg.sender) &&
      (admissionOffer p st (cfg.host r) now).any fun u => !u.1

/-- Worst expected latency and tracking price around the announced delay
when the timing error has second moment at most `risk * x²`. The slope
is shared by the two costs, including when tracking favors more delay. -/
def recoveryTiming (w : EvalWeights K) (risk x target delay : K) : K :=
  let delta := sSub delay target
  let slope := sAdd w.latency (sMul (sAdd w.tracking w.tracking) delta)
  let energy := sMul risk (squared x)
  sAdd (sAdd (sMul w.latency delay) (sMul w.tracking (squared delta)))
    (sAdd (sMul (AlgScalar.abs slope) (AlgScalar.sqrt energy)) (sMul w.tracking energy))

/-- Budget half the measured round trip plus extrapolation (the offer
radius) on top of the existing startup allowance for this device. This
is a forecast of availability, not a deadline guarantee. -/
def recoveryLead (cfg : AlgConfig H R K) (p : DerivedParams K) (r : Fin R) : K :=
  let dep : EvalDep K :=
    { rate := cfg.rate, capBlock := cfg.capBlock, outBlock := cfg.outBlock r
      capBuffer := cfg.capBuffer, speakerLead := cfg.speakerLead r, lookahead := p.lookahead }
  sMax s0 (startupDelay dep p.knobs false s0)

/-- On a decline the announced delay must cover the cutoff and device
lead to earn any credit. Evaluating the timing cost at either extreme
of the forecast error also charges at least the larger of the extra
latency at the positive extreme and the mean quadratic cost. -/
def recoveryCreditCap (cfg : AlgConfig H R K) (p : DerivedParams K) (r : Fin R) : K :=
  let energy := sMul p.knobs.syncRisk (squared p.syncBudget)
  let base := sMul p.weights.latency (sAdd p.syncBudget (recoveryLead cfg p r))
  let extra := sMax (sMul p.weights.latency (AlgScalar.sqrt energy))
    (sMul p.weights.tracking energy)
  sMax s0 (sSub (forecastMissPrice cfg p) (sAdd base extra))

def recoveryHostCap (cfg : AlgConfig H R K) (p : DerivedParams K) (r : Fin R) : K :=
  (cfg.speakersOn (cfg.host r)).foldr (fun j rest =>
    sAdd (recoveryCreditCap cfg p j) rest) s0

/-- A host has a single ready bit. Keep the signed value of each
speaker forecast to play, even when its timing price exceeds silence. -/
def recoveryQuote (cfg : AlgConfig H R K) (p : DerivedParams K) (st : AlgState H R K)
    (x : K) (rs : List (Fin R)) : K :=
  rs.foldr (fun j rest =>
    let delay := assocGet st.levels j s0
    if AlgScalar.le (sAdd x (recoveryLead cfg p j)) delay then
      sAdd (sSub (forecastMissPrice cfg p)
        (recoveryTiming p.weights p.knobs.syncRisk x st.lastTarget delay)) rest
    else rest) s0

/-- Only scheduled audio headers can change. The quote prices the
announced delays on this host. Actual delivery, clock bias beyond the
budget, synchronization, speed changes and skips enter the continuation. -/
def recoveryValue (cfg : AlgConfig H R K) (p : DerivedParams K) (st : AlgState H R K)
    (now : K) (a : AlgAction H R K) (r : Fin R) : K :=
  let dst := cfg.host r
  let available := a.sends.any fun (h,msg,_) => decide (h = dst) && (msg matches .audio ..)
  if available then
    (admissionOffer p st dst now).elim s0 fun u =>
      recoveryQuote cfg p st u.2 (cfg.speakersOn dst)
  else s0

/-- Compare holding with releasing a single destination. Only the
sender's current estimates, schedule and gated packet batch are used. -/
def recoveryChoice (cfg : AlgConfig H R K) (p : DerivedParams K) (st : AlgState H R K)
    (now : K) (a : AlgAction H R K) : Option (Fin R) × K :=
  if allDeclined cfg p st now then
    bestRecovery (recoveryValue cfg p st now a) (List.finRange R)
  else (none, s0)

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

/-- The endpoint value and the orthogonal remainder of the private
contrast are independent standard normals. At standardized delay x
the first endpoint is larger if the remainder is below this slope
times x. Shared route variation remains in the midpoint variance. -/
def orderSlope : K :=
  sDiv rttPrivateLoad (AlgScalar.sqrt (sMul (sAdd s1 s1) midpointRttLogVariance))

/-- Integrate the chance that one endpoint clears z and wins the
comparison. Each strip spends only the increase in the lower CDF
of the independent coordinate. The grid refines with CDF precision. -/
def orderStrips (pi z slope : K) (pairs : Nat) : Nat → K × K
  | 0 => (s0, s0)
  | n+1 =>
    let (prev, mass) := orderStrips pi z slope pairs n
    let x := sAdd z (sDiv (AlgScalar.ofNat n) (AlgScalar.sqrt (AlgScalar.ofNat (pairs+1))))
    let hi := sMax prev (endpointTailLower pi (sNeg (sMul slope x)) pairs)
    (hi, sAdd mass (sMul (sSub hi prev) (endpointTailLower pi x pairs)))

/-- Lower probability that the round trip exceeds a positive threshold.
For increasing delay either endpoint can win, with disjoint strict
comparisons. For decreasing delay both endpoints must be long. -/
def longRttMass (pi threshold : K) (pairs : Nat) : K :=
  let z := rttZ threshold
  let tail := endpointTailLower pi z pairs
  if AlgScalar.lt s0 (rttPrivateLoad : K) then
    let side := (orderStrips pi z orderSlope pairs (pairs+1)).2
    sMax tail (sAdd side side)
  else if AlgScalar.le s0 (rttPrivateLoad : K) then tail else sMul tail tail

/-- A lower bound on E[min(b, RTT)]. Paths above the cap still contribute b. -/
def clippedRttMeanLower (pi b : K) (pairs : Nat) : K :=
  if AlgScalar.le b s0 then s0 else
    sAdd (admittedRttMeanLower pi b pairs) (sMul b (longRttMass pi b pairs))

/-- Lower and upper bounds on E[exp(-x |G|)] for x ≥ 0 and standard normal G.
In the outer tails cancel the exponentials in the Komatsu bounds before
evaluation. This also avoids subtracting a CDF close to one. -/
def foldedLaplace (pi x : K) (pairs : Nat) : K × K :=
  let two := sAdd s1 s1
  let xx := square x
  if AlgScalar.le xx two then
    let scale := sMul two (sExp (sDiv xx two))
    (sMul scale (sMax s0 (sSub s1 (centralCdfUpper pi x pairs))),
     sMul scale (centralCdfUpper pi (sNeg x) pairs))
  else
    let num := sMul two (AlgScalar.sqrt (sDiv two pi))
    let ratio := fun c => sDiv num (sAdd x (AlgScalar.sqrt (sAdd xx c)))
    (ratio (square two), ratio two)

/-- Lower bound on the expected smaller directional fraction. With
q = exp(-a |G| / 2), the fraction is at least q² / (1 + q²).
Cauchy gives (E q)² / (1 + E q²). Retain the RMS bound as well. -/
def splitShareLower (pi a : K) (pairs : Nat) : K :=
  let two := sAdd s1 s1
  let first := (foldedLaplace pi (sDiv a two) pairs).1
  let second := (foldedLaplace pi a pairs).2
  let rms := sMax s0 (sSub (sDiv s1 two) (AlgScalar.sqrt (splitMomentCap a)))
  sMax rms (sDiv (square first) (sAdd s1 second))

/-- Mean smaller one-way propagation, clipped at the available room.
The smaller share is at most half, so the RTT can be capped at twice the room. -/
def propagationMeanLower (pi room : K) (pairs : Nat) : K :=
  let share := splitShareLower pi prior.splitCap pairs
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

/-- Fraction of the squared saving for the shorter direction. This
uses the independent Gaussian envelope of the directional split. -/
def clockShare (pi : K) (pairs : Nat) : K :=
  let x := sMul (sExp (sSub s0 maxClockLogRateK)) (splitShareLower pi prior.splitCap pairs)
  sAdd x x

/-- Integrate the quadratic saving for half the base RTT, clipped
where the skip reserve starts. The tail pays the same capped saving. -/
def clockMomentSaving (pi fixed reserve : K) (pairs : Nat) : K :=
  let room := sSub fixed reserve
  if AlgScalar.lt s0 room then
    let b := sAdd room room
    let first := admittedRttMeanLower pi b pairs
    let second := truncatedRttSqUpper pi b pairs
    let half := sAdd s1 s1
    let main := sSub (sMul fixed first) (sDiv second (sMul half half))
    let cap := sMul room (sAdd fixed reserve)
    sMax s0 (sAdd main (sMul cap (longRttMass pi b pairs)))
  else s0

/-- Paths excluded by propagation never contribute a played frame.
Only reclaim the fraction left over after the directional deduction.
The reserve for unplayed frames is untouched. -/
def excludedClockSaving (pi fixed reserve gate : K) (pairs : Nat) : K :=
  let cap := sMul (sSub fixed reserve) (sAdd fixed reserve)
  sMul (sMul (sSub s1 (clockShare pi pairs)) cap) (longRttMass pi gate pairs)

def gatedClockSaving (pi fixed reserve gate : K) (pairs : Nat) : K :=
  let grid := clockSaving fixed reserve pairs (fun cap => propagationMeanLower pi cap pairs)
  let moments := sMul (clockShare pi pairs) (clockMomentSaving pi fixed reserve pairs)
  sAdd (sMax grid moments) (excludedClockSaving pi fixed reserve gate pairs)

def fixedClockRms (pi fixed reserve gate : K) (pairs : Nat) : K :=
  let saved := gatedClockSaving pi fixed reserve gate pairs
  AlgScalar.sqrt (sMax (square reserve) (sSub (square fixed) saved))

/-- RMS excess over the guard, after converting the sender clock
to physical time. Include both device timestamps in the estimate. -/
def lateRms (cfg : AlgConfig H R K) (p : DerivedParams K) (c : EvalWeights K)
    (pi : K) (pairs : Nat) (r : Fin R) : K :=
  let t := clockTerms cfg p r
  let fixed := sAdd t.network t.slope
  let gate := baseRttCeiling p.syncBudget p.knobs.maxReplyLag
  let rms := fixedClockRms pi fixed (clockReserve fixed cfg.rate c) gate pairs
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

/-- Forward skips per output slot over a long run. The finite initial
reserve vanishes. A full capture stream gives an independent ceiling. -/
def jumpShare (p : DerivedParams K) : K :=
  sMin s1 (sAdd p.knobs.speedBound (sMax s0 p.playout.jumpRefill))

/-- The budget for skipped source frames on a prefix with K output
slots and M misses (silent slots plus skips). A positive integer skip
can absorb one application of the speed allowance. No count of gaps
or run boundaries enters this test. -/
def skipLimit (u cap refill slots missed : K) : K :=
  sAdd (sAdd (sMax s0 cap) (sMul (sMax s0 refill) slots)) (sMul u (sMin slots missed))

/-- Solve the skip limit for skips alone, using missed = silent + skipped.
The first coefficient multiplies the silence cost of all device slots.
The second is the additional skip cost per silent slot. Require u < 1. -/
def refillTerms (u refill m : K) : K × K :=
  let left := sSub s1 u
  (sDiv (sMax s0 refill) left, sDiv (sMul m u) left)

/-- Multiplier on the jump balance after b of each extra skip has
been paid by unused frame timing. -/
def skipMultiplier (u b : K) : K := sDiv (sSub s1 b) (sSub s1 u)

/-- A play reduces the allowance for skips. Reuse that reduction for
crossings. Where possible, solve q+b=room and (1+u)q=1+u(1-b)/(1-u).
Clamp b to both available budgets, then enforce both limits on q. -/
def skipShares (u room : K) : K × K :=
  let d := sMul (sSub s1 u) (sAdd s1 u)
  let cut := if AlgScalar.lt u d then sDiv (sSub (sMul room d) s1) (sSub d u) else s0
  let b := sMin (sMin s1 room) (sMax s0 cut)
  let q := sDiv (sAdd s1 (sMul u (skipMultiplier u b))) (sAdd s1 u)
  (sMin q (sSub room b), b)

/-- Bound the squared speed derivative across all consecutive measured
speeds, including gaps. The receiver preserves its pace between runs.
The clock term uses the total advancement on both timelines. -/
def carriedRoughRate (cfg : AlgConfig H R K) (p : DerivedParams K) : K :=
  let u := p.knobs.speedBound
  let delta := sMin (sAdd u u) (sMul p.playout.gain (sAdd u u))
  let stretch (n : Nat) := sExp (sMul (AlgScalar.ofNat n) maxClockLogRateK)
  let pace := sMul (sMul cfg.rate (stretch 5)) (square delta)
  -- Bound the change in clock ratio using its local log-rate range.
  -- Two for the range and two for the difference of squares.
  let width := AlgScalar.sqrt (speedChangeSq u)
  let drift := sMul (sMul (sMul (AlgScalar.ofNat 4) width) (sAdd s1 u)) (stretch 4)
  -- One capture span plus four output spans cover interpolation.
  sMul (sAdd pace (sMul (sMul (AlgScalar.ofNat 5) drift) (AlgScalar.sqrt wanderPairSq)))
    (sMul cfg.rate (sExp maxClockLogRateK))

def muteAndRoughnessRate (rate u : K) (c : EvalWeights K) : K :=
  sMul (sMul rate (sExp maxClockLogRateK))
    (runPrice c.missed (stepPrice rate u c))

def controllerOutputRate (cfg : AlgConfig H R K) (p : DerivedParams K) (c : EvalWeights K) : K :=
  let u := p.knobs.speedBound
  sMin (outputRate cfg.rate u c)
    (sAdd (muteAndRoughnessRate cfg.rate u c) (sMul c.roughness (smoothRoughRate cfg p)))

/-- Largest non-sync price at the comparison deadline over all miss
forecasts. Even a forecast of certain loss keeps the early tracking
charge. Moving the deadline and the sync anchor down together lets
each speaker use this bound separately. -/
def deadlineCeiling (cfg : AlgConfig H R K) (p : DerivedParams K) (target level : K) : K :=
  let w := p.weights
  let timing := sAdd (sMul w.latency level) (sMul w.tracking (square (sSub level target)))
  let early := sMul w.tracking (square (sMax s0 (sSub target level)))
  sMax timing (sAdd (forecastMissPrice cfg p) early)

/-- With no tracking charge, each proposed delay must fit one
speaker's miss budget. Round that budget down on the actual grid
before propagating it through holds and fractional descents.
With tracking the target can be unbounded across decisions. -/
def commandLimit (cfg : AlgConfig H R K) (p : DerivedParams K) : K :=
  let w := p.weights
  if AlgScalar.lt s0 w.latency && AlgScalar.le w.tracking s0 then
    gridSnap p (sMin p.knobs.maxLat (sDiv (forecastMissPrice cfg p) w.latency))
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
silence price. -/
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

/-- Convert a command's distance from a common sender-clock reading
to true time. Only that distance and the receiver guard need stretching.
Interpolation costs at most one output period. -/
def commandEnvelope (cfg : AlgConfig H R K) (p : DerivedParams K) (distance : K) : K :=
  let stretch := sExp maxClockLogRateK
  let gate := sMul p.knobs.lqrGateFrac p.syncErrGate
  sAdd (sMul stretch (sAdd distance gate)) (sDiv stretch cfg.rate)

/-- Center the commands before converting time. A common delay can be
large even when the commands agree exactly. -/
def coordinatedRadius (cfg : AlgConfig H R K) (p : DerivedParams K) : K :=
  commandEnvelope cfg p (commandRadius cfg p)

/-- After startup both the absolute receiver guard and the actual
command constrain delay. The finite startup prefix is charged separately. -/
def latencySeconds (cfg : AlgConfig H R K) (p : DerivedParams K) : K :=
  sMin (guardSeconds p) (commandEnvelope cfg p (commandLimit cfg p))

/-- The whole group can also use the interval from one sample before
capture through the absolute delay limit. -/
def syncRadius (cfg : AlgConfig H R K) (p : DerivedParams K) : K :=
  let span := sAdd (latencySeconds cfg p) (sDiv (sExp maxClockLogRateK) cfg.rate)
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

/-- Split the allowance on each uncovered frame, in units of a miss.
The first share pays for crossings at speed 1+u. The second absorbs
actual skipped frames. Spend on the larger rate reduction first. -/
def splitUnplayed (u jumps room : K) : K × K :=
  let cap := sDiv s1 (sAdd s1 u)
  if AlgScalar.le jumps (slotDiscount s1) then
    let q := sMin cap room
    (q, sMin s1 (sSub room q))
  else
    let b := sMin s1 room
    (sMin cap (sSub room b), b)

/-- Minimum unused timing price across speakers. Two miss prices
already cover both shares, even at zero speed deviation. -/
def unplayedRoom (cfg : AlgConfig H R K) (p : DerivedParams K) (c : EvalWeights K) : K :=
  let full := playbackRateCap c.missed cfg.rate
  if AlgScalar.lt s0 full then
    let least := (List.finRange R).foldr (fun i x => sMin (timingBase cfg p c i) x)
      (sAdd full full)
    sDiv (sMax s0 least) full
  else s0

def unplayedShares (cfg : AlgConfig H R K) (p : DerivedParams K) (c : EvalWeights K) : K × K :=
  splitUnplayed p.knobs.speedBound (jumpShare p) (unplayedRoom cfg p c)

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
  sMin (mode.limit c.missed j p.knobs.speedBound) (skipRoom cfg p c)

def creditedSlot (cfg : AlgConfig H R K) (p : DerivedParams K) (c : EvalWeights K)
    (mode : OutputCharge) : K :=
  let u := p.knobs.speedBound
  let credit := deliveryCredit cfg p c mode
  sSub (mode.price c.missed (stepPrice cfg.rate u c) u credit)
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

/-- Squared error per change of the requested play/mute bit.
Valid even at zero history mass. -/
def commandScoreFactor (mass : Nat) : K :=
  sDiv (AlgScalar.ofNat (2 * (mass + 1))) (AlgScalar.ofNat (2 * mass + 1))

end Timing

/-- The one-time charge is divided by the scoring horizon. The input
`early` is the upper endpoint of `preCaptureBounds` in samples. -/
def overflowBoundary (rate u drain : K) (c : EvalWeights K) (z early : K) : K :=
  let startup := sMul (outputPrice rate u c) early
  sAdd (sAdd startup (prefixPrice rate u drain c z))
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

/-- Each missed sample can remove two adjacent steps and the final
fractional frame. Cap the price of an omitted crossing accordingly. -/
def captureCap (u : K) (c : EvalWeights K) : K :=
  sDiv c.missed (crossingLoss (sSub s1 u))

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

/-- Every retained block in this prefix has been handed over by time t,
even on the slowest source clock. Leave a whole capture buffer at the end. -/
def supplyPrefix (rate t : K) (block buffer : Nat) : Nat :=
  let perBlock := sDiv (sDiv rate (sExp maxClockLogRateK)) (AlgScalar.ofNat block)
  AlgScalar.floorNat (sMul perBlock t) - buffer

/-- Total all speakers on one path before taking the positive part.
Use output slots to price missed commands, or source frames to bound
the shortfall in play credit. Each late original contributes its own
frame count once. This comparison does not change any playback. -/
def deadlineDeficit (target issued opened late : Nat) : Nat :=
  target - (issued + opened + late)

/-- Analysis deadline from the final capture sample. Allow one minimum
block interval for the capture callback and τ seconds for transit.
The receiver never sees this true time. -/
def supplyDeadline (rate : K) (block : Nat) (stamp τ : K) : K :=
  let gap := sMul (sExp (sNeg maxClockLogRateK)) (sDiv (AlgScalar.ofNat block) rate)
  sAdd (sAdd stamp gap) τ

namespace RequestBuffer
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
variable {H : Type} {R : Nat}

/-- A block of the fastest source spans this many whole slots of
the slowest speaker. The two clock factors are independent limits. -/
def quota (rate : K) (block : Nat) : Nat :=
  min block (AlgScalar.floorNat (sDiv (sMul (supplyDeadline rate block s0 s0) rate)
    (sExp maxClockLogRateK)))

def fraction (rate : K) (block : Nat) : K :=
  sDiv (AlgScalar.ofNat (quota rate block)) (AlgScalar.ofNat block)

/-- This speaker supplied at most one quota per credited block. Also
counting its commands, late frames and unused slots gives a second
bound on the same demand. Use the smaller before averaging speakers. -/
def demand (quota blocks issued late idle : Nat) : Nat :=
  min (blocks * quota) (issued + late + idle)

/-- For routes fully paid by delivery, keep the capped demand together
with its wire credit. Elsewhere split stale slots off for the probe proof. -/
def afterProbes (covered : Bool) (quota blocks issued late idle stale : Nat) : Nat :=
  demand quota blocks issued late (if covered then idle + stale else idle)

/-- Distinct source frames reached by continuous playback imply this
many commands, up to a horizon boundary independent of duration. -/
def crossingSlots (u : K) (heard : Nat) : K :=
  sDiv (AlgScalar.ofNat heard) (sAdd s1 u)

/-- A forced slot already uses the capped demand. Interval counts and
first crossings prove service against the whole quota. Return the
omitted quota before comparing these overlapping certificates. -/
def matchedSlots (u : K) (heard forced intervals quota blocks capped : Nat) : K :=
  sMax (AlgScalar.ofNat forced)
    (sSub (sMax (AlgScalar.ofNat intervals) (crossingSlots u heard))
      (AlgScalar.ofNat (blocks * quota - capped)))

/-- Shift the capture boundary by enough time for delivery and the
earliest request for any sample in the speaker block. Analysis only. -/
def lag (cfg : AlgConfig H R K) (r : Fin R) (τ : K) : K :=
  sAdd (supplyDeadline cfg.rate cfg.capBlock s0 τ)
    (sMul (sExp maxClockLogRateK) (sAdd (cfg.speakerLead r) (cfg.outBlockDur r)))

/-- Receiver-clock age at the last request of an interval, using a
ready original from `back` blocks earlier. The update period is in
sender seconds. A rejected refresh leaves a newer timestamp in place. -/
def syncAge (cfg : AlgConfig H R K) (p : DerivedParams K) (r : Fin R) (τ : K) (back : Nat) : K :=
  let stretch := sExp maxClockLogRateK
  let span := sDiv (AlgScalar.ofNat ((back+1)*cfg.capBlock+1)) cfg.rate
  sMul stretch (sAdd (lag cfg r τ) (sMul stretch (sAdd span p.knobs.syncUpdatePeriod)))

/-- Only the first quota of slots in a timely interval needs a
playback charge. Later slots do not finance the guaranteed rate. -/
def inQuota (rate : K) (block start k : Nat) : Bool :=
  decide (k < start + quota rate block)

/-- One block to reach the next capture boundary and one for the
length of the output interval. The rest is guaranteed retention. -/
def retention (cfg : AlgConfig H R K) (p : DerivedParams K) : K :=
  sMul (AlgScalar.ofNat (2*p.cacheCap - 2)) (supplyDeadline cfg.rate cfg.capBlock s0 s0)

def fits (cfg : AlgConfig H R K) (p : DerivedParams K) (r : Fin R) (τ : K) : Bool :=
  decide (2*p.lookahead ≤ cfg.capBlock+1) && AlgScalar.le (lag cfg r τ) (retention cfg p)

end RequestBuffer

/-- A retained original reaches the application by the deadline.
The reception time includes any receiver pause. Repairs can only
bring the first authorization forward. -/
def directBy (kept : Bool) (handed deadline : K) (arrival : Option K) : Bool :=
  kept && AlgScalar.le handed deadline && arrival.any (fun t => AlgScalar.le t deadline)

/-- Capped proposals per source block. Visible and mature proposals may
be the same slots. If a late original falls outside the physical charges,
only proposals with a block already authorized at the request count. -/
def requestClaims (quietLate : Bool) (mature visible : Nat) : Nat :=
  if quietLate then visible else max mature visible

/-- If the signed split innovation is at most z ≥ 0, even the largest
allowed spread fits a forward budget τ up to this round trip. -/
def splitRttLimit (τ z : K) : K :=
  sMul τ (sAdd s1 (sExp (sNeg (sMul prior.splitCap z))))

/-- Upper probability that forward propagation alone exceeds τ.
Integrate the split innovation first. For round trips up to τ, the
intermediate cutoff and 2τ the respective charges are zero, a Gaussian
tail and one half. Beyond 2τ allow the whole mass. The cutoff z and
the CDF precision only affect this bound. -/
def forwardTailUpper (pi τ z : K) (pairs : Nat) : K :=
  let half := sDiv s1 (sAdd s1 s1)
  let q := sMin half (centralCdfUpper pi (sNeg z) pairs)
  let tail := fun a => forcedMuteProbUpper pi a pairs
  sAdd (sAdd (sMul q (tail τ))
    (sMul (sSub half q) (tail (splitRttLimit τ z)))) (sMul half (tail (sAdd τ τ)))

/-- A queue sampled once per capture block. A fixed offset from the
capture stamp pays once per jump. A clipped callback may move across a
new jump in its block, so it pays for that possibility separately. -/
def sampledQueueRate (rate : K) (block : Nat) (work jumps : K) (clipped : Bool) : K :=
  let two := sAdd s1 s1
  let n := AlgScalar.ofNat block
  let gap := sMul (sExp (sNeg maxClockLogRateK)) (sDiv n rate)
  let scale := sMul n (sExp (sMul two maxClockLogRateK))
  sMul scale (sAdd (sDiv work gap) (if clipped then sMul two jumps else jumps))

/-- Per speaker, in frames per second. Capture FIFO spill, sender
pause at the clipped callback and receiver pause at the cutoff. -/
def supplyHostRates (rate : K) (block : Nat) : K × K × K :=
  let os : K × K := hostPauseMoments
  let host := sampledQueueRate rate block (sMul queueModulationRatio os.1) (sMul queueModulationRatio os.2)
  ((disruptionRates rate block).2.2, host true, host false)

/-- A remote's queue allowance already covers capture FIFO spill and
sender pauses. Sample the destination once at the actual cutoff. -/
def supplyQueueRate (rate : K) (block : Nat) (sameHost : Bool) : K :=
  let (fifo,sender,receiver) := supplyHostRates rate block
  let (work,jumps,spill) := disruptionRates rate block
  let capture := if sameHost then sAdd fifo sender else sAdd (sAdd work jumps) spill
  sAdd capture receiver

/-- MAC head-of-line stalls have one duration law, no GP multiplier,
and a load driven by the larger endpoint score. The two equal phase
intensities sum to load divided by mean duration. -/
def stallMoments : K × K :=
  let l := prior.stallLoad
  let d := prior.stallDuration
  let two := sAdd s1 s1
  let scale := sMul prior.stallCap two
  let base := sAdd l.intercept (sDiv (responseVariance l.slope networkVariance l.sd) two)
  (sMul scale (sExp base),
   sMul (sMul scale (sDiv s1 d.median)) (sExp (sAdd base (sDiv (squared d.logSd) two))))

/-- Maximum remote block capacity exposed to a MAC stall at a clipped
callback, in frames per second. This is a subset of the delay debit. -/
def stallRate (rate : K) (block : Nat) : K :=
  let (work,jumps) : K × K := stallMoments
  sampledQueueRate rate block work jumps true

namespace Transit

/-- Probability thresholds for consecutive failed attempts, and an
upper bound for expected retry backoff in slots. A retransmission sets
the backoff to 2^n, so pay only the increment over the previous one. -/
def retrySeriesBy (cap : K) (weight : Nat → K → K) : Nat → K × K
  | 0 => (s1,s0)
  | n+1 =>
    let (u,paid) := retrySeriesBy cap weight n
    let v := sMul u cap
    (v,sAdd paid (sMul (AlgScalar.ofNat (2^(n-1))) (weight (n+1) v)))

def retryMean (cap : K) := retrySeriesBy cap (fun _ v => v)

/-- Maximum of sigmoid(x)^n exp(−x/2) for the nth failure, n ≥ 1.
In terms of the failure probability t, its square is t^(2n−1) (1−t).
The maximum occurs at t = (2n−1)/(2n). -/
def retryWeight (n : Nat) : K :=
  let m := 2*n - 1
  let d := AlgScalar.ofNat (m+1)
  let t := sDiv (AlgScalar.ofNat m) d
  AlgScalar.sqrt (sDiv (Nat.repeat (sMul t) m s1) d)

/-- The second component multiplies exp(x/2) in the mean backoff. -/
def retryFactor (cap : K) :=
  retrySeriesBy cap (fun n v => sMul v (retryWeight n))

/-- Under a tilt by exp(α X), the private score difference in units of
its standard deviation shifts by α times the private loading over √2.
Sum the two possibilities for the host attaining the maximum. -/
def orderFactor (pi α : K) (pairs : Nat) : K :=
  let two := sAdd s1 s1
  let z := sDiv (sMul α prior.privateNetwork) (AlgScalar.sqrt two)
  sMul two (sMin s1 (centralCdfUpper pi z pairs))

/-- With increasing RTT the cutoff disfavors the larger host. When
RTT decreases, keep both marginal bounds without an order discount. -/
def cutFactor (pi α : K) (pairs : Nat) : K :=
  if AlgScalar.le s0 prior.rtt.slope then orderFactor pi α pairs else sAdd s1 s1

/-- Once the ordering is fixed, the private score difference in standard
deviations adds a nonnegative amount to the midpoint log round trip.
Here t is the remaining log allowance at equality after the tilt. -/
def midpointPass (pi t distance : K) (pairs : Nat) : K :=
  let extra := sMul firstOrderZ distance
  centralCdfUpper pi (sDiv (sSub t extra) (AlgScalar.sqrt midpointRttLogVariance)) pairs

/-- On the side D ≥ z, integrate the decreasing midpoint pass probability.
Each drop in its upper bound is saved on the tail beyond that step.
Use a lower bound on tail mass so overlapping tails are safe. -/
def contrastSum (pi t z : K) (pairs : Nat) : Nat → K × K
  | 0 => (midpointPass pi t s0 pairs, s0)
  | i+1 =>
    let (cap, saved) := contrastSum pi t z pairs i
    let distance := sDiv (AlgScalar.ofNat (i+1)) (AlgScalar.sqrt (AlgScalar.ofNat (max 1 pairs)))
    let next := sMin cap (midpointPass pi t distance pairs)
    let tail := sMax s0 (sSub s1 (centralCdfUpper pi (sAdd z distance) pairs))
    (next, sAdd saved (sMul (sSub cap next) tail))

def stepPass (pi t z : K) (pairs : Nat) : K :=
  let mass := sMin s1 (centralCdfUpper pi (sNeg z) pairs)
  let base := sMul (midpointPass pi t s0 pairs) mass
  sMax s0 (sSub base (contrastSum pi t z pairs (2*pairs)).2)

/-- Mean of (d² + t²)/2 over the triangle above the lower endpoint.
The abscissa of the higher endpoint and the lower ordinate each occur
at two vertices. The denominator is twice the simplex moment factor. -/
def triangleExponent (l u x y : K) : K :=
  let two := sAdd s1 s1
  let peak := if AlgScalar.le x y then u else l
  let horizontal := sAdd (squared (sAdd l u)) (sMul two (squared peak))
  let vertical := sAdd (squared (sAdd x y)) (sMul two (squared (sMin x y)))
  sDiv (sAdd horizontal vertical) (AlgScalar.ofNat 12)

/-- Subtracting CDF values on neighboring edges magnifies the error
of tail bounds. Up to x² ≤ pairs, also use the integrated Taylor
series. Bracket the Float result by the two Gaussian ratio bounds. -/
def stripCdfUpper (pi x : K) (pairs : Nat) : K :=
  if AlgScalar.le (squared x) (AlgScalar.ofNat pairs) then
    let two := sAdd s1 s1
    let half := sDiv s1 two
    let norm := AlgScalar.sqrt (sMul two pi)
    let estimate := if AlgScalar.le x s0 then
        sMax s0 (sSub half (sDiv (normalIntegralStep (sNeg x) (2*pairs)).1 norm))
      else
        sMin s1 (sAdd half (sDiv (normalIntegralStep x (2*pairs+1)).1 norm))
    sMin (normalCdfUpper pi x) (sMax (sSub s1 (normalCdfUpper pi (sNeg x))) estimate)
  else centralCdfUpper pi x pairs

/-- Lower mass under the line joining (l,x) and (u,y). Above the
rectangle, Jensen's inequality bounds the integrated Gaussian density
by the area times the density at the mean squared radius. -/
def normalStrip (pi l u x y : K) (pairs : Nat) : K :=
  let width := sMax s0 (sSub (sSub s1 (stripCdfUpper pi l pairs))
    (stripCdfUpper pi (sNeg u) pairs))
  let m := sMin x y
  let height := sMax s0 (sSub s1 (stripCdfUpper pi (sNeg m) pairs))
  let area := sDiv (sMul (sSub u l) (sSub (sMax x y) m)) (sAdd s1 s1)
  let density := sDiv (sExp (sNeg (triangleExponent l u x y))) (sMul (sAdd s1 s1) pi)
  sAdd (sMul width height) (sMul density area)

def stripEdge (z : K) (pairs i : Nat) : K :=
  sAdd z (sDiv (AlgScalar.ofNat i) (AlgScalar.sqrt (AlgScalar.ofNat (max 1 pairs))))

def stripLine (z a b d : K) : K := sAdd a (sMul b (sSub d z))

/-- Lower mass on D ≥ z, M ≤ a + b(D−z). Either sign of b works.
The omitted part of the half-line contributes no lower credit. -/
def normalStrips (pi z a b : K) (pairs : Nat) : Nat → K
  | 0 => s0
  | i+1 =>
    let l := stripEdge z pairs i
    let u := stripEdge z pairs (i+1)
    sAdd (normalStrips pi z a b pairs i)
      (normalStrip pi l u (stripLine z a b l) (stripLine z a b u) pairs)

/-- Bound the pass event directly and by subtracting the reflected
failure region from the mass of the ordering. -/
def orderedPass (pi t z : K) (pairs : Nat) : K :=
  let sd := AlgScalar.sqrt midpointRttLogVariance
  let mass := sMin s1 (centralCdfUpper pi (sNeg z) pairs)
  let fail := normalStrips pi z (sDiv (sNeg t) sd) (sDiv firstOrderZ sd) pairs (2*pairs)
  sMin (stepPass pi t z pairs) (sMax s0 (sSub mass fail))

/-- With no tilt the two orders give identical admission probabilities.
The tie has zero mass on a remote route. -/
def routeTail (pi b : K) (pairs : Nat) : K :=
  let old := forcedMuteProbUpper pi b pairs
  if AlgScalar.lt s0 b then
    let sd := AlgScalar.sqrt midpointRttLogVariance
    let a := sDiv (sLog (sMul inverseRttMedian b)) sd
    let pass := normalStrips pi s0 a (sDiv (sNeg firstOrderZ) sd) pairs (2*pairs)
    sMin old (sMax s0 (sSub s1 (sAdd pass pass)))
  else old

/-- Tilting the weight of one host shifts the midpoint by the shared
variance plus half the private variance. A link uses the winning host
in either order. A host's own delay also counts when its peer wins. -/
def orderedMoment (pi α b : K) (pairs : Nat) (link : Bool) : K :=
  let two := sAdd s1 s1
  let variance := sAdd (squared prior.sharedNetwork) (sDiv (squared prior.privateNetwork) two)
  let shift := sMul prior.rtt.slope (sMul α variance)
  let t := sSub (sLog (sMul inverseRttMedian b)) shift
  let z := sDiv (sMul α prior.privateNetwork) (AlgScalar.sqrt two)
  let win := orderedPass pi t (sNeg z) pairs
  let other := if link then win else orderedPass pi t z pairs
  let moment := sExp (sDiv (sMul (squared α) networkVariance) two)
  sMul moment (sAdd win other)

/-- Keep the marginal bound at every resolution, including when a
decreasing round trip makes the midpoint pass probability increase. -/
def gatedMoment (pi α b : K) (pairs : Nat) (link : Bool) : K :=
  let marginal := admittedNetExpUpper pi α b
  let previous := if link then sMul (cutFactor pi α pairs) marginal else marginal
  if AlgScalar.lt s0 b && AlgScalar.le s0 prior.rtt.slope then
    sMin previous (orderedMoment pi α b pairs link)
  else previous

/-- First moment of the base round trip on routes at or below the cutoff,
without dividing by their probability. Weighting by RTT shifts the gate
for both the route draw and the independent log-normal innovation. -/
def gatedRttMean (pi b : K) (pairs : Nat) : K :=
  let a := prior.rtt.slope
  let t := sMul a prior.routeRtt
  let v := squared prior.rtt.logSd
  let gate := directionGate (sMul b (sExp (sNeg v))) t
  let two := sAdd s1 s1
  let scale := sMul prior.rtt.median (sExp (sDiv (sAdd v (squared t)) two))
  sMul scale (gatedMoment pi a gate pairs true)

/-- Unnormalized means on paths with round trip at most b. -/
def amplitude (pi b : K) (pairs : Nat) (link : Bool) (law : Unisono.Spec.Exposure K) : K :=
  let noise := sExp (sDiv (squared law.logSd) (sAdd s1 s1))
  sMul (sMul law.median (gatedMoment pi law.slope b pairs link)) noise

def linkAmplitude (pi b : K) (pairs : Nat) (law : Unisono.Spec.Exposure K) : K :=
  amplitude pi b pairs true law

/-- Keep the shared network score inside the RTT gate. The slot scale
and the failure odds respond to that same score. -/
def retryExposure : Unisono.Spec.Exposure K :=
  let law := prior.retrySlot
  {law with slope := sAdd law.slope (sDiv prior.failure.slope (sAdd s1 s1))}

def retryDrivers : K :=
  let two := sAdd s1 s1
  sMul (tanhMeanGain (sDiv prior.linkFailureMod two))
    (tanhMeanGain (sDiv prior.channelFailureMod two))

def retryWorst (pi b : K) (pairs : Nat) : K :=
  sMul (retryMean prior.failureCap prior.retryLimit).2
    (linkAmplitude pi b pairs prior.retrySlot)

/-- Integrate the active failure innovation and both Gaussian paths at
the quiet packet time, keeping the slot and odds under the same gate. -/
def retryAdjusted (pi b : K) (pairs : Nat) : K :=
  let two := sAdd s1 s1
  let sigma := sDiv prior.failure.sd two
  let slot := sMul (linkAmplitude pi b pairs retryExposure) (sExp (sDiv (squared sigma) two))
  sMul (retryFactor prior.failureCap prior.retryLimit).2
    (sMul (sExp (sDiv prior.failure.intercept two)) (sMul retryDrivers slot))

/-- Keep the RTT cutoff after tilting the shared route draw. Retain the
unconditional order bound when a decreasing RTT favors both tests. -/
def direction (pi b : K) (pairs : Nat) : K :=
  let two := sAdd s1 s1
  let d := prior.directionWander
  let t := sMul d.slope prior.routeDirection
  let all := sMul (orderFactor pi d.slope pairs)
    (sExp (sDiv (sMul (squared d.slope) networkVariance) two))
  let net := sMin all (gatedMoment pi d.slope (directionGate b t) pairs true)
  let route := sExp (sDiv (squared t) two)
  sMul (sMul d.median (sMul net route)) (sExp (sDiv (squared d.logSd) two))

/-- The period and active amplitude innovation are independent of
the RTT. Bound the sigmoid by its exponential on admitted paths. -/
def beacon (pi b : K) (pairs : Nat) : K :=
  let two := sAdd s1 s1
  let l := prior.beaconLoad
  let d := prior.beaconPeriod
  let base := sMul (sMul prior.beaconCap (sExp l.intercept)) d.median
  let score := gatedMoment pi l.slope b pairs true
  sMul (sMul (sMul base score) (sExp (sDiv (squared d.logSd) two))) (sExp (sDiv (squared l.sd) two))

structure Means (K : Type) where
  nic : K
  beacon : K
  route : K
  host : K
  link : K
  retry : K

/-- At a time chosen independently of the jitter path, reflection gives
cosh(v tanh G). Its excess over one is at most (cosh 1 − 1) v² tanh² G.
The second derivative of sigmoid² is at most 1/6, hence the variance
term for the active volatility draw has coefficient 1/12. -/
def jitterMeanGain : K :=
  let spread := sDiv (squared prior.volatilityWidth) (AlgScalar.ofNat 12)
  let vol := sMin s1 (sAdd (squared (sigmoidK prior.volatilityCenter)) spread)
  sAdd s1 (sMul (sMul (sSub (reflectedModulation s1) s1) pauseSignSq) vol)

def means (pi b : K) (pairs : Nat) : Means K :=
  let two := sAdd s1 s1
  let link := linkAmplitude pi b pairs
  let half := sDiv s1 two
  let route := sAdd (sAdd (sMul half (link prior.pairWander))
    (sMul half (direction pi b pairs))) (link prior.routeJump)
  let factor : K := jitterMeanGain
  let host := sMul factor (amplitude pi b pairs false prior.hostJitter)
  let jitter := sMul factor (sAdd (link prior.linkJitter) (link prior.packetJitter))
  let retry := sMin (retryWorst pi b pairs) (retryAdjusted pi b pairs)
  ⟨sMul two (admittedNicMoments pi b).1, beacon pi b pairs, route, sAdd host host, jitter, retry⟩

def Means.total (m : Means K) : K :=
  sAdd (sAdd (sAdd (sAdd (sAdd m.nic m.beacon) m.route) m.host) m.link) m.retry

/-- Charge every route below b as if propagation used the whole
forward allowance s b. This is the initial bound for the scan. -/
def singleLeg (pi τ s b : K) (pairs : Nat) : K :=
  sAdd (routeTail pi b pairs) (sDiv (means pi b pairs).total (sSub τ (sMul s b)))

/-- Lower the reference RTT from b to a. The time budget grows by
s times the step. Only routes above a can need that extra allowance.
Keep the best bound, including the original one at zero steps. -/
def layerLeg (pi τ s step : K) (pairs : Nat) : Nat → K → K → K
  | 0, _, price => price
  | n+1, b, price =>
    let a := sSub b step
    if AlgScalar.lt s0 a then
      let paid := sMul (sSub τ (sMul s b)) price
      let extra := sMul (sMul s step) (routeTail pi a pairs)
      let next := sDiv (sAdd paid extra) (sSub τ (sMul s a))
      sMin price (layerLeg pi τ s step pairs n a next)
    else price

/-- The extra delays keep the same RTT gate throughout. The CDF
resolution also sets the number of interior propagation thresholds. -/
def leg (pi τ s b : K) (pairs : Nat) : K :=
  let step := sDiv b (AlgScalar.ofNat (pairs+1))
  sMin s1 (layerLeg pi τ s step pairs pairs b (singleLeg pi τ s b pairs))

/-- A fallback for all directions. Requires 0 < b < τ. -/
def late (pi τ b : K) (pairs : Nat) : K := leg pi τ s1 b pairs

/-- When the oriented standard normal draw is at most z, the unknown
spread lies between zero and splitCap. -/
def forwardShare (z : K) : K := sigmoidK (sMul prior.splitCap (sMax s0 z))

/-- The fallback is a round-trip cutoff. Each refinement supplies an
upper limit on the oriented normal draw and another round-trip cutoff. -/
structure Gates (K : Type) where
  fallback : K
  steps : List (K × K)

/-- Every directional estimate covers the full cost on routes whose
round trip exceeds all the cutoffs, including the fallback. -/
def Gates.longest (g : Gates K) : K :=
  g.steps.foldr (fun e b => sMax e.2 b) g.fallback

/-- Use one propagation cutoff for original audio and clock probes.
Clipping preserves every transit inequality and covers the full block
on the paths excluded by the probes. -/
def Gates.clip (g : Gates K) (cut : K) : Gates K :=
  ⟨sMin g.fallback cut, g.steps.map fun e => (e.1, sMin e.2 cut)⟩

/-- Fraction of a block already covered by the delay estimate. On
a short route, charge only the part of the remaining transit budget
consumed before kernel arrival. This is a proof allowance, evaluated
after playback. The receiver cannot observe these physical delays. -/
def wireFraction (cut τ rtt forward extra : K) : K :=
  if AlgScalar.lt cut rtt then s1
  else if AlgScalar.lt forward τ then
    sMax s0 (sMin s1 (sDiv extra (sSub τ forward)))
  else s1

/-- The first component is the cheapest price so far. A cheaper gate
can lose at most the difference on draws beyond its threshold. -/
def refineLeg (pi τ fallback : K) (pairs : Nat) : List (K × K) → K × K
  | [] => (late pi τ fallback pairs, s0)
  | (z,b) :: xs =>
    let (previous,paid) := refineLeg pi τ fallback pairs xs
    let next := sMin previous (leg pi τ (forwardShare z) b pairs)
    let tail := sMin s1 (centralCdfUpper pi (sNeg z) pairs)
    (next, sAdd paid (sMul (sSub previous next) tail))

def directedLate (pi τ : K) (g : Gates K) (pairs : Nat) : K :=
  let (best,paid) := refineLeg pi τ g.fallback pairs g.steps
  sAdd best paid

end Transit

/-- Capture overwrites per second, in frames. Use the time from
the last sample of a block to its overwrite as the callback lead.
The pause allowance fits one slow block and half the minimum lead. -/
def overwriteRates (rate : K) (block buffer : Nat) : K × K :=
  let n : K := AlgScalar.ofNat block
  let duration := sDiv n rate
  let lead := sAdd (sMul (AlgScalar.ofNat (buffer-1)) duration) (sDiv s1 rate)
  let pause := sMin (sMul duration (sExp maxClockLogRateK))
    (sDiv (sMul (sExp (sNeg maxClockLogRateK)) lead) (sAdd s1 s1))
  let rates := firstLateRates rate lead block pause
  (sMul n rates.1, sMul n rates.2)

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

section RunTiming
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
variable {H : Type} {R : Nat} [DecidableEq H]

/-! Bound the sender-minus-receiver clock offset from packets the
receiver has seen. The state stores intercepts only. Expanding both
sides at the current local time accounts for drift since each packet. -/
namespace ProbeBand

/-- The two clocks can drift in opposite directions. -/
def stretch : K := sExp (sAdd maxClockLogRateK maxClockLogRateK)

def drift : K := sSub stretch s1

/-- Sync information, including on repairs, is prepared at transmission.
The capture timestamp can belong to a much older block. -/
def forwardTime : AlgMsg H R K → Option K
  | .ping t => some t
  | .sync info | .audio _ _ _ _ _ info => some info.refTime
  | _ => none

/-- The pair envelope is in sender seconds. Convert to receiver
seconds and retain the physical cap. Only the offline bound uses the
host oscillators. The causal interval uses `drift` throughout. -/
def pairDrift (sender receiver : K × K) : K :=
  sMin drift (sMul stretch (pairRateEnvelope sender receiver))

def lower (rate sent stamp : K) := sAdd (sSub sent stamp) (sMul rate stamp)

/-- A pong supplies both directions. Once such a pair exists, any
timestamped packet from the peer can strengthen the lower endpoint.
Use the network receipt stamp, even when dispatch happens later. -/
def update (rate : K) (sender : H) (old : Option (K × K)) (ev : AlgEvent H R K) : Option (K × K) :=
  match ev.obs with
  | .received src (.pong t₁ t₂ t₃) _ stamp =>
    if src = sender then
      let lo := lower rate t₃ stamp
      let hi := sSub (sSub t₂ t₁) (sMul rate t₁)
      match old with
      | none => some (lo, hi)
      | some (l, u) => some (sMax l lo, sMin u hi)
    else old
  | .received src msg _ stamp =>
    if src = sender then
      match forwardTime msg, old with
      | some sent, some (l, u) => some (sMax l (lower rate sent stamp), u)
      | _, _ => old
    else old
  | _ => old

/-- Error allowed by the two extremal timestamp inequalities at a local
reading. A sender can apply this to its peer offset at the handover. -/
def distance (rate l u now estimate : K) : K :=
  let pad := sMul rate now
  sMax s0 (sMax (sSub estimate (sSub l pad)) (sSub (sAdd u pad) estimate))

/-- Distance from the actual affine correction to the more distant
edge of the interval. Include its variation across the callback. The
existing admission bound is the fallback even before the first pong. -/
def radius (rate : K) (cfg : AlgConfig H R K) (p : DerivedParams K) (r : Fin R)
    (b : Nat) (now orig : K) (sp : K × K) (band : Option (K × K)) : K :=
  if cfg.host r = cfg.sender then s0 else
  let cap := sMax s0 (startupClockError cfg p r)
  match band with
  | none => cap
  | some (l, u) =>
    let endRead := sAdd now (sMul stretch (sAdd (cfg.speakerLead r) (cfg.outBlockDur r)))
    let slope := sSub sp.2 s1
    let start := sDiv (AlgScalar.ofNat (b * cfg.outBlock r)) cfg.rate
    let delta := sAdd (sSub sp.1 orig) (sMul slope start)
    sMin cap (sAdd (distance rate l u endRead delta) (sMul (AlgScalar.abs slope) (cfg.outBlockDur r)))

/-- Signed error in the receiver's affine estimate. Intersect the offset
interval from earlier receipts with the existing symmetric error bound.
Return the midpoint adjustment and its worst error. A missing reply
leaves the original estimate unchanged. -/
def recenter (width delta pad swing : K) (band : Option (K × K)) : K × K :=
  match band with
  | none => (s0, width)
  | some (l, u) =>
    let lo := sMax (sNeg width) (sSub (sSub (sSub l pad) delta) swing)
    let hi := sMin width (sAdd (sSub (sAdd u pad) delta) swing)
    let two := sAdd s1 s1
    (sDiv (sAdd lo hi) two, sDiv (sSub hi lo) two)

/-- One adjustment per callback. Account for clock drift through the
last output, and for the variation of the applied affine correction
within the block. Neither the path split nor device truth is an input. -/
def adjustment (cfg : AlgConfig H R K) (p : DerivedParams K) (r : Fin R)
    (b : Nat) (now orig : K) (sp : K × K) (band : Option (K × K)) : K × K :=
  let width := radius drift cfg p r b now orig sp band
  if cfg.host r = cfg.sender then (s0, width) else
  let endRead := sAdd now (sMul stretch (sAdd (cfg.speakerLead r) (cfg.outBlockDur r)))
  let slope := sSub sp.2 s1
  let start := sDiv (AlgScalar.ofNat (b * cfg.outBlock r)) cfg.rate
  let delta := sAdd (sSub sp.1 orig) (sMul slope start)
  recenter width delta (sMul drift endRead) (sMul (AlgScalar.abs slope) (cfg.outBlockDur r)) band

/-- Convert a physical one-way propagation time to a lower bound
on elapsed clock time. These path values are for analysis only. -/
def travel (seconds : K) := sMul (sExp (sNeg maxClockLogRateK)) seconds

/-- The reply must have travelled from the sender before its timestamp
can give a lower bound. The earlier ping travelled the other way.
Keep their distinct delays inside the two one-sided inequalities. -/
def tighten (forward reverse : K) (band : Option (K × K)) : Option (K × K) :=
  band.map fun x => (sAdd x.1 (travel forward),sSub x.2 (travel reverse))

/-- The observer can deduct the shorter trip even from the admission
fallback. The running receiver never sees either propagation time or
the oscillator envelopes used to recompute the interval. -/
def directed (cfg : AlgConfig H R K) (p : DerivedParams K) (r : Fin R)
    (b : Nat) (now orig : K) (sp : K × K) (band : Option (K × K))
    (forward reverse rate : K) (offline : Option (K × K)) : K :=
  let cap := sSub (startupClockError cfg p r) (travel (sMin forward reverse))
  sMin (radius drift cfg p r b now orig sp band)
    (sMin (sMax s0 cap) (radius rate cfg p r b now orig sp (tighten forward reverse offline)))

/-- Charge the worse of the two endpoints of the first covering step. -/
def energy (left right : K) : K := square (sMul (sExp maxClockLogRateK) (sMax left right))

/-- The command, controller slack and device timestamps retain their
own prices. This part does not depend on network delay. -/
def base (cfg : AlgConfig H R K) (p : DerivedParams K) : K :=
  speakerMean fun r =>
    let reads := sAdd (AlgScalar.sqrt (captureFrameSq cfg p.knobs))
      (AlgScalar.sqrt (playbackFrameSq cfg p.knobs r))
    square (sAdd (syncRadius cfg p) (sMul (sExp maxClockLogRateK) reads))

/-- RMS triangle inequality after averaging over all speakers and
capture times. The second moment is weighted by covered duration. -/
def sync (fixed moment : K) : K :=
  square (sAdd (AlgScalar.sqrt fixed) (AlgScalar.sqrt moment))

/-- Split the square of the sum of two radii. At a positive ratio
of receiver to device radius the two charges sum to the exact square.
Away from that ratio their sum is an upper bound. -/
def fixedPart (ratio fixed : K) : K := sMul (sAdd s1 ratio) fixed

def receiverPart (ratio moment : K) : K := sMul (sAdd s1 (sDiv s1 ratio)) moment

/-- All arguments are in the same cost units. Subtract earned credit
only once, after combining the clock charge with the playback target. -/
def shortfall (target clock earned : K) : K :=
  sMax s0 (sSub (sAdd target clock) earned)

end ProbeBand

namespace ProbeGrid

/-- The implementation rejects an individual observation if the
time from its ping exceeds a quarter of the synchronization window. -/
def maxPongAge (p : DerivedParams K) : K :=
  let two := sAdd s1 s1
  sDiv (sDiv p.knobs.syncWin two) two

/-- Every valid reply in the most recent half-window bounds the
published minima. Admission also requires a reply within the fence.
The quarter remains available for the offset bound even when the
header test cannot pass. -/
def probeWindow (p : DerivedParams K) : K :=
  let halfWindow := sDiv p.knobs.syncWin (sAdd s1 s1)
  sMax (maxPongAge p) (sMin halfWindow p.fenceAge)

/-- Playback can use any rightmost part of the active half-window
at least as long as the header test. Only fresh headers need the
observation interval to fit inside the fence. -/
def playbackWindow (p : DerivedParams K) (width : K) : K :=
  sMax (probeWindow p) (sMin (sDiv p.knobs.syncWin (sAdd s1 s1)) width)

/-- A whole replay cell fits strictly inside any open probe interval. -/
def step (p : DerivedParams K) : K := sDiv (probeWindow p) (sAdd s1 s1)

/-- One synchronization window plus the maximum publication age.
The current and previous halves cover the latest half-window even at
startup. The remaining half is available to align playback with capture. -/
def span (p : DerivedParams K) : K := sAdd p.knobs.syncWin p.fenceAge

def cells (p : DerivedParams K) : Nat := AlgScalar.floorNat (sDiv (span p) (step p))

def left (p : DerivedParams K) (ref : K) (i : Nat) : K :=
  sAdd (sSub ref (span p)) (sMul (AlgScalar.ofNat i) (step p))

/-- The pair holds the arrival reading and the measured round trip of
a valid sender probe. The interval is closed only at the left end. -/
def offer (p : DerivedParams K) (lo : K) (x : K × K) : K :=
  if AlgScalar.le lo x.1 && AlgScalar.lt x.1 (sAdd lo (step p)) then
    sAdd (sDiv x.2 (sAdd s1 s1)) (sMul p.syncSlopeCap p.fenceAge)
  else p.syncBudget

def best (p : DerivedParams K) (lo : K) (xs : List (K × K)) : K :=
  xs.foldl (fun acc x => sMin acc (offer p lo x)) p.syncBudget

/-- Retain the worst cell. Any empty cell restores the admission cap.
The choice of probes in the control path is unchanged. -/
def allowance (p : DerivedParams K) (ref : K) (xs : List (K × K)) : K :=
  (List.range (cells p)).foldl (fun acc i => sMax acc (best p (left p ref i) xs)) s0

/-- The edge estimate floors the measured RTT before adding slope error. -/
def floorPrice (p : DerivedParams K) : K :=
  sAdd (sDiv p.knobs.rttFloor (sAdd s1 s1)) (sMul p.syncSlopeCap p.fenceAge)

/-- Sufficient evidence for admission of a new audio header. The
schedule timeout uses the same capture count as the sender. A strict
price test excludes an empty cell, whose allowance equals the budget. -/
def admits (cfg : AlgConfig H R K) (p : DerivedParams K) (b : Nat) (price : K) : Bool :=
  AlgScalar.le (sMin p.knobs.maxReplyLag p.knobs.maxLat)
      (sMul (AlgScalar.ofNat b) cfg.blockDur) &&
    AlgScalar.le (probeWindow p) p.fenceAge &&
    AlgScalar.le (floorPrice p) p.syncBudget && AlgScalar.lt price p.syncBudget

/-- Sender offset and extrapolation before oscillator and device errors. -/
def radius (cfg : AlgConfig H R K) (p : DerivedParams K) (r : Fin R) (a : K) : K :=
  if cfg.host r = cfg.sender then s0
  else sAdd (sDiv a (sSub s1 p.syncSlopeCap)) (clockTerms cfg p r).slope

/-- Part of the clock energy paid even if all probes fail. The path
term in the deadline proof already pays at least this much. -/
def coveredPath (cfg : AlgConfig H R K) (p : DerivedParams K) (r : Fin R)
    (forward reverse : K) : K :=
  if cfg.host r = cfg.sender then s0 else
  let b := p.syncBudget
  let half := sDiv (sMin (sAdd b b) (sAdd forward reverse)) (sAdd s1 s1)
  let width := sMax s0 (sSub (sAdd (radius cfg p r s0) half)
    (ProbeBand.travel (sMin forward reverse)))
  ProbeBand.energy width width

/-- A simultaneous failure can cost at most the part of the receiver
interval still unpaid on the same source frame. -/
def uncoveredEnergy (receiver path : K) := sMax s0 (sSub receiver path)

/-- With k speakers playing the same frame, the sum over pairs is at
most k times the sum of squared deviations from a common reference.
The objective divides by R². The outer mean supplies one factor 1/R. -/
def syncShare (R k : Nat) : K :=
  if k < 2 then s0 else sDiv (AlgScalar.ofNat k) (AlgScalar.ofNat (max 1 R))

/-- All playing speakers can use the path allowance on this frame.
Pool before taking the positive part, keeping the allowance unscaled. -/
def sharedExcess (R k : Nat) (receiver path : K) :=
  uncoveredEnergy (sMul (syncShare R k) receiver) path

/-- Bound the peer's wait from the timestamp of the ping it answers.
A later ping may replace the original. The next timer is at most one
tick after the original delivery in the peer's own clock. -/
def replyLag (p : DerivedParams K) (delay : K) : K :=
  sAdd (sMul (sExp maxClockLogRateK) delay) p.tick

/-- For a budget on the sum of the two delivery delays, the measured
round trip charges only clock disagreement during the timer wait. -/
def roundTrip (p : DerivedParams K) (delay : K) : K :=
  sAdd (sMul (sExp maxClockLogRateK) delay) (sMul ProbeBand.drift p.tick)

def exchangePrice (p : DerivedParams K) (delay : K) : K :=
  sAdd (sDiv (roundTrip p delay) (sAdd s1 s1)) (sMul p.syncSlopeCap p.fenceAge)

/-- Sender clock energy per captured second. A local speaker contributes zero. -/
def energy (cfg : AlgConfig H R K) (p : DerivedParams K) (r : Fin R) (a : K) : K :=
  square (sMul (sExp maxClockLogRateK) (radius cfg p r a))

/-- Additional energy if an open probe interval lacks a timely reply. -/
def premium (cfg : AlgConfig H R K) (p : DerivedParams K) (r : Fin R) (delay : K) : K :=
  sMax s0 (sSub (energy cfg p r p.syncBudget) (energy cfg p r (exchangePrice p delay)))

/-- Squared clock radius if the first budget succeeds. The receiver's
admission cap also applies when no further budget is available. -/
def initialEnergy (cfg : AlgConfig H R K) (p : DerivedParams K) (r : Fin R) : List K → K
  | [] => energy cfg p r p.syncBudget
  | d :: _ => sMin (energy cfg p r p.syncBudget) (energy cfg p r (exchangePrice p d))

/-- Extra squared error paid at this cutoff. A repeated or decreasing
cutoff cannot refund an earlier charge. -/
def increment (cfg : AlgConfig H R K) (p : DerivedParams K) (r : Fin R)
    (d : K) (ds : List K) : K :=
  sMax s0 (sSub (initialEnergy cfg p r ds) (initialEnergy cfg p r (d :: ds)))

/-- The cost of a list of probe deadlines at the supplied failure
probabilities. All thresholds are in true seconds, for analysis only. -/
def charges (cfg : AlgConfig H R K) (p : DerivedParams K) (r : Fin R)
    (risk : K → K) : List K → K
  | [] => s0
  | d :: ds => sAdd (sMul (increment cfg p r d ds) (risk d)) (charges cfg p r risk ds)

/-- Integrate a lower bound on the squared round trip capped at twice
the admission budget. Between cutoffs use only paths longer than the
right endpoint. A repeated or decreasing cutoff contributes zero. -/
def squareLayers (pi cap : K) (pairs : Nat) (lo : K) : List K → K
  | [] => sMul (sSub (square cap) (square lo)) (longRttMass pi cap pairs)
  | d :: ds =>
    let hi := sMax lo (sMin d cap)
    sAdd (sMul (sSub (square hi) (square lo)) (longRttMass pi hi pairs))
      (squareLayers pi cap pairs hi ds)

/-- The clock estimate subtracts the propagation common to both
directions. The linear term pays back part of the interaction with
the slope allowance. The quadratic term keeps the directional variance. -/
def propagationSaving (cfg : AlgConfig H R K) (p : DerivedParams K) (r : Fin R)
    (pi : K) (pairs : Nat) (ds : List K) : K :=
  if cfg.host r = cfg.sender then s0 else
    let b := p.syncBudget
    let slope := radius cfg p r s0
    let half := sDiv s1 (sAdd s1 s1)
    let part := sMax s0 (sSub (square half) (splitMomentCap prior.splitCap))
    sAdd (sMul (sAdd slope slope) (propagationMeanLower pi b pairs))
      (sMul part (squareLayers pi (sAdd b b) pairs s0 ds))

/-- On a path above this round trip the sender can never admit a
remote speaker. The additional maximum ensures that the quadratic
path allowance has reached its cap. -/
def exclusionThreshold (p : DerivedParams K) : K :=
  sMax (sAdd p.syncBudget p.syncBudget) (baseRttCeiling p.syncBudget p.knobs.maxReplyLag)

/-- On excluded paths, the rest of the capped propagation square
and the slope square can also be deducted. The two directions need
not have the same delay. The missed output charge is unchanged. -/
def excludedSaving (cfg : AlgConfig H R K) (p : DerivedParams K) (r : Fin R)
    (pi : K) (pairs : Nat) : K :=
  if cfg.host r = cfg.sender then s0 else
    let half := sDiv s1 (sAdd s1 s1)
    let share := sMin (square half) (splitMomentCap prior.splitCap)
    let cap := sAdd p.syncBudget p.syncBudget
    let extra := sAdd (sMul share (square cap)) (square (radius cfg p r s0))
    sMul extra (longRttMass pi (exclusionThreshold p) pairs)

/-- The shared path is priced once per frame before adding clock
failures and the unresolved delivery events. -/
def pathEnergy (cfg : AlgConfig H R K) (p : DerivedParams K) (r : Fin R)
    (pi : K) (pairs : Nat) (ds : List K) : K :=
  sSub (sAdd (initialEnergy cfg p r ds)
    (charges cfg p r (fun d => Transit.routeTail pi d pairs) ds))
    (sAdd (propagationSaving cfg p r pi pairs ds) (excludedSaving cfg p r pi pairs))

/-- Each doubling of the evaluator's deadlines is divided into
`pairs + 1` steps. Allow the corresponding relative rounding error
on half the round trip. The intercept below also covers other lists. -/
def gridSlope (pairs : Nat) : K :=
  sDiv (sAdd (sExp maxClockLogRateK) (sDiv s1 (AlgScalar.ofNat (pairs+1)))) (sAdd s1 s1)

/-- A deadline can be needed just above the preceding cutoff. Include
the admission cap after the last deadline, even for an empty list. -/
def interceptFrom (cfg : AlgConfig H R K) (p : DerivedParams K) (r : Fin R)
    (pairs : Nat) (prev : K) : List K → K
  | [] => sSub (AlgScalar.sqrt (initialEnergy cfg p r [])) (sMul (gridSlope pairs) prev)
  | d :: ds =>
    sMax (sSub (AlgScalar.sqrt (initialEnergy cfg p r (d :: ds))) (sMul (gridSlope pairs) prev))
      (interceptFrom cfg p r pairs d ds)

def gridIntercept (cfg : AlgConfig H R K) (p : DerivedParams K) (r : Fin R)
    (pairs : Nat) (ds : List K) : K :=
  sMax (sMul (sExp maxClockLogRateK) (radius cfg p r s0)) (interceptFrom cfg p r pairs s0 ds)

/-- After deducting the smaller one-way delay, only asymmetry and
the excess over half the round trip remain. Both moments use the
same admission cutoff. No assumption of independence is needed. -/
def gridRounding (p : DerivedParams K) (pi : K) (pairs : Nat) : K :=
  sMul (sSub (gridSlope pairs) (sDiv s1 (sAdd s1 s1)))
    (AlgScalar.sqrt (truncatedRttSqUpper pi (exclusionThreshold p) pairs))

/-- Bound the mean round trip selected by the endpoint scores.
Discarding the admission cutoff is safe because travel time is nonnegative. -/
def rttMeanUpper (pi : K) (pairs : Nat) : K :=
  let mean := sMul endpointRttMeanScale (sExp (sDiv rttLogVariance (sAdd s1 s1)))
  sMul mean (centralCdfUpper pi firstOrderZ pairs)

/-- Upper bound on the conditional mean of |split - 1/2| at any round trip. -/
def splitDeviationUpper (pi : K) (pairs : Nat) : K :=
  sMax s0 (sSub (sDiv s1 (sAdd s1 s1)) (splitShareLower pi prior.splitCap pairs))

/-- Expand (a + u t + d)^2 with d = t |split - 1/2|. The mixed terms
use E[d | t] ≤ t q. Only the last term needs the full offset second moment. -/
def directionalMoment (a u q mean second offsetSq : K) : K :=
  let linear := sMul (sAdd a a) (sAdd u q)
  let quadratic := sMul u (sAdd u (sAdd q q))
  sAdd (sAdd (sAdd (square a) (sMul linear mean)) (sMul quadratic second)) offsetSq

/-- Charge the actual propagation path once. There is no deadline grid
rounding here. The receiver's remaining error is measured against this
same path on the frames actually heard. -/
def pathMoment (cfg : AlgConfig H R K) (p : DerivedParams K) (r : Fin R)
    (pi : K) (pairs : Nat) : K :=
  if cfg.host r = cfg.sender then s0 else
    let e := sExp maxClockLogRateK
    let a := sMul e (radius cfg p r s0)
    let u := sDiv (sSub e s1) (sAdd s1 s1)
    let g := exclusionThreshold p
    directionalMoment a u (splitDeviationUpper pi pairs) (rttMeanUpper pi pairs)
      (truncatedRttSqUpper pi g pairs) (staticOffsetSqUpper pi g pairs)

/-- How much of the fixed clock allowance can be funded on a route
already charged in full for delivery, in cost units per second.
Each first crossing requires 1/(1+speedBound) commands up to a
vanishing boundary and lasts at most exp(κ)/rate seconds. -/
def pathFunding (cfg : AlgConfig H R K) (p : DerivedParams K) (r : Fin R)
    (price : K) : K :=
  let slow := sDiv cfg.rate (sExp maxClockLogRateK)
  let earned := sDiv p.weights.missed (sAdd s1 p.knobs.speedBound)
  sMin (sMul price (energy cfg p r s0)) (sMul earned slow)

/-- The path moment covers all routes. On a fully charged route
transfer only the fixed part to the first crossings, and only once. -/
def pathBill (cfg : AlgConfig H R K) (p : DerivedParams K) (r : Fin R)
    (pi price cut : K) (pairs : Nat) : K :=
  let gross := sMul price (pathMoment cfg p r pi pairs)
  sSub gross (sMul (pathFunding cfg p r price) (longRttMass pi cut pairs))

/-- The triangle inequality and the conditional first moment both apply to
the same radius. Keep the smaller charge on each remote speaker. -/
def directionalEnergy (cfg : AlgConfig H R K) (p : DerivedParams K) (r : Fin R)
    (pi : K) (pairs : Nat) (ds : List K) : K :=
  if cfg.host r = cfg.sender then s0 else
    let a := gridIntercept cfg p r pairs ds
    let u := sSub (gridSlope pairs) (sDiv s1 (sAdd s1 s1))
    let second := truncatedRttSqUpper pi (exclusionThreshold p) pairs
    let offsetSq := staticOffsetSqUpper pi (exclusionThreshold p) pairs
    let triangle := square (sAdd (sAdd a (gridRounding p pi pairs)) (AlgScalar.sqrt offsetSq))
    sMin triangle (directionalMoment a u (splitDeviationUpper pi pairs)
      (rttMeanUpper pi pairs) second offsetSq)

/-- Use the smaller of the two path estimates for each speaker.
The signed round-trip test accepts all physically possible clock drift. -/
def knownEnergy (cfg : AlgConfig H R K) (p : DerivedParams K) (r : Fin R)
    (pi : K) (pairs : Nat) (ds : List K) : K :=
  sMin (pathEnergy cfg p r pi pairs ds) (directionalEnergy cfg p r pi pairs ds)

/-- Sender-clock length covering the next ping, both network legs and
the peer's reply timer. The endpoint is included only on the right. -/
def attemptSpan (p : DerivedParams K) (d : K) : K :=
  sAdd p.tick (sAdd (roundTrip p d) p.tick)

/-- For k+1 disjoint failed attempts, the first and last physical
obstructions must span at least this much true time. A point can
land at either edge of an interval, leaving k-1 full lengths. -/
def obstructionSpan (p : DerivedParams K) (d : K) (k : Nat) : K :=
  sMul (sExp (sNeg maxClockLogRateK)) (sMul (AlgScalar.ofNat (k-1)) (attemptSpan p d))

/-- Duration charged to link service in a failed probe interval. Taking fewer
steps charges short bursts more and requires more distinct disruptions
before a residual can survive. The full span remains available. -/
def serviceSpan (p : DerivedParams K) (d : K) (k width steps : Nat) : K :=
  obstructionSpan p d (min (max k width) (steps + 1))

/-- One new link input can hit two adjacent slots at their common edge.
After subtracting service, the remaining attempts require this many
other obstructions plus twice the number of distinct increases. -/
def residualCount (k steps : Nat) : Nat := k - steps

/-- Pack the whole open probe interval. Alignment to a lattice fixed
relative to capture loses at most one attempt. -/
def attemptsIn (p : DerivedParams K) (d width : K) : Nat :=
  AlgScalar.floorNat (sDiv width (attemptSpan p d)) - 1

def attempts (p : DerivedParams K) (d : K) : Nat :=
  attemptsIn p d (probeWindow p)

/-- Deterministic lag bound for a remote speaker. -/
def remoteLag (cfg : AlgConfig H R K) (p : DerivedParams K) (r : Fin R) : K :=
  let two := sAdd s1 s1
  let device := sAdd (cfg.speakerLead r) (cfg.outBlockDur r)
  let target := sAdd (sMul two p.knobs.maxLat) p.knobs.lqrClampDur
  let wait := sMul (sAdd two physRateBoundK) p.knobs.syncWin
  let capture := sAdd (sMul two cfg.capBufDur) (sDiv s1 cfg.rate)
  sMul (sExp maxClockLogRateK) (sAdd (sAdd device target) (sAdd wait capture))

/-- All possible left edges of a failed probe interval for one captured frame. -/
def searchSpan (cfg : AlgConfig H R K) (p : DerivedParams K) (r : Fin R) : K :=
  let e := sExp maxClockLogRateK
  let age := outputSyncAge cfg p r
  sAdd (sAdd (sMul e (sDiv e cfg.rate)) (sAdd age (span p)))
    (sAdd (sMul e (remoteLag cfg p r)) age)

def starts (cfg : AlgConfig H R K) (p : DerivedParams K) (r : Fin R) (d : K) : Nat :=
  AlgScalar.floorNat (sDiv (searchSpan cfg p r) (attemptSpan p d)) + 1

/-- Analysis thresholds on private packet draws. A larger MAC cutoff
can cover retry exhaustion even when the delay tails are small. -/
structure MarkBudget (K : Type) where
  limit : K
  macFloor : K
  /-- Charge private draws when at most this many attempts avoid extremes. -/
  maxQuiet : Nat
  /-- Also charge windows where all quiet attempts fit inside this many consecutive cells. -/
  cluster : Nat

def MarkBudget.ordinary (z : K) : MarkBudget K := ⟨z, s0, 0, 0⟩

/-- One original attempt followed by up to the configured retry limit. -/
def MarkBudget.retry (z : K) : MarkBudget K :=
  ⟨z, macExhaustionK prior.failureCap, 0, 0⟩

/-- Raise the uniform cutoff on admission probes without changing the
ordinary loss threshold. The default keeps the exhaustion test. -/
def MarkBudget.screen (z : K) (floor : Option K) : MarkBudget K :=
  let cap := macExhaustionK prior.failureCap
  ⟨z, (match floor with | none => cap | some u => sMax u cap), 0, 0⟩

/-- A failed probe interval must contain at least k+1 disjoint attempts with
bounded draws. This threshold is only used in the proof. -/
def MarkBudget.repeated (z : K) (k : Nat) (width : Nat := 0) : MarkBudget K :=
  { MarkBudget.retry z with maxQuiet := k, cluster := width }

def macCut (z : MarkBudget K) : K :=
  sMax (sExp (sNeg z.limit)) (sMin s1 z.macFloor)

/-- Charge b only on the complement of the event priced at a.
This form avoids subtracting two nearly equal numbers for rare events. -/
def eitherRisk (a b : K) : K :=
  sAdd a (sMul (sSub s1 a) b)

/-- The two uniforms and two exponential draws belong to independent
coordinates of one fresh packet. The MAC threshold may be larger. -/
def markTail (z : MarkBudget K) : K :=
  let x := sMin s1 (sExp (sNeg z.limit))
  eitherRisk (sMin s1 (macCut z)) (eitherRisk x (eitherRisk x x))

/-- A probe can use one ping and its first eligible response.
Charge a response only on paths where the ping was not extreme.
Neither delivery times nor exchange failures need be independent. -/
def trialRisk (z : MarkBudget K) : K :=
  let a := sMin s1 (markTail z)
  eitherRisk a a

/-- Entry j bounds the probability of at most j attempts without
private extremes. Only the previous row is needed. -/
def quietRow (q : K) (k n : Nat) : List K :=
  Nat.repeat (fun row : List K =>
    List.zipWith (fun a b => sAdd (sMul q a) (sMul (sSub s1 q) b)) row (s0 :: row))
    n (List.replicate (k+1) s1)

def quietTail (q : K) (n k : Nat) : K :=
  if n ≤ k then s1 else (quietRow q k n).getD k s1

/-- If all quiet attempts lie in a block of width w, every one of
the N-w other attempts must have extreme marks. Count the possible
block positions. Width zero retains just the original count test. -/
def windowRisk (z : MarkBudget K) (n : Nat) : K :=
  let count := quietTail (trialRisk z) n z.maxQuiet
  if z.cluster = 0 then count else
    let outside := n - z.cluster
    sAdd count (sMul (AlgScalar.ofNat (outside + 1)) (quietTail (trialRisk z) outside 0))

/-- Union over possible starts. The binomial tail concerns private
draws on the adaptive schedule. Network failures can be correlated. -/
def noiseRisk (cfg : AlgConfig H R K) (p : DerivedParams K) (r : Fin R)
    (d : K) (z : MarkBudget K) : K :=
  let tail := windowRisk z (attempts p d)
  sMin s1 (sMul (AlgScalar.ofNat (starts cfg p r d)) tail)

/-- A probe may fail from base propagation alone only in (delay, cut].
The wire price already covers paths above cut. -/
def pathBand (pi delay cut : K) (pairs : Nat) : K :=
  if AlgScalar.lt delay cut then
    sMax s0 (sSub (Transit.routeTail pi delay pairs) (longRttMass pi cut pairs))
  else s0

/-- Price the fixed interface delays on both legs at once. The two
directions split each host's scale. The reserve v covers half the
round trip, and the propagation gate restricts the same network scores. -/
def interfaceRisk (pi gate v : K) (order : Nat) : K :=
  let k := AlgScalar.ofNat order
  let scale := sDiv (sMul prior.nicShare prior.nic.median) v
  let moment := sExp (sDiv (square (sMul k prior.nic.logSd)) (sAdd s1 s1))
  let mass := admittedNetExpUpper pi (sMul k prior.nic.slope) gate
  sMin s1 (sMul (Nat.repeat (sMul scale) order s1) (sMul moment mass))

/-- Seconds left for the two varying delays on paths inside the gates. -/
def interfaceRoom (d gate v : K) : K :=
  sSub (sSub d gate) (sAdd v v)

/-- A quiet draw can still cause a retry. The smallest allowed MAC
uniform bounds its backoff at the actual failure probability. -/
def packetExtra (z probability packetScale slot : K) (floor : Option K := none) : K :=
  let backoff := macRetryBackoffK probability (macCut (.screen z floor))
  sAdd (sMul packetScale z) (sMul (sMul backoff slot) z)

/-- Explicit part of admission failures after charging the wire. The
remaining event requires an outage with bounded private packet draws. -/
def admissionShare (cfg : AlgConfig H R K) (p : DerivedParams K) (r : Fin R)
    (pi delay cut : K) (z : MarkBudget K) (pairs : Nat) : K :=
  if cfg.host r = cfg.sender then s0
  else sAdd (pathBand pi delay cut pairs) (noiseRisk cfg p r delay z)

/-- A timely original's handover is between capture and one sync
window later on the sender clock. Include its probe history, one
sample for time averaging and the delivery budget for link release. -/
def releaseWindow (cfg : AlgConfig H R K) (p : DerivedParams K) (d : K) : K :=
  let e := sExp maxClockLogRateK
  sAdd (sAdd (sMul e (sAdd (span p) p.knobs.syncWin)) (sDiv e cfg.rate)) d

/-- A shift by this many source frames covers the entire admission
history even at the fastest capture rate. -/
def historyShift (cfg : AlgConfig H R K) (p : DerivedParams K) : Nat :=
  let e := sExp maxClockLogRateK
  let width := sAdd (sMul e (span p)) (sMul e p.knobs.syncWin)
  AlgScalar.floorNat (sMul (sMul e cfg.rate) width) + 1

/-- Multiply the frame count by the longest possible frame duration.
This is also the maximum overlap factor in the service accounting. -/
def historyDuration (cfg : AlgConfig H R K) (p : DerivedParams K) : K :=
  sMul (sDiv (sExp maxClockLogRateK) cfg.rate) (AlgScalar.ofNat (historyShift cfg p))

/-- Cover possible starts of a burst by windows spaced h seconds apart
in true time. Include the longest possible final sample in each window
for averaging at deterministic times. -/
def riseWindows (p : DerivedParams K) (h : K) : Nat :=
  let e := sExp maxClockLogRateK
  AlgScalar.floorNat (sDiv (sAdd (sMul e (span p)) (sMul e p.knobs.syncWin)) h) + 1

def riseDuration (cfg : AlgConfig H R K) (p : DerivedParams K) (h : K) : K :=
  let e := sExp maxClockLogRateK
  sAdd (sAdd h (sMul e (probeWindow p))) (sDiv e cfg.rate)

/-- If there are fewer than j distinct rises, at least this many
disjoint attempts encountered a different obstruction. -/
def otherCount (k steps j : Nat) : Nat := residualCount k steps - 2 * (j - 1)

/-- Full-prior incoming outage work per second in one direction. -/
def outageLoad : K :=
  let endpoints := sAdd s1 s1
  let work := queueMoments prior.linkLoadCap endpoints networkVariance prior.outageLoad prior.outage
  sMul queueModulationRatio work.1

/-- Both directed queues share the route score and the base RTT.
Average work inside the cutoff before adding the slot boundary cost. -/
def routeQueueLoad (pi bound : K) (pairs : Nat) (l : Unisono.Spec.Logit K) : K :=
  let score := Transit.gatedMoment pi l.slope bound pairs true
  let mean := sExp (sAdd (sAdd l.intercept s1) (sDiv (square l.sd) (sAdd s1 s1)))
  sMul queueModulationRatio (sMul (sMul prior.linkLoadCap score) mean)

def routeOutageLoad (pi bound : K) (pairs : Nat) : K :=
  sMin outageLoad (routeQueueLoad pi bound pairs prior.outageLoad)

/-- The reciprocal sum bounds the start rate even when one phase
has almost all the mixture mass. -/
def separateOutageStarts (pi bound : K) (pairs : Nat) : K :=
  let l := prior.outageLoad
  let d := prior.outage
  let score := Transit.gatedMoment pi (sSub l.slope d.slope) bound pairs true
  let marks := sDiv (sAdd (square l.sd) (square d.logSd)) (sAdd s1 s1)
  let rate := sMul (sMul prior.linkLoadCap score)
    (sExp (sAdd (sAdd l.intercept s1) marks))
  sMul queueModulationRatio (sMul rate (sAdd (sDiv s1 d.first) (sDiv s1 d.second)))

/-- Each sign of the half-logit tilts the route score differently.
The two log-duration innovations have coefficient minus one half. -/
def routeMixTerm (pi bound : K) (pairs : Nat) (a : K)
    (l : Unisono.Spec.Logit K) (d : Unisono.Spec.Durations K) (sensitivity : K) : K :=
  let slope := sSub (sSub l.slope d.slope) (sMul a sensitivity)
  let score := Transit.gatedMoment pi slope bound pairs true
  mixedQueueTerm prior.linkLoadCap score a l d

def outageMixTerm (pi bound : K) (pairs : Nat) (a : K) : K :=
  routeMixTerm pi bound pairs a prior.outageLoad prior.outage prior.stormMixSensitivity

/-- The FIFO pause mixture has no network slope in its logit. Its
durations and load still depend on the network score. -/
def routeFifoMoments (pi bound : K) (pairs : Nat) : K × K :=
  let two := sAdd s1 s1
  let half := sDiv s1 two
  let phase := fun a => routeMixTerm pi bound pairs a prior.linkLoad prior.linkPause s0
  let starts := sMul queueModulationRatio (sDiv (sAdd (phase half) (phase (sNeg half))) two)
  (routeQueueLoad pi bound pairs prior.linkLoad, starts)

/-- Lower-bound the weighted mean duration by twice the geometric
mean of the two weighted durations. Take the smaller of the resulting
rate and the reciprocal sum at the same route cutoff. -/
def routeOutageStarts (pi bound : K) (pairs : Nat) : K :=
  let two := sAdd s1 s1
  let half := sDiv s1 two
  let terms := sAdd (outageMixTerm pi bound pairs half) (outageMixTerm pi bound pairs (sNeg half))
  sMin (separateOutageStarts pi bound pairs) (sMul queueModulationRatio (sDiv terms two))

/-- A timely pong in this interval is represented in the current
or preceding fresh half, even after another reply has arrived. -/
def headerLookback (p : DerivedParams K) : K := probeWindow p

/-- A timely original must be handed over by its supply deadline.
Convert the remaining capture block and deadline to sender seconds. -/
def handoverDelay (cfg : AlgConfig H R K) (τ : K) : K :=
  let e := sExp maxClockLogRateK
  sMul e (sAdd (sMul e cfg.blockDur) (supplyDeadline cfg.rate cfg.capBlock s0 τ))

def headerAhead (cfg : AlgConfig H R K) (p : DerivedParams K) (τ : K) : K :=
  sMin p.knobs.syncWin (handoverDelay cfg τ)

/-- A single lattice across all admissible header times for this
speaker. Include the left endpoint in the count. -/
def headerSlots (cfg : AlgConfig H R K) (p : DerivedParams K) (d τ : K) : Nat :=
  let length := sAdd (headerLookback p) (headerAhead cfg p τ)
  AlgScalar.floorNat (sDiv length (attemptSpan p d)) + 1

/-- All possible probe slots between the left admission horizon
and one sync window after capture, on the sender clock. -/
def admissionSlots (p : DerivedParams K) (d : K) : Nat :=
  AlgScalar.floorNat (sDiv (sAdd (span p) p.knobs.syncWin) (attemptSpan p d)) + 1

/-- Maximum duration of one source interval transported by a fixed
shift in sender readings. -/
def shiftedPeriod (cfg : AlgConfig H R K) : K :=
  let e := sExp maxClockLogRateK
  sMul (sMul e e) (sDiv e cfg.rate)

/-- If an outage catches an attempt, either the queue drains across
the preceding interval or new work arrives. Moving the interval to a
deterministic time costs one extra shifted period on each side. -/
def exposureAt (cfg : AlgConfig H R K) (width load rate : K) : K :=
  let e := sExp maxClockLogRateK
  let period := shiftedPeriod cfg
  let length := sAdd (sMul e width) (sAdd period period)
  sMul (sMul e e) (sAdd load (sMul rate length))

def slotExposure (cfg : AlgConfig H R K) (p : DerivedParams K) (d load rate : K) : K :=
  exposureAt cfg (attemptSpan p d) load rate

/-- Mean MAC head-of-line work and starts per second on routes
that still need a probe. Both phases use one duration mark, which
is independent of the load and the base round trip. -/
def routeStallMoments (pi bound : K) (pairs : Nat) : K × K :=
  let two := sAdd s1 s1
  let l := prior.stallLoad
  let d := prior.stallDuration
  let score := Transit.gatedMoment pi l.slope bound pairs true
  let work := sMul (sMul prior.stallCap score) (sExp (sAdd l.intercept (sDiv (square l.sd) two)))
  let starts := sMul work (sMul (sDiv s1 d.median) (sExp (sDiv (square d.logSd) two)))
  (work,starts)

/-- Paying for a whole attempt touched by a MAC stall excludes
that source of delay from the unpaid attempts. This switch only
affects the analysis. -/
def legExposure (cfg : AlgConfig H R K) (p : DerivedParams K) (pi d bound : K)
    (pairs : Nat) (stalls : Bool) : K :=
  let outage := slotExposure cfg p d (routeOutageLoad pi bound pairs) (routeOutageStarts pi bound pairs)
  if stalls then
    let (work,starts) := routeStallMoments pi bound pairs
    sAdd outage (slotExposure cfg p d work starts)
  else outage

/-- Price both directed FIFO queues on the same paths as the MAC
and outage bounds. The ping can reach the queue only during the
first tick plus the link deadline if the sending host is timely. -/
def fifoExposure (cfg : AlgConfig H R K) (p : DerivedParams K) (pi d bound : K)
    (pairs : Nat) : K :=
  let (load,rate) := routeFifoMoments pi bound pairs
  let front := exposureAt cfg (replyLag p d) load rate
  let back := slotExposure cfg p d load rate
  sAdd (legExposure cfg p pi d bound pairs true) (sDiv (sAdd front back) (sAdd s1 s1))

/-- When both the sending host and the FIFO are clear at the ping, the
MAC, FIFO and medium on that leg are queried at the send tick. The reply
still needs the full attempt window. Average over the two directions. -/
def sendPairExposure (cfg : AlgConfig H R K) (p : DerivedParams K) (d load rate : K) : K :=
  let front := exposureAt cfg p.tick load rate
  let back := slotExposure cfg p d load rate
  sDiv (sAdd front back) (sAdd s1 s1)

/-- Link portion of the complete screen. Only the outage test still
uses both full windows. The partial screens lack the release guarantee. -/
def releasedExposure (cfg : AlgConfig H R K) (p : DerivedParams K) (pi d bound : K)
    (pairs : Nat) : K :=
  let outage := legExposure cfg p pi d bound pairs false
  let (mac,starts) := routeStallMoments pi bound pairs
  let (fifo,events) := routeFifoMoments pi bound pairs
  sAdd (sAdd outage (sendPairExposure cfg p d mac starts)) (sendPairExposure cfg p d fifo events)

/-- Earliest possible sender clock offset at the reply's physical
deadline. The remote timer wait is nonnegative. -/
def replyDeadlineStart (d : K) : K := sMul (sExp (sNeg maxClockLogRateK)) d

/-- At the sender only the ping time and the reply deadline need an
empty queue. Pay for the two windows separately or cover the whole
attempt once when the extra initial backlog charge would cost more. -/
def senderHostExposure (cfg : AlgConfig H R K) (p : DerivedParams K) (d load rate : K) : K :=
  let late := sMax s0 (sSub (attemptSpan p d) (replyDeadlineStart d))
  sMin (slotExposure cfg p d load rate)
    (sAdd (exposureAt cfg p.tick load rate) (exposureAt cfg late load rate))

/-- The responding host still needs the whole attempt. The sender
can ignore pauses between sending the ping and checking the reply. -/
def hostPairExposure (cfg : AlgConfig H R K) (p : DerivedParams K) (d load rate : K) : K :=
  sDiv (sAdd (senderHostExposure cfg p d load rate) (slotExposure cfg p d load rate))
    (sAdd s1 s1)

def hostExposure (cfg : AlgConfig H R K) (p : DerivedParams K) (d : K) : K :=
  let (load,starts) : K × K := hostPauseMoments
  hostPairExposure cfg p d (sMul queueModulationRatio load) (sMul queueModulationRatio starts)

/-- Work and starts of a storm queue. Its score affects the load,
the durations and the odds of choosing the first duration. Integrate
each sign separately, with the same route event as the probe. -/
def stormMoments (cap : K) (score : K → K) (l : Unisono.Spec.Logit K)
    (d : Unisono.Spec.Durations K) : K × K :=
  let two := sAdd s1 s1
  let half := sDiv s1 two
  let work := sMul (sMul cap (score l.slope))
    (sExp (sAdd (sAdd l.intercept s1) (sDiv (squared l.sd) two)))
  let phase (a : K) :=
    let slope := sSub (sSub l.slope d.slope) (sMul a prior.stormMixSensitivity)
    mixedQueueTerm cap (score slope) a l d
  let starts := sDiv (sAdd (phase half) (phase (sNeg half))) two
  (sMul queueModulationRatio work, sMul queueModulationRatio starts)

def mediumMoments (pi bound : K) (pairs : Nat) : K × K :=
  stormMoments prior.hostLoadCap (fun a => Transit.gatedMoment pi a bound pairs false)
    prior.mediumLoad prior.mediumStorm

def channelMoments : K × K :=
  stormMoments prior.channelLoadCap (fun a => sExp (sDiv (squared a) (sAdd s1 s1)))
    prior.channelLoad prior.channelStorm

/-- Upper bound on the probability that the base round trip fits.
Use both sides of the Gaussian tail estimate and the zero-order
moment on the admitted routes. -/
def routePass (pi bound : K) (pairs : Nat) : K :=
  if AlgScalar.lt s0 bound then
    sMin s1 (sMin (sSub s1 (longRttMass pi bound pairs))
      (Transit.gatedMoment pi s0 bound pairs false))
  else s0

/-- The OS envelope uses only OS coordinates, even though actual
host work also depends on the local medium. -/
def routeHostMoments (pi bound : K) (pairs : Nat) : K × K :=
  let mass := routePass pi bound pairs
  let (w,r) : K × K := hostPauseMoments
  (sMul mass (sMul queueModulationRatio w), sMul mass (sMul queueModulationRatio r))

def routeChannelMoments (pi bound : K) (pairs : Nat) : K × K :=
  let mass := routePass pi bound pairs
  let (w,r) : K × K := channelMoments
  (sMul mass w, sMul mass r)

/-- Extra exposure per leg. Medium storms are sampled at departure.
The shared channel is sampled at sender reference time. If a leg has
enough time for propagation, that time is still inside the attempt,
so one channel window covers both legs. -/
def stormExposureWith (cfg : AlgConfig H R K) (p : DerivedParams K) (pi d bound : K)
    (pairs : Nat) (ch : K × K) : K :=
  let (work,starts) := mediumMoments pi bound pairs
  sAdd (sendPairExposure cfg p d work starts) (sDiv (slotExposure cfg p d ch.1 ch.2) (sAdd s1 s1))

def stormExposure (cfg : AlgConfig H R K) (p : DerivedParams K) (pi d bound : K)
    (pairs : Nat) : K :=
  stormExposureWith cfg p pi d bound pairs channelMoments

/-- Charge both hosts and all storm windows only on routes that
survive the round-trip test. Medium moments already include it. -/
def survivingExposure (cfg : AlgConfig H R K) (p : DerivedParams K) (pi d bound : K)
    (pairs : Nat) : K :=
  let (w,r) := routeHostMoments pi bound pairs
  sAdd (hostPairExposure cfg p d w r)
    (stormExposureWith cfg p pi d bound pairs (routeChannelMoments pi bound pairs))

/-- Keep m attempts with no link outage. If fewer exist, at least
N-m+1 slots are affected. The same slot may occur in many overlapping
intervals, so charge it once in the entire admission history. -/
def blockedShare (cfg : AlgConfig H R K) (p : DerivedParams K) (d load rate : K) (slots m : Nat) : K :=
  let leg := slotExposure cfg p d load rate
  let all := sMul (AlgScalar.ofNat slots) (sAdd leg leg)
  sMin s1 (sDiv all (AlgScalar.ofNat (attempts p d - m + 1)))

/-- On the remaining histories select slots before inspecting private
packet draws. Only possible interval starts need a union bound. -/
def selectedRisk (slots : Nat) (z : K) (m k : Nat) (floor : Option K := none) : K :=
  let tail := quietTail (trialRisk (.screen z floor)) m k
  sMin s1 (sMul (AlgScalar.ofNat slots) tail)

/-- One group covers trim+1 successive interval starts. Its common
part has n-trim slots. Include the final partial group. -/
def startGroups (slots n trim : Nat) : Nat :=
  (slots - n) / (trim + 1) + 1

/-- If the first and last groups each see at least t of a affected
slots, they share at least 2t-a. This bounds how far apart their
common parts can be. -/
def crowdedGroups (groups width trim a t : Nat) : Nat :=
  if a < t+t then min groups ((width + a - (t+t)) / (trim+1) + 1) else groups

/-- Sum the increments of the private tail. The increment at t can
only occur in groups containing at least t affected slots. -/
def layerPrice (count : Nat → Nat) (tail : Nat → K) : Nat → K
  | 0 => sMul (AlgScalar.ofNat (count 0)) (tail 0)
  | t+1 => sAdd (layerPrice count tail t)
      (sMul (AlgScalar.ofNat (count (t+1))) (sSub (tail (t+1)) (tail t)))

def overlapRisk (slots n : Nat) (q : K) (a k trim : Nat) : K :=
  let b := min trim n
  let groups := startGroups slots n b
  let width := n-b
  let count := crowdedGroups groups width b a
  let tail (t : Nat) := quietTail q (width-t) k
  sMin s1 (layerPrice count tail a)

/-- Neighboring tests add at most one trial. Charge the last tail
in full and only the fraction 1-q on each preceding tail. This also
applies when the tests visit slots out of chronological order. -/
def scanPrice (count : Nat → Nat) (q : K) (n a : Nat) : K :=
  let tail (t : Nat) := quietTail q (n-t) 0
  sMin s1 (sAdd (sMul (sSub s1 q) (layerPrice count tail a)) (sMul q (tail a)))

def scanRisk (slots n : Nat) (q : K) (a : Nat) : K :=
  scanPrice (crowdedGroups (slots - n + 1) n 0 a) q n a

/-- All three prices bound the same event on a fixed set of queue
hits. Sliding applies when one quiet slot would suffice. -/
def intervalRisk (slots n : Nat) (z : K) (a k : Nat) (floor : Option K) (trim : Option Nat) : K :=
  let simple := selectedRisk slots z (n-a) k floor
  match trim with
  | none => simple
  | some b =>
    let q := trialRisk (.screen z floor)
    let grouped := overlapRisk slots n q a k b
    sMin simple (if k = 0 then sMin grouped (scanRisk slots n q a) else grouped)

/-- The same lattice is used for all starts in one history. A row of
the probability bound for every possible number of exposed slots
allows one price per exposure, including on partially blocked paths. -/
structure ExposureLine (K : Type) where
  base : K
  slope : K

def ExposureLine.cost (line : ExposureLine K) (affected : Nat) : K :=
  sAdd line.base (sMul line.slope (AlgScalar.ofNat affected))

/-- Smallest nonnegative slope through a prescribed intercept that
dominates all the rows from one through a. -/
def coverSlope (base : K) (risk : Nat → K) : Nat → K
  | 0 => s0
  | a+1 => sMax (coverSlope base risk a)
      (sDiv (sSub (risk (a+1)) base) (AlgScalar.ofNat (a+1)))

/-- With m ≤ n, retain the packet allowance for m of the n guaranteed
attempts as a lower limit on the intercept. With m > n no such subset
exists, so use the actual zero-exposure interval bound. In both cases
the slope covers every possible number of obstructed attempts. -/
def exposureLineFor (n : Nat) (z : K) (slots m k : Nat)
    (floor : Option K := none) (trim : Option Nat := none) : ExposureLine K :=
  let risk (a : Nat) := intervalRisk slots n z a k floor trim
  let prior := if m ≤ n then selectedRisk slots z m k floor else s0
  let base := sMax prior (risk 0)
  ⟨base, coverSlope base risk n⟩

def exposureLine (p : DerivedParams K) (d z : K) (slots m k : Nat)
    (floor : Option K := none) (trim : Option Nat := none) : ExposureLine K :=
  exposureLineFor (attempts p d) z slots m k floor trim

/-- Increase the required number of other failures when the same
price covers a stronger test. The original k is always a candidate. -/
def raiseTest (budget : K) (risk : Nat → K) (k : Nat) : Nat → Nat
  | 0 => k
  | j+1 => if AlgScalar.le (risk (k+j+1)) budget then k+j+1 else
      raiseTest budget risk k j

def exposureTestFor (n : Nat) (z : K) (line : ExposureLine K) (slots k a : Nat)
    (floor : Option K := none) (trim : Option Nat := none) : Nat :=
  raiseTest (line.cost a) (fun t => intervalRisk slots n z a t floor trim) k (n - a - k)

def exposureTest (p : DerivedParams K) (d z : K) (line : ExposureLine K) (slots k a : Nat)
    (floor : Option K := none) (trim : Option Nat := none) : Nat :=
  exposureTestFor (attempts p d) z line slots k a floor trim

/-- Bound on the mean combined payment for the link queues and the
packet draws. The input is the per-direction exposure bound. -/
def combinedShare (slots : Nat) (leg : K) (line : ExposureLine K) : K :=
  let touches := sMul (AlgScalar.ofNat slots) (sAdd leg leg)
  sMin s1 (sAdd line.base (sMul line.slope touches))

/-- Charge the time either directed outage queue spends draining in
the admission history. A continuous outage of length gap uses up the
whole charge, even if the affected direction changes during it. -/
def sustainedShare (cfg : AlgConfig H R K) (p : DerivedParams K) (r : Fin R) (gap load : K) : K :=
  if cfg.host r = cfg.sender then s0 else
    if AlgScalar.lt s0 gap then
      let leg := sMul (historyDuration cfg p) load
      sMin s1 (sMul (sDiv s1 gap) (sAdd leg leg))
    else s1

/-- Exponential bound on the chance that any regime in the window
allows an ordinary drop despite a private uniform of at least exp(-z).
The modulation of the drop logit is at most one. The two directions
have separate switch processes but share the network score. -/
def dropWindowRisk (pi bound width z β : K) : K :=
  let law := prior.drop
  let two := sAdd s1 s1
  let exposure := sExp (sMul β (sAdd (sAdd law.intercept s1) z))
  let marks := sExp (sDiv (square (sMul β law.sd)) two)
  let count := (regimeCountMoments prior.linkSwitchRate width).1
  let mass := sMul two (admittedNetExpUpper pi (sMul β law.slope) bound)
  let leg := sMul (sMul (sMul exposure marks) count) mass
  sMin s1 (sAdd leg leg)

/-- Variance of a Gaussian score subtracted from γ times the log
round trip. The two share a network score. Noise is a variance in
addition to the network contribution. -/
def projectedVariance (slope noise γ : K) : K :=
  let response := sMul γ prior.rtt.slope
  let net := sSub response slope
  let route := sMul response prior.routeRtt
  let residual := sMul γ prior.rtt.logSd
  sAdd (sAdd (sMul (square net) networkVariance) noise)
    (sAdd (square route) (square residual))

/-- Direction for a joint Gaussian tail. Here x is the centered
adverse threshold and y is the log RTT cutoff relative to its median.
Use the interior stationary point when both coefficients are positive. -/
def projectedDirection (slope noise x y : K) : K :=
  let covariance := sMul (sMul slope prior.rtt.slope) networkVariance
  let u := sNeg (sAdd (sMul x rttLogVariance) (sMul y covariance))
  let v := sNeg (sAdd (sMul y (projectedVariance slope noise s0)) (sMul x covariance))
  if AlgScalar.lt s0 u then sMax s0 (sDiv v u) else s0

def dropVariance (γ : K) : K :=
  projectedVariance prior.drop.slope (square prior.drop.sd) γ

def dropDirection (x y : K) : K :=
  projectedDirection prior.drop.slope (square prior.drop.sd) x y

/-- Two possible winning endpoints and two directed links. Cover
every regime encountered during the release window. -/
def projectedRisk (pi bound width slope noise x : K) : K :=
  if AlgScalar.le bound s0 then s0 else
    let y := sLog (sDiv bound prior.rtt.median)
    let γ := projectedDirection slope noise x y
    let cutoff := sDiv (sAdd x (sMul γ y)) (AlgScalar.sqrt (projectedVariance slope noise γ))
    let tail := normalCdfUpper pi cutoff
    let count := (regimeCountMoments prior.linkSwitchRate width).1
    let leg := sMul count (sAdd tail tail)
    sMin s1 (sAdd leg leg)

/-- A large drop logit and a short RTT at the same endpoint imply a
single Gaussian tail event. -/
def dropNormalRisk (pi bound width z : K) : K :=
  projectedRisk pi bound width prior.drop.slope (square prior.drop.sd)
    (sAdd (sAdd prior.drop.intercept s1) z)

/-- One allowance per direction for beacon buffering. The log period
persists while the amplitude innovation changes across regimes. -/
def beaconRisk (pi bound width allowance : K) : K :=
  let law := prior.beaconLoad
  let period := prior.beaconPeriod
  let noise := sAdd (square law.sd) (square period.logSd)
  let x := sAdd (sAdd law.intercept (sLog prior.beaconCap))
    (sSub (sLog period.median) (sLog allowance))
  projectedRisk pi bound width law.slope noise x

/-- A logit ceiling can reduce the private uniform cutoff. With
no ceiling the physical cap covers all regimes. -/
def noRetryFloor (ceiling : Option K) : K :=
  match ceiling with
  | none => prior.failureCap
  | some h => sMul prior.failureCap (sigmoidK h)

/-- Only the proof chooses this test. A limited test permits up to
the specified number of retries. Its uniform cutoff is the same product
of failure probabilities used in the packet kernel. -/
inductive RetryScreen (K : Type) where
  | exhaustion
  | clear (ceiling : Option K)
  | limited (retries : Nat) (ceiling : Option K)

def RetryScreen.floor : RetryScreen K → Option K
  | .exhaustion => none
  | .clear h => some (noRetryFloor h)
  | .limited j h => some (retrySteps sMul sAdd AlgScalar.lt s0 s1
      (noRetryFloor h) s0 (min j prior.retryLimit)).1

def RetryScreen.ceiling : RetryScreen K → Option K
  | .exhaustion => none
  | .clear h | .limited _ h => h

/-- Worst backoff on a clear leg after paying the private tail
and any excess of the failure logit. -/
def RetryScreen.backoff (test : RetryScreen K) (z : K) : K :=
  macRetryBackoffK (noRetryFloor test.ceiling) (macCut (.screen z test.floor))

/-- One charge for any link regime with a high failure probability
on a clear path. Keep dependence on the round-trip gate. -/
def failureRisk (pi gate width : K) (ceiling : Option K) : K :=
  match ceiling with
  | none => s0
  | some h =>
    let drift := sAdd (AlgScalar.abs prior.linkFailureMod) (AlgScalar.abs prior.channelFailureMod)
    let x := sSub (sAdd prior.failure.intercept drift) h
    projectedRisk pi gate width prior.failure.slope (square prior.failure.sd) x

/-- Remaining round-trip time after propagation, both interfaces,
and both beacon waits. -/
def afterBeacons (d t reserve allowance : K) : K :=
  sSub (interfaceRoom d t reserve) (sAdd allowance allowance)

/-- Delay coefficients before applying the mark ceiling, private
packet cutoff and retry multiplier. -/
structure DelayTerms (K : Type) where
  level : K
  route : K
  packet : K
  backoff : K

/-- The two directions share a single count of candidate marks.
Both sets of coefficients include the same RTT indicator. -/
structure DelayWindow (K : Type) where
  arrivals : K
  first : DelayTerms K
  rms : DelayTerms K

/-- First moment of an exposure at a single endpoint. -/
def exposureMean (a : Unisono.Spec.Exposure K) : K :=
  let v := sAdd (square a.logSd) (sMul (square a.slope) networkVariance)
  sMul a.median (sExp (sDiv v (sAdd s1 s1)))

/-- A send uses one regime per scale. For the squared jitter and
retry envelopes, sum squared scales over the window with doubled
Gaussian tilts. Only the first moment of the regime count enters.
The route bound still uses the second moment for accumulated jumps. -/
def delayTerms (pi gate width : K) (pairs : Nat) (second : Bool) : DelayTerms K :=
  let two := sAdd s1 s1
  let tilt := fun x => if second then sMul two x else x
  let power := fun x => if second then square x else x
  let norm := fun x => if second then AlgScalar.sqrt x else x
  let count := fun law =>
    let n := regimeCountMoments law width
    if second then n.2 else n.1
  let link := (regimeCountMoments prior.linkSwitchRate width).1
  let host := (regimeCountMoments prior.hostSwitchRate width).1
  let routeCount := count prior.linkSwitchRate
  let base := fun (a : Unisono.Spec.Exposure K) =>
    sMul (power a.median) (sExp (sDiv (square (tilt a.logSd)) two))
  let moment := fun (a : Unisono.Spec.Exposure K) winner =>
    Transit.gatedMoment pi (tilt a.slope) gate pairs winner
  let amp := fun a => sMul (sMul (base a) routeCount) (moment a true)
  let d := prior.directionWander
  let shift := sMul (tilt d.slope) prior.routeDirection
  let shifted := directionGate gate shift
  let dir := sMul (sExp (sDiv (square shift) two))
    (sMul (sMul (base d) routeCount) (Transit.gatedMoment pi (tilt d.slope) shifted pairs true))
  let jumps := tilt (count prior.routeRate)
  let path := sAdd (sAdd (amp prior.pairWander) dir) (sMul (amp prior.routeJump) jumps)
  let route := if second then AlgScalar.sqrt (sMul (sAdd two s1) path) else path
  let vol := jitterVolatility (if second then two else s1)
  let hostScale := norm (sMul (sMul (sMul (base prior.hostJitter) vol) host)
    (moment prior.hostJitter false))
  let variableScale := fun a => norm (sMul (sMul (sMul (base a) vol) link) (moment a true))
  let retry := norm (sMul (sMul (base prior.retrySlot) link) (moment prior.retrySlot true))
  let perLeg := sAdd (sAdd hostScale hostScale) (variableScale prior.linkJitter)
  ⟨sMul two perLeg, sMul two route, sMul two (variableScale prior.packetJitter), sMul two retry⟩

/-- Expected number of marks in one direction, integrated only over
paths passing the propagation test. Each process already has one
mark at the start. The two hosts and the directed link have different
joint moments with the same round trip. -/
def redrawsPerLeg (pi gate width : K) (pairs : Nat) : K :=
  let mass := Transit.gatedMoment pi s0 gate pairs false
  let host := sAdd mass (sMul width (Transit.amplitude pi gate pairs false prior.hostRedraw))
  let link := sAdd mass (sMul width (Transit.amplitude pi gate pairs true prior.linkRedraw))
  sAdd (sAdd host host) link

def delayWindow (pi gate width : K) (pairs : Nat) : DelayWindow K :=
  let n := redrawsPerLeg pi gate width pairs
  ⟨sAdd n n,
    delayTerms pi gate width pairs false, delayTerms pi gate width pairs true⟩

def DelayWindow.markRisk (a : DelayWindow K) (x : K) : K :=
  sMul a.arrivals (sExp (sNeg x))

def DelayTerms.total (a : DelayTerms K) (x z retry : K) : K :=
  sAdd (sAdd (sMul x a.level) a.route)
    (sMul z (sAdd a.packet (sMul retry a.backoff)))

/-- Charge exceptional marks once. Both moment estimates cover the
same overrun on the remaining paths. -/
def DelayWindow.risk (a : DelayWindow K) (room x z retry : K) : K :=
  if AlgScalar.lt s0 room then
    let first := sDiv (a.first.total x z retry) room
    let second := square (sDiv (a.rms.total x z retry) room)
    sMin s1 (sAdd (a.markRisk x) (sMin first second))
  else s1

/-- Cost of high drop probabilities on routes still needed for
admission. The two RTT cutoffs are imposed on the same static path. -/
def dropShare (cfg : AlgConfig H R K) (p : DerivedParams K) (r : Fin R)
    (pi delay cut z β : K) : K :=
  if cfg.host r = cfg.sender then s0 else
    let bound := sMin delay cut
    let width := releaseWindow cfg p delay
    sMin (dropWindowRisk pi bound width z β) (dropNormalRisk pi bound width z)

/-- On routes with an elevated drop probability, try a stricter
private packet test. Charge the rarest routes in full, and the
remaining exposure only when that second test fails. Both the
exposure and the duration of a frame are unchanged by fresh
packet draws. -/
def screenedDropShare (cfg : AlgConfig H R K) (p : DerivedParams K) (r : Fin R)
    (pi delay cut z β y α : K) (k : Nat) (width : Nat := 0) : K :=
  let exposed := dropShare cfg p r pi delay cut z β
  let rare := dropShare cfg p r pi delay cut y α
  let noisy := noiseRisk cfg p r delay (.repeated y k width)
  sMin exposed (sAdd rare (sMul noisy exposed))

def noiseEnergy (cfg : AlgConfig H R K) (p : DerivedParams K) (r : Fin R)
    (z : K → K) (ds : List K) : K :=
  charges cfg p r (fun d => noiseRisk cfg p r d (.ordinary (z d))) ds

/-- Second moment used to price the shared clock error. The last term
covers failures of both histories on frames with a listening pair. -/
def scheduledMoment (cfg : AlgConfig H R K) (p : DerivedParams K) (pi : K) (pairs : Nat)
    (ds : Fin R → List K) (z : Fin R → K → K) (remaining : K) : K :=
  sAdd (speakerMean fun j => knownEnergy cfg p j pi pairs (ds j))
    (sAdd (speakerMean fun j => noiseEnergy cfg p j (z j) (ds j)) remaining)

/-- The residual includes the oscillator drift and both device readings.
Its prior allowance requires no arrival or coverage estimate. -/
def base (cfg : AlgConfig H R K) (p : DerivedParams K) : K :=
  speakerMean fun r => square (sAdd (syncRadius cfg p)
    (sMul (sExp maxClockLogRateK) (timingFrameRms cfg p r s1 s0)))

/-- Lower radius for converting a squared clock excess to a time excess.
Use the smallest remote intercept up to the admission budget. A sample
period keeps the denominator positive even for a degenerate grid. -/
def guardFloor (cfg : AlgConfig H R K) (p : DerivedParams K) (pairs : Nat)
    (ds : Fin R → List K) : K :=
  let lo := (List.finRange R).foldr (fun j b =>
    if cfg.host j = cfg.sender then b else sMin (gridIntercept cfg p j pairs (ds j)) b)
    p.syncBudget
  sMax (sDiv s1 cfg.rate) lo

/-- Include the deterministic sync radius before taking the path moment.
Only the terms linear in the path change. The local clock error is zero. -/
def guardedEnergy (cfg : AlgConfig H R K) (p : DerivedParams K) (r : Fin R)
    (pi : K) (pairs : Nat) (ds : List K) (b : K) : K :=
  let g := syncRadius cfg p
  if cfg.host r = cfg.sender then square g else
    let a := sAdd g (sMax b (gridIntercept cfg p r pairs ds))
    let u := sSub (gridSlope pairs) (sDiv s1 (sAdd s1 s1))
    directionalMoment a u (splitDeviationUpper pi pairs)
      (rttMeanUpper pi pairs) (truncatedRttSqUpper pi (exclusionThreshold p) pairs)
      (staticOffsetSqUpper pi (exclusionThreshold p) pairs)

/-- Clock energy beyond the path allowance also pays for its mixed
term with the deterministic radius. No independence assumption. -/
def guardFactor (g b : K) : K := sAdd s1 (sDiv g b)

/-- Per-path radius already paid by guardedEnergy. Both path inputs
are zero beyond the admission ceiling. This is for accounting only. -/
def guardPath (b intercept slope rtt offset : K) : K :=
  let u := sSub slope (sDiv s1 (sAdd s1 s1))
  sAdd (sAdd (sMax b intercept) (sMul u rtt)) (AlgScalar.abs offset)

/-- The listening share multiplies the squared clock width. The common
tolerance is added in seconds before squaring. -/
def guardUsage (g share energy : K) : K :=
  square (sAdd g (AlgScalar.sqrt (sMul share energy)))

/-- Pool the paid path budgets on a single frame. Express the remaining
cost in the units used by the existing packet and receiver caps. -/
def guardExcess (g b used paid : K) : K :=
  sDiv (uncoveredEnergy used paid) (guardFactor g b)

def guardedMoment (cfg : AlgConfig H R K) (p : DerivedParams K) (pi : K)
    (pairs : Nat) (ds : Fin R → List K) (excess : K) : K :=
  let b := guardFloor cfg p pairs ds
  sAdd (speakerMean fun j => guardedEnergy cfg p j pi pairs (ds j) b)
    (sMul (guardFactor (syncRadius cfg p) b) excess)

/-- Once the guard is included in the path moment, only oscillator
drift and the two device readings need a separate RMS bound. -/
def deviceBase (cfg : AlgConfig H R K) (p : DerivedParams K) : K :=
  speakerMean fun r => square
    (sMul (sExp maxClockLogRateK) (timingFrameRms cfg p r s1 s0))

end ProbeGrid

namespace Readout

/-- Offline only. Subtract the signed error in the correction applied
to this slot, relative to the clock offset at its request. The true
offset is a target for estimation and never part of the receiver view. -/
@[inline] def requestShift (rate : K) (k : Nat) (sp : K × K) (orig offset : K) : K :=
  let est := sAdd sp.1 (sMul sp.2 (sMul (AlgScalar.ofNat k) (sDiv s1 rate)))
  let localRead := sAdd orig (sDiv (AlgScalar.ofNat k) rate)
  sSub offset (sSub est localRead)

/-- Only relative drift between the callback and the last output
can move the offset during a block. A local clock cancels exactly. -/
def requestDrift (cfg : AlgConfig H R K) (r : Fin R) : K :=
  if cfg.host r = cfg.sender then s0 else
    sMul ProbeBand.drift (sMul ProbeBand.stretch (sAdd (cfg.speakerLead r) (cfg.outBlockDur r)))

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

/-- Split the two quadratic terms at independent positive ratios.
Only the RMS device bound is needed for this fixed part. -/
def deviceCharge (c : EvalWeights K) (a b rms : K) : K :=
  sAdd (sAdd (sMul c.sync (ProbeBand.fixedPart a (square rms))) (sMul c.latency rms))
    (sMul c.tracking (ProbeBand.fixedPart b (square rms)))

/-- The remaining price is linear in the three accrued receiver terms.
Keep it on the same history as the service credit, including zero
charges for uncovered source frames. -/
def readingCharges (c : EvalWeights K) (a b spread delay tracking : K) : K × K × K :=
  (sMul (sMul c.sync (ProbeBand.receiverPart a s1)) spread,
   sMul c.latency delay,
   sMul (sMul c.tracking (ProbeBand.receiverPart b s1)) tracking)

/-- Divide each individual timing price among the other speakers.
These are offline prices for a room with at least two speakers. -/
structure PairPrice (K : Type) where
  sync : K
  latency : K
  tracking : K

def pairPrice (c : EvalWeights K) (a b : K) (n : Nat) : PairPrice K :=
  let r := AlgScalar.ofNat (max 1 n)
  let count := sMul r (AlgScalar.ofNat (max 1 (n-1)))
  let s := sMul c.sync (ProbeBand.receiverPart a s1)
  let t := sMul c.tracking (ProbeBand.receiverPart b s1)
  ⟨sDiv s (sMul r r), sDiv c.latency count, sDiv t count⟩

/-- Intersect the original and shifted intervals before allowing
for the device errors. Keep the lower endpoint if they are disjoint.
The same device allowance suffices for the distance to this point. -/
def delayRange (raw shifted : K × K) : K × K :=
  let lo := sMax (sSub raw.1 raw.2) (sSub shifted.1 shifted.2)
  let hi := sMin (sAdd raw.1 raw.2) (sAdd shifted.1 shifted.2)
  (lo, sMax lo hi)

@[inline] def PairPrice.single (q : PairPrice K) (target x : K) : K :=
  sAdd (sMul q.latency (sMax s0 x)) (sMul q.tracking (square (sSub x target)))

@[inline] def PairPrice.joint (q : PairPrice K) (target x y : K) : K :=
  sAdd (sMul q.sync (square (sSub x y))) (sAdd (q.single target x) (q.single target y))

/-- Maximum combined price for this pair. An absent speaker incurs
no charge but still receives its share of the other speaker's cost. -/
def PairPrice.worst (q : PairPrice K) (target : K) :
    Option (K × K) → Option (K × K) → K
  | none, none => s0
  | some (l,h), none | none, some (l,h) => sMax (q.single target l) (q.single target h)
  | some (l,h), some (m,k) =>
    sMax (sMax (q.joint target l m) (q.joint target l k))
      (sMax (q.joint target h m) (q.joint target h k))

/-- For two speakers playing the same frame, separate the squared
difference between estimated delays from the squared error in that
difference. The signed cross term can cancel either charge. -/
def pairParts (observed predicted : K) : K × K × K :=
  let err := sSub observed predicted
  let cross := sMul predicted err
  (square predicted, square err, sAdd cross cross)

/-- Only the predictable part of the error can interact with the
difference between the receivers' estimates. The last argument is
the squared calibration error, bounded by the total squared error. -/
def pairCeiling (control error calibration : K) : K :=
  sAdd (sAdd control error) (sMul (sAdd s1 s1) (AlgScalar.sqrt (sMul control calibration)))

end Readout

/-- Fastest possible capture minus the minimum source advance if
all outputs play at the slowest allowed pace and device clock. -/
def restartSkipRate (rate u m : K) : K :=
  sMul m (captureDeficit rate u)

/-- The source advance lost at a muted slot can reappear as extra
skips when playback resumes. -/
def skipPerMute (u m : K) : K := sMul m (sSub s1 u)

/-- Bound forward skips from consecutive issued positions. Subtract
the slots already priced as silent. Reserve up to u of the fractional
advance for a possible erasure. An ordinary speed-limited step is free. -/
def commandSkip (u x y : K) (gap : Nat) : K :=
  let advance := sSub (sSub y x) s1
  let whole := (AlgScalar.floorInt advance - (gap : Int)).toNat
  sMax (AlgScalar.ofNat whole) (sSub (sSub advance (AlgScalar.ofNat gap)) u)

/-- Removing a position can join two steps. Each contributes at
most u uncharged frames to the combined advance. -/
def erasedSkipPrice (u m : K) : K := sMul m (sAdd u u)

/-- Late outputs form a prefix within each callback. Erasing several
consecutive commands joins adjacent edges. Reserve one speed allowance
per late slot and one extra for the first late slot of each block. -/
def blockSkipPrice (u m late first : K) : K :=
  sMul (sMul m u) (sAdd late first)

/-- Extra price per mute beyond the command predictor. The predictor
already charges the missed sample. -/
def forecastExtra (rate u : K) (c : EvalWeights K) : K :=
  sAdd (skipPerMute u c.missed) (sDiv (stepPrice rate u c) (sAdd (sAdd s1 s1) s1))

/-- One muted output can end one run and close the last continuous
pair before it. The corresponding speed change spans at least three
device periods. Uninterrupted triples have a separate rate. -/
def mutePrice (rate u : K) (c : EvalWeights K) : K :=
  sAdd (sAdd c.missed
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
