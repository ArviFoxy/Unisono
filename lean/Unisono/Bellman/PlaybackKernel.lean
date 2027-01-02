-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Kernel

/-!
# Clock and motion allowances at playback

The clock plan and the reference intervals are analysis choices.
The receiver never reads them.
-/
@[expose] public section
namespace Unisono.Solutions.Tight.Bellman.ProbeGrid
open Unisono.Spec.UnifiedWorldKernel Unisono.Spec.TraceObjectives
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel

variable {H : Type} {R : Nat} [DecidableEq H]
  {K : Type} [WorldScalar K] [prior : Unisono.Spec.WorldPrior K]

/-- Amount by which the sender history must precede capture.
Extending the probe test further into the active half requires
moving the capture anchor earlier by the same duration. -/
def advance (cfg : AlgConfig H R K) (p : DerivedParams K) (r : Fin R) (width : K) : K :=
  let e := sExp maxClockLogRateK
  sSub (sAdd (sAdd (sMul e (sDiv e cfg.rate)) (outputSyncAge cfg p r))
    (playbackWindow p width)) p.knobs.syncWin

/-- Latest sender reading relative to capture N frames earlier
when the guard's timestamp error is at most b seconds. -/
def latest (cfg : AlgConfig H R K) (p : DerivedParams K) (N : Nat) (b : K) : K :=
  let e := sExp maxClockLogRateK
  sAdd (sMul e (sMul e (sDiv (AlgScalar.ofNat N) cfg.rate)))
    (sMul e (sAdd (guardSeconds p) b))

/-- Admission searches a whole synchronization window ahead. At
playback, only slots through the latest possible sender reference can
affect the played sample. The calculation can always use the full
window by taking an upper limit of at least one sync window. -/
def playbackSlots (p : DerivedParams K) (d limit : K) : Nat :=
  let width := sAdd (span p) (sMin p.knobs.syncWin limit)
  AlgScalar.floorNat (sDiv width (attemptSpan p d)) + 1

/-- Reuse the same physical costs when changing the proof's history
length and retry test. The route cutoff applies to all of them. -/
structure PlaybackExposure (K : Type) where
  tail : K
  drop : K
  leg : K
  nic : K
  beacon : K

def playbackExposure (cfg : AlgConfig H R K) (p : DerivedParams K) (r : Fin R)
    (pi d gate z β reserve allowance : K) (pairs order : Nat) : PlaybackExposure K :=
  ⟨Transit.routeTail pi gate pairs, dropShare cfg p r pi d gate z β,
    sAdd (releasedExposure cfg p pi d gate pairs) (survivingExposure cfg p pi d gate pairs),
    interfaceRisk pi gate reserve order, beaconRisk pi gate (releaseWindow cfg p d) allowance⟩

/-- Charge propagation once per remote path. The probability of
exceptional retry odds still uses the full release window. -/
def playbackRoute (cfg : AlgConfig H R K) (p : DerivedParams K) (r : Fin R)
    (pi d gate limit : K) (a : PlaybackExposure K) (retry : RetryScreen K)
    (line : ExposureLine K) : K :=
  if cfg.host r = cfg.sender then s0 else
    let queues := combinedShare (playbackSlots p d limit) a.leg line
    sAdd a.tail (sAdd (sAdd (sAdd (sAdd a.drop queues) a.nic) a.beacon)
      (failureRisk pi gate (releaseWindow cfg p d) retry.ceiling))

/-- The shift preserves frame counts. A slow capture interval can
replace a fast one, so convert duration with the clock-rate ratio. -/
def playbackMoment (fixed extra routes delays : K) : K :=
  let e := sExp maxClockLogRateK
  sAdd fixed (sMul extra (sMul (sMul e e) (sAdd (sMax s0 routes) (sMax s0 delays))))

/-- One increment of the squared radius. The timestamp error is
measured at playback, so only failures on the earlier capture grid
incur the clock-rate ratio. -/
def playbackLayer (extra margin rms routes delays : K) : K :=
  playbackMoment (sMul (sDiv extra (square margin)) (square rms)) extra routes delays

/-- Keep the cutoff times probability as a fallback when the Gaussian
moment bound is less accurate, including coarse CDF resolutions. -/
def shortTrip (pi gate : K) (pairs : Nat) : K :=
  sMin (sMul gate (routePass pi gate pairs)) (Transit.gatedRttMean pi gate pairs)

/-- The shorter direction takes at most half the round trip. Remove
the savings attributable to short routes before crediting long ones. -/
def tailSaving (fixed shortMean saved : K) : K :=
  sMax s0 (sSub saved (sMul fixed shortMean))

/-- Only the last failed test falls back to the admission radius.
Keep its starting radius in full, including the reserve for unplayed
frames. The static route event needs no shift of capture durations. -/
def finalRoute (cfg : AlgConfig H R K) (p : DerivedParams K) (r : Fin R)
    (pi d gate : K) (pairs : Nat) : K :=
  if cfg.host r = cfg.sender then s0 else
    let fixed := radius cfg p r p.syncBudget
    let start := radius cfg p r (exchangePrice p d)
    let limit := sMax gate (baseRttCeiling p.syncBudget p.knobs.maxReplyLag)
    let saved := gatedClockSaving pi fixed start limit pairs
    let credit := tailSaving fixed (shortTrip pi gate pairs) saved
    let gross := sMul (increment cfg p r d []) (Transit.routeTail pi gate pairs)
    sMax s0 (sSub gross (sMul (square (sExp maxClockLogRateK)) credit))

/-- Price the clock failure on short routes and the remaining
static charge on longer routes. The two route events are disjoint. -/
def finalLayer (extra margin rms routes delays tail remaining : K) : K :=
  sAdd (playbackLayer extra margin rms (sSub routes tail) delays) remaining

/-- RMS error for one speaker, including frames played by that speaker alone.
The deadline moment already includes the clock stretch. Add device and
drift errors once, and retain the admission bound if it is cheaper. -/
def playbackReadRms (cfg : AlgConfig H R K) (p : DerivedParams K) (c : EvalWeights K)
    (pi : K) (pairs : Nat) (r : Fin R) (moment : K) : K :=
  let device := sMul (sExp maxClockLogRateK) (timingFrameRms cfg p r s1 s0)
  sMin (lateRms cfg p c pi pairs r) (sAdd device (AlgScalar.sqrt moment))

/-- Prices from the same deadlines as the synchronization calculation.
Keep each speaker's own error inside the square for target tracking. -/
def playbackCharges (cfg : AlgConfig H R K) (p : DerivedParams K) (c : EvalWeights K)
    (pi : K) (pairs : Nat) (moment : Fin R → K) : K × K :=
  let e r := playbackReadRms cfg p c pi pairs r (moment r)
  (sMul c.latency (speakerMean fun r => sAdd (latencySeconds cfg p) (e r)),
   sMul c.tracking (speakerMean fun r => square (sAdd (trackingRadius cfg p c r) (e r))))

end Unisono.Solutions.Tight.Bellman.ProbeGrid

namespace Unisono.Solutions.Tight.Bellman.OfferCone
open Unisono.Spec.UnifiedWorldKernel Unisono.Solutions.Adaptive.UnifiedAlgKernel
variable {K : Type} [WorldScalar K]

/-- Price the movement of two consecutive intervals in frames.
A step of slack allows the proof to erase one missed opportunity. -/
def motion (u step : K) (o : ServiceOffer K) (before after : K × K) : K :=
  excess after (sAdd before.1 (sSub (sAdd s1 u) step), sAdd before.2 (sAdd (rise u o) step))

/-- Include every contribution of this offer in the proposed interval.
An omitted proposal keeps the previous interval, so it cannot silently
discard the motion constraint after playback has started. -/
def guideBand (d : K) (o : ServiceOffer K) (previous proposal : Option (K × K)) :
    Option (K × K) :=
  PaceEnvelope.merge (proposal.or previous) (source d o)

/-- No motion charge before the first interval. -/
def motionFee (u step : K) (o : ServiceOffer K) (before after : Option (K × K)) : K :=
  match before, after with
  | some a, some b => motion u step o a b
  | _, _ => s0

/-- Charge only the part of the transported endpoints outside the new
reference. One payment covers both inequalities, so spend its full
amount on each side before including the new offer. The endpoints
bound separate inequalities and may cross when there is no source. -/
def fit (u step d : K) (o : ServiceOffer K) (before outer : Option (K × K)) :
    Option (K × K) × K :=
  let fee := motionFee u step o before outer
  let moved := before.map fun (l,h) =>
    (sAdd (sAdd l (sSub (sAdd s1 u) step)) fee,
     sSub (sAdd h (sAdd (rise u o) step)) fee)
  (PaceEnvelope.merge moved (source d o), fee)

/-- After a withheld command the last position has not moved. Allow
only the part of a restart step left after the next slow advance.
The difference from an ordinary advance can repay an upper violation. -/
def leadStep (u step : K) : K :=
  sAdd step (sSub (sAdd (slow u) (slow u)) (sAdd s1 u))

/-- A missed test must release one unit of the larger displacement.
Reserve that much space in the guard in each direction. -/
def recoveryTest (u g step : K) (o : ServiceOffer K) (before : Option (K × K)) : Bool :=
  forces (before.map fun (l,h) => (sSub l step,sAdd h (leadStep u step))) u g o

/-- Price endpoint violations in slots. Lag is measured against the
speed ceiling. Lead can also shrink by holding a position fixed. -/
def recoveryCost (u step : K) (outer inner : Option (K × K)) : K :=
  match outer, inner with
  | some a, some b => sMax s0 (sMax (sDiv (sSub a.1 b.1) step)
      (sDiv (sSub b.2 a.2) (leadStep u step)))
  | _, _ => s0

/-- Move the two constraints using offers alone. One payment in slots
covers both violations, with a different number of frames on each side. -/
def recover (u step d : K) (o : ServiceOffer K) (before outer : Option (K × K)) :
    Option (K × K) × K :=
  let coast := before.map fun (l,h) =>
    (sAdd l (sSub (sAdd s1 u) step), sAdd h (sAdd (rise u o) step))
  let cost := recoveryCost u step outer coast
  let moved := coast.map fun (l,h) =>
    (sAdd l (sMul step cost),sSub h (sMul (leadStep u step) cost))
  (PaceEnvelope.merge moved (source d o), cost)

/-- Move a reference at normal speed until a constraint requires a
change. Prefer the closest center of a band with the requested radius. -/
def follow (d width : K) (o : ServiceOffer K) (previous : Option K) : Option K :=
  let coast := previous.map (sAdd · s1)
  match source d o with
  | none => coast
  | some (l,h) =>
    let mid := sDiv (sAdd l h) (sAdd s1 s1)
    let left := sSub h width
    let right := sAdd l width
    if AlgScalar.le left right then some (sMax left (sMin right (coast.getD mid)))
    else some mid

/-- Count a recovery claim only outside slots where feedback alone
certifies a command. Even an arbitrarily large movement charge can
consume only these additional claims. -/
def credited (certain extra : Nat) (cost : K) : K :=
  sAdd (AlgScalar.ofNat certain) (sMax s0 (sSub (AlgScalar.ofNat extra) cost))

end Unisono.Solutions.Tight.Bellman.OfferCone

namespace Unisono.Solutions.Tight.Bellman
open Unisono.Spec.UnifiedWorldKernel

/-- Offline lower price of all remaining misses. The limit is a strict
upper bound on the incoming position for avoiding extra misses beyond
the forced outputs. The common calculation uses deadlines alone.
A specified continuation can also supply its progress shortfalls. -/
structure BufferLimit (K : Type) where
  forced : Nat := 0
  limit : Option K := none
  deriving Inhabited

variable {K : Type} [WorldScalar K]

/-- Work backwards from the horizon. Ordinarily one minimum step
separates the incoming positions. At a forced mute the receiver may
also lose one restart step, but only once in a run of such mutes. -/
def BufferLimit.prepend (q : BufferLimit K) (s : K) (closed priorClosed : Bool)
    (edge : Option Nat) : BufferLimit K :=
  let tail := if closed then q.limit else q.limit.map (sSub · s)
  let bound := match edge, tail with
    | none, _ => tail
    | some n, none => some (AlgScalar.ofNat n)
    | some n, some y => some (sMin (AlgScalar.ofNat n) y)
  ⟨q.forced + closed.toNat, if closed && !priorClosed then bound.map (sAdd · s) else bound⟩

/-- Number of misses needed if each can remove at most `step` frames
of demand. Reaching the boundary exactly already needs a miss. -/
def BufferLimit.priceBy (q : BufferLimit K) (step incoming : K) : Nat :=
  q.forced + match q.limit with
    | none => 0
    | some l => demandCount step (sSub incoming l) (some 0)

/-- A rewind or a gap can save at most 1+s frames of progress per
missed sample for a general competitor. -/
def BufferLimit.price (q : BufferLimit K) (s incoming : K) : Nat :=
  q.priceBy (sAdd s1 s) incoming

/-- The next position if the receiver advances even across mutes. -/
def advanceDue (s : K) (prev : Option K) : K :=
  prev.elim s0 (sAdd · s)

/-- Relax the forward requirement only by the actual shortfall left
after allowing s frames for each miss already charged at this slot.
This is zero for the implemented receiver. -/
def advanceRelief (s : K) (prev out : Option K) (missed : Nat) : K :=
  match out with
  | none => s0
  | some y => sMax s0 (sSub (sSub (advanceDue s prev) y) (sMul s (AlgScalar.ofNat missed)))

/-- A forced slot costs one and leaves the position unchanged. On an
open slot the relaxation applies only to deadlines at or after this
slot, so a later replay cannot excuse an earlier shortage. -/
def BufferLimit.prependAdvance (q : BufferLimit K) (s : K) (closed : Bool)
    (edge : Option Nat) (relief : K) : BufferLimit K :=
  if closed then {q with forced := q.forced + 1} else
    let p := q.prepend s false true edge
    {p with limit := p.limit.map (sAdd · relief)}

/-- Relative to the captured frontier, the inventory must strictly
exceed this many frames to avoid an additional deadline miss. A
missing limit imposes no constraint. A negative threshold is slack. -/
def BufferLimit.threshold (q : BufferLimit K) (captured : K) : Option K :=
  q.limit.map (sSub captured ·)

/-- In the forward relaxation a mute costs one extra miss precisely
when the minimum step fits both this slot and every later deadline.
`q` starts at the next slot. This is an offline diagnostic. -/
def BufferLimit.waitCharge (q : BufferLimit K) (s due : K) (closed : Bool)
    (edge : Option Nat) : Nat :=
  if closed then 0
  else if edge.all (fun n => AlgScalar.lt due (AlgScalar.ofNat n)) &&
      q.limit.all (AlgScalar.lt (sAdd due s)) then 1 else 0

/-- Additional misses committed by advancing beyond the minimum
step at an issued position. Skipped source frames cost extra. -/
def BufferLimit.advanceCharge (q : BufferLimit K) (s due y : K) : Nat :=
  q.priceBy s (sAdd y s) - q.priceBy s (sAdd due s)

end Unisono.Solutions.Tight.Bellman

namespace Unisono.Solutions.Tight.Bellman.Higher
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedTightWindowKernel

variable {H : Type} {R : Nat} {K : Type} [WorldScalar K]

/-- Index zero keeps the actual transmission. A replacement sets a single
deadline above every issued one, including fractional descents. -/
def eligible (p : DerivedParams K) (lv : List (Fin R × K)) (j : Nat) : Bool :=
  let g := max 1 p.knobs.latGrid
  decide (0 < j ∧ j ≤ g) && (List.finRange R).all fun r =>
    AlgScalar.lt (assocGet lv r s0) (gridPoint g p.knobs.maxLat j)

def levels (p : DerivedParams K) (lv : List (Fin R × K)) (j : Nat) : List (Fin R × K) :=
  if eligible p lv j then
    lv.map fun item => (item.1,gridPoint (max 1 p.knobs.latGrid) p.knobs.maxLat j)
  else lv

/-- Prices per speaker-second. Use the variance about the actual mean.
Equal fractional deadlines have zero spread too. The service term prices
the unavailable fraction at each speaker and deadline. -/
structure Bill (K : Type) where
  timing : K
  motion : K
  unavailable : K

def Bill.total (q : Bill K) : K := sAdd (sAdd q.timing q.motion) q.unavailable

def bill [prior : Unisono.Spec.WorldPrior K] (cfg : AlgConfig H R K) (p : DerivedParams K)
    (old lv : List (Fin R × K)) (target : K) (cost : Fin R → Nat → K) : Bill K :=
  let x := fun r => assocGet lv r s0
  let denom := AlgScalar.ofNat (max 1 R)
  let timing := levelMean fun r =>
    let d := sSub (x r) target
    sAdd (sMul p.weights.latency (x r)) (sMul p.weights.tracking (sMul d d))
  ⟨sAdd timing (sDiv (levelSpread p x) denom),sDiv (motionPrice cfg p old x) denom,
    levelMean fun r => cost r (timerBin p r lv)⟩

/-- Maximize the signed saving, breaking ties in favor of the live
action. Reuse the sender's finite search. -/
def best (g : Nat) (gain : Nat → K) : Nat :=
  (cheapestCap g fun j => sNeg (gain j)).1

/-- Effect of replacing the block forecast with future receipts on
each signed saving. A common price error disappears in the difference. -/
def correction (forecast replay : Nat → K) (j : Nat) : K :=
  sSub (replay j) (forecast j)

/-- Largest upward and downward corrections across the same menu.
Their sum bounds a change of ranking even when the winner changes. -/
def corrections (g : Nat) (forecast replay : Nat → K) : K × K :=
  let d := correction forecast replay
  (d (best g d), sNeg (d (best g fun j => sNeg (d j))))

/-- Ceiling on the clipped benefit of an omitted increase. Index
zero is the issued action and has zero saving on both curves. -/
def opportunity (g : Nat) (miss : K) (forecast replay : Nat → K) : K :=
  sMin miss (sAdd (forecast (best g forecast)) (corrections g forecast replay).1)

/-- Include the last partial block when replaying the next review window. -/
def reviewBlocks (cfg : AlgConfig H R K) (kn : TightKnobs K) : Nat :=
  max 1 (ceilSlots (sDiv kn.ermRoundDur cfg.blockDur))

/-- Withhold credit for eligible blocks first received beyond the analysis
cutoff. Add their cost to both bills before clipping the saving. -/
def shortSignal (limit gain held other : K) : K :=
  receiptSignal limit (sAdd gain (sSub held other))

/-- Price of at most one late block per original across all disjoint
review windows. Convert the physical delivery debit to nominal seconds. -/
def tailRate (missed rate debit : K) : K :=
  sMul missed (sMin rate (sMul (sExp maxClockLogRateK) debit))

end Unisono.Solutions.Tight.Bellman.Higher

namespace Unisono.Solutions.Tight.Bellman.Timer.Revision
open Unisono.Spec.UnifiedWorldKernel Unisono.Spec.TraceObjectives
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
variable {H : Type} {R : Nat} {K : Type} [WorldScalar K]

/-- Offline comparison at the sender's decision time. Use the receiver's
current memory and the physical clock at its next block. The due position
is a lower limit on progress, with no assumption that its data have arrived. -/
def currentStock (cfg : AlgConfig H R K) (p : DerivedParams K) (r : Fin R)
    (capture out : Nat → K) (st : AlgState H R K) : K × K :=
  (assocGet st.lastPlayed r none).elim (s0,s0) fun (_,x,v,_) =>
    let due := sAdd x (sSub s1 p.knobs.speedBound)
    let k := assocGet st.outCount r 0 * cfg.outBlock r
    (sSub (out k) (captured capture due),v)

def reportedStock (p : DerivedParams K) (recent : List (Fin R × AlgSpeakerStats K))
    (r : Fin R) : K × K :=
  (assocGet recent r (AlgSpeakerStats.empty p.knobs.latGrid)).stock.elim
    (s0,s0) Prod.snd

/-- Extra cost of aiming for y instead of x from one state. -/
def marginal (cfg : AlgConfig H R K) (p : DerivedParams K) (x y : K) (state : K × K) : K :=
  sSub (stockValue cfg p state.1 state.2 y) (stockValue cfg p state.1 state.2 x)

/-- Two bounds for the error in the marginal price. One uses the actual
differences in lag and pace. The other uses just the size of the move. -/
def marginalError (cfg : AlgConfig H R K) (p : DerivedParams K) (x y : K)
    (report actual : K × K) : K :=
  let T := p.knobs.ermRoundDur
  let price := sDiv (forecastMissPrice cfg p) T
  let dv := AlgScalar.abs (sSub report.2 actual.2)
  let dl := AlgScalar.abs (sSub report.1 actual.1)
  let jump := sMul price (sAdd dl (sMul (sDiv T (sQ 4 1)) dv))
  let span := sAdd (sAdd p.knobs.speedBound p.knobs.speedBound)
    (sAdd (AlgScalar.abs report.2) (AlgScalar.abs actual.2))
  let rough := sMul (sDiv (sAdd p.weights.roughness p.weights.roughness) (sMul T T))
    (sMul span dv)
  let one := sMin (sMul price (AlgScalar.abs (sSub y x))) (sAdd jump rough)
  sAdd one one

/-- Joint limit in units of the nominal miss rate. A grid destination
has at most one uncertain endpoint. A fractional destination can have
two, but moves by at most one descent step. Every review has at least
one grid destination. -/
def combinedFactor (R : Nat) (T horizon step : K) : K :=
  let grid := sAdd (sQ 1 2) (sDiv (sAdd horizon horizon) T)
  let drop := sMin horizon step
  let other := sMax grid (sAdd s1 (sDiv (sAdd drop drop) T))
  let n := AlgScalar.ofNat (max 1 R)
  sDiv (sAdd grid (sMul (sSub n s1) other)) n

end Unisono.Solutions.Tight.Bellman.Timer.Revision
