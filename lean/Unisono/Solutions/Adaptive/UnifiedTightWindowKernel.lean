-- SPDX-License-Identifier: AGPL-3.0-only
module

public import Unisono.Solutions.Adaptive.UnifiedTightGuardKernel

/-!
# Scoring a sender decision against subsequent physical delivery

Use the same delay grid and score at every stage. Only the source of the
miss probabilities changes. None of the physical observations below enter
the sender decision.
-/

@[expose] public section

namespace Unisono.Solutions.Adaptive.UnifiedTightWindowKernel

open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Tight
open Unisono.Solutions.Adaptive.UnifiedAlgKernel

variable {K H : Type} {R : Nat} [WorldScalar K] [prior : Unisono.Spec.WorldPrior K]

/-- A large raw step moves at least one speaker outside the smooth gate.
There is no transition on the first decision. -/
def isLargeStep (p : DerivedParams K) (prev : List (Fin R × K)) (raw : Fin R → K) : Bool :=
  let gate := smoothRoom p
  !prev.isEmpty && (List.finRange R).any fun r =>
    AlgScalar.lt gate (AlgScalar.abs (sSub (raw r) (previousGrid p prev r)))

def largeStepPrice (cfg : AlgConfig H R K) (p : DerivedParams K) (renewal : K)
    (prev : List (Fin R × K)) (raw : Fin R → K) : K :=
  if isLargeStep p prev raw then transitionPrice cfg p prev raw else initialPrice cfg p renewal prev raw

/-- Only a jump beyond the smooth gate guarantees payment for retained
delay. That part of the price is unavailable for the current fill. -/
def paidRetention (cfg : AlgConfig H R K) (p : DerivedParams K)
    (prev : List (Fin R × K)) (raw : Fin R → K) : K :=
  if isLargeStep p prev raw then retentionPrice cfg p prev raw else s0

/-- Cost of one full buffer fill, using the levels actually stored by
the sender after the downward limiter. Unlike a forecast price this
is counted once per transition, without tenure or round scaling. -/
def addedDelay (old next : List (Fin R × K)) : K :=
  (List.finRange R).foldl (fun a r => sAdd a (sMax s0
    (sSub (assocGet next r s0) (assocGet old r s0)))) s0

def totalDelay (levels : List (Fin R × K)) : K :=
  (List.finRange R).foldl (fun a r => sAdd a (assocGet levels r s0)) s0

/-- The entire horizon is available for an abrupt downward switch.
Otherwise the regulator and the timing gate both limit each decline. -/
def descentBudget (cfg : AlgConfig H R K) (p : DerivedParams K) : K :=
  if allowDownwardJump cfg p then p.knobs.maxLat else drainStep p

/-- Each noninitial switch consumes a cooldown interval of captured
frames. A new fill must either remain stored or reverse an earlier
decrease. The terminal stored balance keeps its sign on subintervals. -/
def delayBalance (cfg : AlgConfig H R K) (p : DerivedParams K)
    (levels : List (Fin R × K)) (sw : Nat) : K :=
  sAdd (totalDelay levels) (sMul (sMul (AlgScalar.ofNat R) (descentBudget cfg p))
    (AlgScalar.ofNat (sw / levelSwitchCooldown cfg p.knobs)))

/-- A switch cannot drain and refill the same speaker simultaneously.
A downward step releases at most D and an upward step leaves at most
U unpaid. The line through (-D, 0) and (U, U) bounds that unpaid part. -/
def refillShare (p : DerivedParams K) : K :=
  let u := smoothRoom p
  if AlgScalar.lt s0 u then sDiv u (sAdd u (drainStep p)) else s0

/-- Only the first command may fill an empty buffer without a preceding
switch. Reserve the part uncovered by both the initial payment and
the final stored delay. -/
def initialReserve (cfg : AlgConfig H R K) (p : DerivedParams K) : K :=
  sMul (sMax s0 (sSub (sSub s1 (startupShare cfg p)) (refillShare p))) p.knobs.maxLat

/-- Allowance for one commitment in seconds across all speakers.
An idle interval never earns extra refill credit. -/
def residualRise (cfg : AlgConfig H R K) (p : DerivedParams K)
    (old next : List (Fin R × K)) : K :=
  if old.isEmpty then sMul (sSub s1 (startupShare cfg p)) (totalDelay next)
  else if allowDownwardJump cfg p then sMul (AlgScalar.ofNat R) (smoothRoom p)
  else sMul (refillShare p) (sAdd (sSub (totalDelay next) (totalDelay old))
    (sMul (AlgScalar.ofNat R) (drainStep p)))

/-- For a later commitment, only a rising speaker can leave a shortfall.
A smooth move may leave the whole gate unpaid. On a large move the sender
already pays for all but the discounted fraction of the reserved range. -/
def riseAllowance (cfg : AlgConfig H R K) (p : DerivedParams K)
    (old : List (Fin R × K)) (raw : Fin R → K) : K :=
  let room := if isLargeStep p old raw then
      sMul (sSub s1 (initialShare cfg p)) (discountRoom p)
    else smoothRoom p
  (List.finRange R).foldl (fun a r => sAdd a
    (if AlgScalar.lt (assocGet old r s0) (raw r) then room else s0)) s0

/-- Intersect the per-speaker price limit with the telescoping balance.
On opening, credit the full price paid from the observed probe table. -/
def residualLimit (cfg : AlgConfig H R K) (p : DerivedParams K)
    (old next : List (Fin R × K)) (raw : Fin R → K) (renewal : K) : K :=
  let balance := residualRise cfg p old next
  if old.isEmpty then
    sMin balance (sMul (sSub s1 (openingShare cfg p renewal)) (totalDelay next))
  else sMin balance (riseAllowance cfg p old raw)

/-- Cumulative allowance. Each noninitial command uses at least one
cooldown. The initial reserve enters exactly once. -/
def residualBalance (cfg : AlgConfig H R K) (p : DerivedParams K)
    (levels : List (Fin R × K)) (sw : Nat) : K :=
  if allowDownwardJump cfg p then
    sMul (sMul (AlgScalar.ofNat R) (smoothRoom p))
      (AlgScalar.ofNat (sw / levelSwitchCooldown cfg p.knobs))
  else sAdd (sMul (refillShare p) (delayBalance cfg p levels sw))
    (if levels.isEmpty then s0 else sMul (AlgScalar.ofNat R) (initialReserve cfg p))

/-- Per-speaker delay allowances through source frame F. The first
commitment can use the whole horizon, even at frame zero. -/
def fillCap (cfg : AlgConfig H R K) (p : DerivedParams K) (F : Nat) : K :=
  sAdd p.knobs.maxLat (sMul (descentBudget cfg p)
    (AlgScalar.ofNat (F / levelSwitchCooldown cfg p.knobs)))

/-- When large increases pay in full, there is no initial debit
and only smooth changes can leave a shortfall. -/
def residualCap (cfg : AlgConfig H R K) (p : DerivedParams K) (F : Nat) : K :=
  if allowDownwardJump cfg p then
    sMul (smoothRoom p) (AlgScalar.ofNat (F / levelSwitchCooldown cfg p.knobs))
  else sAdd (sMul (refillShare p) (fillCap cfg p F)) (initialReserve cfg p)

/-- Recurring per-speaker allowance in seconds per cooldown. -/
def residualStep (cfg : AlgConfig H R K) (p : DerivedParams K) : K :=
  if allowDownwardJump cfg p then smoothRoom p
  else sMul (refillShare p) (descentBudget cfg p)

/-- The initial command has its own allowance. Refreshing the same
levels, even at a different switch frame, uses no refill credit. -/
def revised [BEq K] (old next : List (Fin R × K)) : Bool :=
  !old.isEmpty && old != next

/-- Per speaker, charge the initial allowance once and one recurring
allowance per revision, in weighted nominal frames. -/
def revisionCap (cfg : AlgConfig H R K) (p : DerivedParams K) (revisions : Nat) : K :=
  let price := sMul p.weights.missed cfg.rate
  sAdd (sMul price (residualCap cfg p 0))
    (sMul (sMul price (residualStep cfg p)) (AlgScalar.ofNat revisions))

/-- Weighted nominal fill per second, using the source frame rate.
This measures command changes, not the receiver's actual mute rate. -/
def residualRate (cfg : AlgConfig H R K) (p : DerivedParams K) : K :=
  let perSecond := sDiv (sMul (sMul p.weights.missed cfg.rate) cfg.rate)
    (AlgScalar.ofNat (levelSwitchCooldown cfg p.knobs))
  sMul perSecond (residualStep cfg p)

/-- Target changes per nominal source second. The lognormal expectation
uses the unit Gaussian moment and the slowest physical capture clock. -/
def targetRevisionRate : K :=
  sMul (sExp maxClockLogRateK) (swRateTargetK (sDiv prior.targetSwitchRate.logSd (sQ 2 1)))

/-- The single startup review contributes only to the finite prefix.
All subsequent revisions need a completed round or a changed target. -/
def triggerRate (p : DerivedParams K) : K :=
  sAdd (sDiv s1 p.knobs.ermRoundDur) targetRevisionRate

/-- Upper price of one physical interval on a rising command.
Ignore a total of h seconds at the two edges. A nonempty interval can
include one rounded slot and one interruption. -/
def riseCharge (rate m stop h x : K) : K :=
  if AlgScalar.lt h x then sAdd (sAdd m stop) (sMul rate (sSub x h)) else s0

/-- The price of stored delay and the recurring allowance per revision.
The line covers a decline by d, a rise just beyond h and the largest
rise L. A zero width with no possible descent still needs a fee for an
arbitrarily small rise. -/
def risePrices (rate m stop h L d : K) : K × K :=
  if AlgScalar.lt h L then
    let fee := sAdd m stop
    let base := sAdd h d
    let slope := if AlgScalar.lt s0 base then
        sMax (sDiv fee base) (sDiv (riseCharge rate m stop h L) (sAdd L d))
      else rate
    (slope, sMax (sMul slope d) (sSub fee (sMul slope h)))
  else (s0, s0)

/-- The speaker clock bounds the number of slots in a physical
interval. The capture clock bounds the source horizon in the same
physical time. -/
def switchPrices (cfg : AlgConfig H R K) (p : DerivedParams K) (h : K) : K × K :=
  let m := p.weights.missed
  risePrices (sMul m (sMul (sExp maxClockLogRateK) cfg.rate)) m
    p.weights.discontinuities h p.knobs.maxLat (descentBudget cfg p)

def switchRate (cfg : AlgConfig H R K) (p : DerivedParams K) (h : K) : K :=
  let count := sMin (sDiv cfg.rate (AlgScalar.ofNat (levelSwitchCooldown cfg p.knobs)))
    (triggerRate p)
  sMul (switchPrices cfg p h).2 (sMul (sExp maxClockLogRateK) count)

/-- A rise beyond the two gates consumes more than the bridge limit.
On every other revision a speaker can earn back at most the descent
budget. Count one break reserve per such rise, once per revision. -/
def bridgeRate (cfg : AlgConfig H R K) (p : DerivedParams K) : K :=
  let d := descentBudget cfg p
  let rate := sMin (sDiv cfg.rate (AlgScalar.ofNat (levelSwitchCooldown cfg p.knobs)))
    (triggerRate p)
  sMul (sMul p.weights.discontinuities (sDiv d (sAdd (bridgeLimit cfg p) d))) rate

/-- Two simultaneous constraints on recurring unpaid nominal fill,
in weighted frames per speaker per second. -/
def triggeredResidualRate (cfg : AlgConfig H R K) (p : DerivedParams K) : K :=
  let fee := sMul (sMul p.weights.missed cfg.rate) (residualStep cfg p)
  sMin (residualRate cfg p) (sMul fee (triggerRate p))

/-- Expected revisions through nominal source time T. Count one review
and the initial target observation once each, independent of host count.
The last handover can advance the counter by one block. -/
def prefixRevisionLimit (cfg : AlgConfig H R K) (p : DerivedParams K) (T : K) : K :=
  sAdd (sMul (sAdd T cfg.blockDur) (triggerRate p)) (sAdd s1 s1)

/-- An increase uses up at most the horizon. A decrease releases at
most the descent budget. The affine upper bound on the positive part
over that interval charges this many seconds per revision, plus a
telescoping fraction of the net change in stored delay. -/
def fillStep (cfg : AlgConfig H R K) (p : DerivedParams K) : K :=
  let d := descentBudget cfg p
  let l := p.knobs.maxLat
  sMul (sDiv l (sAdd l d)) d

/-- Total nominal buffer increases per speaker in weighted frames.
Count the opening once, then use both revision count bounds. -/
def prefixFillLimit (cfg : AlgConfig H R K) (p : DerivedParams K) (T : K) : K :=
  let price := sMul p.weights.missed cfg.rate
  let frame := AlgScalar.floorNat (sMul T cfg.rate)
  let count := sMin (AlgScalar.ofNat (frame / levelSwitchCooldown cfg p.knobs))
    (prefixRevisionLimit cfg p T)
  sAdd (sMul price p.knobs.maxLat) (sMul (sMul price (fillStep cfg p)) count)

/-- Recurring total fill, including rises already paid by the sender.
Nominal command costs alone do not bound audible losses. -/
def triggeredFillRate (cfg : AlgConfig H R K) (p : DerivedParams K) : K :=
  let fee := sMul (sMul p.weights.missed cfg.rate) (fillStep cfg p)
  let rate := sMin (sDiv cfg.rate (AlgScalar.ofNat (levelSwitchCooldown cfg p.knobs)))
    (triggerRate p)
  sMul fee rate

/-- One payment covers at least retentionShare of the posted fill.
Apply the full rise allowance to the remainder and the residual
allowance to the covered fraction, counting each revision once. -/
def outstandingFillStep (cfg : AlgConfig H R K) (p : DerivedParams K) : K :=
  let r := retentionShare p
  sAdd (sMul r (residualStep cfg p)) (sMul (sSub s1 r) (fillStep cfg p))

/-- Long-run nominal cost left after the winning fee, per speaker.
Count one payment per commitment, regardless of the command's tenure. -/
def outstandingFillRate (cfg : AlgConfig H R K) (p : DerivedParams K) : K :=
  let fee := sMul (sMul p.weights.missed cfg.rate) (outstandingFillStep cfg p)
  sMul fee (sMin (sDiv cfg.rate (AlgScalar.ofNat (levelSwitchCooldown cfg p.knobs)))
    (triggerRate p))

/-- Per-speaker weighted nominal fill left unpaid up to source time T.
The cooldown is pathwise. The trigger count holds in expectation. -/
def prefixResidualLimit (cfg : AlgConfig H R K) (p : DerivedParams K) (T : K) : K :=
  let price := sMul p.weights.missed cfg.rate
  let initial := sMul price (residualCap cfg p 0)
  let fee := sMul price (residualStep cfg p)
  let frame := AlgScalar.floorNat (sMul T cfg.rate)
  sMin (sMul price (residualCap cfg p frame))
    (sAdd initial (sMul fee (prefixRevisionLimit cfg p T)))

/-- Count a commitment's buffer price once, regardless of how long
the next command remains active. The units are weighted frames. -/
def unpricedFill (cfg : AlgConfig H R K) (p : DerivedParams K)
    (old next : List (Fin R × K)) (price : K) : K :=
  sSub (sMul (sMul p.weights.missed cfg.rate) (addedDelay old next))
    (sMul p.knobs.ermRoundDur price)

/-- A nominal fill can use either the total delay allowance or
one round of switch budget after the hold charge, plus the unpaid
allowance. Neither amount is multiplied by the command's lifetime. -/
def fillAllowance (cfg : AlgConfig H R K) (p : DerivedParams K)
    (increase residual budget hold : K) : K :=
  let m := sMul p.weights.missed cfg.rate
  sMin (sMul m increase)
    (sAdd (sMul p.knobs.ermRoundDur (sSub budget hold)) (sMul m residual))

/-- A reserve reduction saves at most one round per commitment.
The delay balance can already be the binding constraint. Only the
unused part of that balance can be credited to a cheaper switch. -/
def fillCredit (cfg : AlgConfig H R K) (p : DerivedParams K)
    (increase residual budget hold credit : K) : K :=
  let limit := sMul (sMul p.weights.missed cfg.rate) increase
  let used := fillAllowance cfg p increase residual budget hold
  sMin (sMul p.knobs.ermRoundDur credit) (sSub limit used)

/-- The first command pays for filling an empty buffer. Later rounds
can spend at most the available improvement or the switch threshold. -/
def switchBudget (first : Bool) (initial threshold gain : K) : K :=
  if first then initial else sMin gain threshold

/-- Reduction of the switch allowance at the very same proposal and
history. The gain caps the old and new budgets, so only the part of
the reserve below that gain is credited. -/
def retentionCredit (cfg : AlgConfig H R K) (p : DerivedParams K)
    (prev : List (Fin R × K)) (best : Fin R → K) (gain : K) : K :=
  if prev.isEmpty then s0 else
    let saving := sMul (sSub s1 (retentionShare p)) (retentionReserve cfg p prev best)
    sMin saving (sMax s0 (sSub gain (jumpThreshold cfg p prev best)))

/-- Keep the incumbent and each common cap fixed when changing the
scoring window. In particular the incumbent fee belongs to the decision
and cannot be inferred from the future receipts. -/
def menuMinimum (p : DerivedParams K) (prev : List (Fin R × K))
    (best base : Fin R → K) (baseFee : K) (fee score : (Fin R → K) → K) : K :=
  let cost := fun j =>
    let x := cappedLevels p prev best j
    sAdd (score x) (fee x)
  sMin (sAdd (score base) baseFee) (cheapestCap (max 1 p.knobs.latGrid) cost).2

/-- Score every counterfactual through the same conservative projection
as the actual sender. -/
def projectOffer (cfg : AlgConfig H R K) (p : DerivedParams K) (prev : List (Fin R × K))
    (x : Fin R → K) : Fin R → K :=
  if prev.isEmpty || allowDownwardJump cfg p then x
  else fun r => sMax (x r) (gridSnap p (drainFloor p prev r))

/-- The local comparison includes the incumbent with its own fee, and
every common cap with its own fee. The latter family can include the same
level vector at a different price. Both offers then remain eligible. -/
def minimumOffer (cfg : AlgConfig H R K) (p : DerivedParams K) (renewal : K)
    (prev : List (Fin R × K)) (best base : Fin R → K) (score : (Fin R → K) → K) : K :=
  menuMinimum p prev best base (proposalPrice cfg p renewal prev best base score)
    (offerPrice cfg p renewal prev best score) score

/-- Strict improvements replace the incumbent. A tie keeps its fee. -/
def selectedFee (credit incumbent capped : K) : K :=
  if AlgScalar.lt s0 credit then capped else incumbent

/-- The recovery fee ranks commands. Restore any difference before the
full transition and carry are charged to the window. -/
def fillShortfall (posted carry fee : K) : K :=
  sMax s0 (sSub (sAdd posted carry) fee)

/-- Transfer a priced comparison into the unpriced forecast used by
playback. Remove the winning fee once and keep the signed score change
from applying the descent limiter and snapping the stored command. -/
def offerExcess (offer fee best stored raw : K) : K :=
  sAdd (sSub (sSub offer fee) best) (sSub stored raw)

/-- Cache the conservative descent floor once per speaker. An opening
or an allowed jump leaves the entire grid available. -/
def reachableIndex (cfg : AlgConfig H R K) (p : DerivedParams K)
    (prev : List (Fin R × K)) : Fin R → Nat → Nat :=
  if prev.isEmpty || allowDownwardJump cfg p then fun _ j => j else
    let floor := (List.finRange R).map fun r =>
      gridFloorIdx (max 1 p.knobs.latGrid) p.knobs.maxLat (drainFloor p prev r)
    fun r j => max j (floor.getD r.val 0)

/-- Minimize on the image of the complete grid under the current
limiter. Reoptimize the common anchor as well as every speaker. -/
def chooseReachable (cfg : AlgConfig H R K) (p : DerivedParams K)
    (prev : List (Fin R × K)) (rows : Fin R → List K) (tgt : K) : Fin R → K :=
  chooseIndexedLevels cfg p rows tgt (reachableIndex cfg p prev)

/-- Let each speaker pick its own cap. The cap rule uses `lower`
to bound proposals from below. Projection always uses the actual
previous command, even when evaluating a relaxed lower endpoint. -/
def chooseIndependentCaps (cfg : AlgConfig H R K) (p : DerivedParams K)
    (prev lower : List (Fin R × K)) (best : Fin R → K)
    (rows : Fin R → List K) (tgt : K) : Fin R → K :=
  let g := max 1 p.knobs.latGrid
  let project := reachableIndex cfg p prev
  chooseIndexedLevels cfg p rows tgt fun r j =>
    project r (gridFloorIdx g p.knobs.maxLat (cappedLevels p lower best j r))

/-- Minimum with separate caps and minimum after also dropping the old
lower endpoints. The incumbent is available as a whole vector in both. -/
structure CapMinima (K : Type) where
  independent : K
  ceiling : K

def capMinima [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K)
    (prev : List (Fin R × K)) (best base : Fin R → K)
    (rows : Fin R → List K) (tgt : K) : CapMinima K :=
  -- Materialize each winner once before iterating over sync anchors.
  let rs := List.finRange R
  let table := rs.map rows
  let score := fun x => evalBayesErmScoreList cfg p table tgt (rs.map x)
  let keep := score (projectOffer cfg p prev base)
  let minimum := fun lower =>
    sMin keep (score (chooseIndependentCaps cfg p prev lower best rows tgt))
  let independent := minimum prev
  ⟨independent, if prev.isEmpty then independent else minimum []⟩

/-- Each relaxation keeps the same receipts, incumbent and projection.
The signed price correction removes fees before pricing late blocks. -/
structure MenuLoss (K : Type) where
  regret : K
  priceShift : K
  commonCap : K
  lowerEndpoint : K
  forecastCeiling : K
  descent : K
  beforeMargin : K

def MenuLoss.search (loss : MenuLoss K) : K :=
  sAdd loss.commonCap (sAdd loss.lowerEndpoint loss.forecastCeiling)

def MenuLoss.restriction (loss : MenuLoss K) : K :=
  sAdd loss.search loss.descent

/-- Restore the physical score from the unrestricted benchmark and
the chosen ranking charge. Fees cancel before counting late blocks. -/
def MenuLoss.score (loss : MenuLoss K) (benchmark ranking : K) : K :=
  sAdd (sAdd benchmark loss.restriction) (sAdd ranking loss.priceShift)

def menuLoss (cfg : AlgConfig H R K) (p : DerivedParams K) (renewal : K)
    (prev : List (Fin R × K)) (best base raw : Fin R → K)
    (forecast future : (Fin R → K) → K) (winnerFee : K) (caps : CapMinima K)
    (reachable benchmark : K) : MenuLoss K :=
  let incumbent := proposalPrice cfg p renewal prev best base forecast
  let delivered := fun x => future (projectOffer cfg p prev x)
  let shift := fun x => sSub (delivered x) (forecast x)
  let unpriced := menuMinimum p prev best base s0 (fun _ => s0)
  let available := unpriced delivered
  let priced := menuMinimum p prev best base incumbent (offerPrice cfg p renewal prev best forecast) delivered
  ⟨sSub (sAdd (delivered raw) winnerFee) priced,
   sSub (sSub priced available) winnerFee,
   sSub available caps.independent,
   sSub caps.independent caps.ceiling,
   sSub caps.ceiling reachable,
   sSub reachable benchmark,
   sSub (shift raw) (unpriced shift)⟩

/-- The exact feedback history passed to the selector. A timer rollover
has already trimmed the completed rounds. Other updates use the open round. -/
def decisionHistory (old st : AlgState H R K) :=
  if old.epochId != st.epochId then st.roundHist else old.curRoundStats :: old.roundHist

def decisionStats (p : DerivedParams K) (old st : AlgState H R K) (r : Fin R) :=
  sumWindowStats p.knobs.latGrid ((decisionHistory old st).map fun row =>
    assocGet row r (AlgSpeakerStats.empty p.knobs.latGrid))

def committed (old st : AlgState H R K) : Bool :=
  !st.levels.isEmpty && (old.levels.isEmpty || st.switchFrame != old.switchFrame)

/-- The sender's noninitial commitment on a completed round. A target
change at a capture or a newly received clock reply cannot qualify. -/
def timerCommitted (old st : AlgState H R K) : Bool :=
  decide (old.epochCap < st.epochCap) && !old.levels.isEmpty && committed old st

def timerRows [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K)
    (old st : AlgState H R K) : List (List K) :=
  (List.finRange R).map fun r =>
    speakerMissFactor cfg p st.edges st.lastTarget r (decisionStats p old st r)

/-! ### A common change to a held schedule

Test a change that the descent limiter can undo at the next decision.
All speakers see the same increase, so the nominal pairwise differences
stay fixed. Actual coverage, sync and pace changes are measured by a
full continuation replay. -/

/-- A local cost difference per speaker-second, linear plus quadratic
in the added delay. The room is in seconds. -/
structure RisePrice (K : Type) where
  room : K
  linear : K
  quadratic : K

/-- On a held command use only the part of its current grid cell to
the right of the issued level. The secant prices the complete delivery
row, including missed frames and the cost of starting a gap. -/
def riseCell (cfg : AlgConfig H R K) (p : DerivedParams K)
    (previous level target : K) (row : List K) : K × K :=
  let g := max 1 p.knobs.latGrid
  let j := gridFloorIdx g p.knobs.maxLat level
  let lo := gridPoint g p.knobs.maxLat j
  let hi := gridPoint g p.knobs.maxLat (min g (j+1))
  let room := if AlgScalar.lt s0 (AlgScalar.abs (sSub previous level)) then s0
    else sMax s0 (sSub hi level)
  let drop := if AlgScalar.lt lo hi then
      sDiv (sSub (row.getD (j+1) s1) (row.getD j s1)) (sSub hi lo)
    else s0
  let linear := sAdd p.weights.latency (sMul (forecastMissPrice cfg p) drop)
  (room, sAdd (sDiv linear (sAdd s1 s1)) (sMul p.weights.tracking (sSub level target)))

/-- Mean roughness coefficient for a displacement over one half-round
followed by a return to nominal pace over the next half-round. -/
def cycleRoughness (p : DerivedParams K) : K :=
  let cycle := sDiv p.knobs.ermRoundDur (sAdd s1 s1)
  let dt2 := sMul cycle cycle
  if AlgScalar.lt s0 dt2 then sDiv (sDiv p.weights.roughness dt2) dt2 else s0

/-- Two nominal cycles of equal duration. The first moves by x, the
second holds position and returns to zero relative pace. Each changes
pace by x / cycle, so the mean roughness price is c * x² / cycle⁴.
Only the second cycle begins at the raised delay. -/
def risePrice (p : DerivedParams K) (cells : List (K × K)) : RisePrice K :=
  let q := sAdd (sDiv p.weights.tracking (sAdd s1 s1)) (cycleRoughness p)
  let budget := sMax s0 (drainStep p)
  let room := cells.foldl (fun a x => sMin a x.1) budget
  let slope := cells.foldl (fun a x => sAdd a x.2) s0
  ⟨room, sDiv slope (AlgScalar.ofNat (max 1 cells.length)), q⟩

def RisePrice.gain (price : RisePrice K) (x : K) : K :=
  sNeg (sMul x (sAdd price.linear (sMul x price.quadratic)))

/-- The minimizer on the common interval. A flat objective retains
the issued command, including when both quadratic prices vanish. -/
def RisePrice.step (price : RisePrice K) : K :=
  if AlgScalar.lt price.linear s0 then
    if AlgScalar.lt s0 price.quadratic then
      sMin price.room (sDiv (sNeg price.linear) (sAdd price.quadratic price.quadratic))
    else price.room
  else s0

/-- For a proposed increase z, ask how much of the nominal refill
could instead be earned by slowing playback for half a round, starting
and ending at nominal pace. This is a price for a counterfactual motion,
not an assertion about future arrivals or receiver motion. -/
def pacedFill (cfg : AlgConfig H R K) (p : DerivedParams K) (z : K) : RisePrice K :=
  let room := if allowDownwardJump cfg p then s0 else sMax s0 (sMin z (drainStep p))
  let m := sDiv (sMul p.weights.missed cfg.rate) p.knobs.ermRoundDur
  ⟨room, sNeg m, sMax s0 (cycleRoughness p)⟩

def refillCredit (cfg : AlgConfig H R K) (p : DerivedParams K) (z : K) : K :=
  let q := pacedFill cfg p z
  q.gain q.step

/-- Additional credit on one command. Deduct any discount already
present in the price and leave the cost of retaining extra delay alone.
The initial fill has no ongoing stream to slow down. -/
def paceCredit (cfg : AlgConfig H R K) (p : DerivedParams K)
    (old lv : List (Fin R × K)) : K :=
  if old.isEmpty then s0 else
    let x := fun r => assocGet lv r s0
    let total := (List.finRange R).foldl (fun acc r =>
      sAdd acc (refillCredit cfg p (sSub (x r) (assocGet old r s0)))) s0
    let paid := sSub (motionPrice cfg p old x) (retentionPrice cfg p old x)
    let discount := sMax s0 (sSub (bufferCost cfg p old x) paid)
    sDiv (sMax s0 (sSub total discount)) (AlgScalar.ofNat (max 1 R))

/-- Optimistic positive gain on the existing timer pair. Either keep
the posted prices or credit the nominal pace plan on both commands.
The same fraction of credit is available on each side. The Bellman
comparison separately charges any extra conditional advantage. -/
def paceOpportunity (price gain issued proposed : K) : K :=
  sMax s0 (sMin price (sAdd gain (sMax s0 (sSub proposed issued))))

/-- Conditional on keeping the same regime, use the base pseudocount k
instead of the effective count m that already prices a switch. Recover
the static mixture from the current probability q and the observed
late count c without subtracting two close probabilities. -/
def retainedRisk (n k m c : Nat) (q : K) : K :=
  let a := sDiv (AlgScalar.ofNat k) (AlgScalar.ofNat m)
  let observed := sMul (sSub s1 a) (AlgScalar.ofNat c)
  let mixed := sMul a (sMul (AlgScalar.ofNat (n+m)) q)
  sDiv (sAdd observed mixed) (AlgScalar.ofNat (n+k))

/-- Keep neighboring late occurrences together when repricing the
observed window. The posterior here is an empirical forecast. No
future receipt or sampled switch time is available to the sender. -/
def retainedFactors [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K)
    (r : Fin R) (target : K) (st : AlgSpeakerStats K) (risk : List K) : List K :=
  let n := st.total
  let k := max 1 p.knobs.priorBlocks
  let m := max 1 (forecastBlocks cfg p r n)
  let entries := entryCounts p.knobs.latGrid n st.counts st.neighbors.1
  let linked := fun j => sDiv (AlgScalar.ofNat (linkedBlocks n st.counts entries j))
    (AlgScalar.ofNat (n+k))
  let row := risk.mapIdx fun j q => retainedRisk n k m (n - (st.counts.take (j+1)).sum) q
  priceEntries cfg p target linked row

/-- Price one more round at rest, with the same displacement. Both
half rounds now carry the delay and neither pays to change speed. -/
def holdPrice (p : DerivedParams K) (cells : List (K × K)) : RisePrice K :=
  let a := risePrice p cells
  ⟨a.room,sAdd a.linear a.linear,p.weights.tracking⟩

/-- Number of *additional* rounds under the sender's mean renewal
hazard. The lower bound x exp(-x) for 1-exp(-x) protects the Float
subtraction. This is a duration forecast, not a claim that a switch
erases the actual difference between the two playback trajectories. -/
def holdRounds (p : DerivedParams K) : K :=
  let x := sMul decisionRenewalRate p.knobs.ermRoundDur
  let q := sExp (sNeg x)
  let d := sMax (sSub s1 q) (sMul x q)
  if AlgScalar.lt s0 d then sDiv q d else s0

/-- The same feasible interval, with a continuation value. -/
def RisePrice.extend (move hold : RisePrice K) (rounds : K) : RisePrice K :=
  ⟨move.room, sAdd move.linear (sMul rounds hold.linear),
    sAdd move.quadratic (sMul rounds hold.quadratic)⟩

/-- Construct the current price and the price of a surviving round
from the same sender-visible histogram and the same deadline cell. -/
def riseParts [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K)
    (old st : AlgState H R K) : RisePrice K × RisePrice K :=
  let cells := (List.finRange R).map fun r =>
    let stats := decisionStats p old st r
    let risk := speakerMissRisk cfg p st.edges r stats
    let cell := riseCell cfg p (assocGet old.levels r s0) (assocGet st.levels r s0) st.lastTarget
    (cell (priceEntries cfg p st.lastTarget (linkedShare cfg p r stats) risk),
      cell (retainedFactors cfg p r st.lastTarget stats risk))
  (risePrice p (cells.map Prod.fst),holdPrice p (cells.map Prod.snd))

def timerRise [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K)
    (old st : AlgState H R K) : RisePrice K :=
  let (move,hold) := riseParts cfg p old st
  move.extend hold (holdRounds p)

/-- Alter only the values carried by the existing schedule. -/
def raisedLevels (lv : List (Fin R × K)) (x : K) : List (Fin R × K) :=
  lv.map fun item => (item.1,sAdd item.2 x)

/-- Alternative action at a single sender timer commitment. Use the
joint forecast minimizer before the switching fee, retaining the live
fractional descent constraint. Only the completed round and the prior
command are used. No other timer or capture is rescheduled. -/
def timerProposal [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K)
    (old st : AlgState H R K) : List (Fin R × K) :=
  let best := chooseBayesErmList cfg p (timerRows cfg p old st) st.lastTarget
  (List.finRange R).map fun r =>
    let x := best.getD r.val s0
    (r, if old.levels.isEmpty || allowDownwardJump cfg p then x
        else sMax x (drainFloor p old.levels r))

/-- Difference per speaker-second on the two feasible commands, with
the downward limiter and motion costs. The two extra break prices are
separate so their uncertainty can be charged once. Positive favors the
alternative. Subsequent playback, including roughness, is scored separately. -/
def timerGain [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K)
    (old st : AlgState H R K) (proposal : List (Fin R × K)) : K :=
  let rows := timerRows cfg p old st
  let price (lv : List (Fin R × K)) :=
    let x := fun r => assocGet lv r s0
    sAdd (evalBayesErmScoreList cfg p rows st.lastTarget ((List.finRange R).map x))
      (motionPrice cfg p old.levels x)
  sDiv (sSub (price st.levels) (price proposal)) (AlgScalar.ofNat (max 1 R))

/-- Worst error from uncertain absorption of excess delay in a
fixed comparison. Use the same demand at each speaker on both sides,
so identical rises cancel. Prices are per speaker-second. -/
def timerCarryRadius (cfg : AlgConfig H R K) (p : DerivedParams K)
    (old st : AlgState H R K) (proposal : List (Fin R × K)) : K :=
  let bill := fun (lv : List (Fin R × K)) =>
    let x := fun r => assocGet lv r s0
    let enabled := drainEnabled cfg p old.levels x
    fun r => if enabled then drainBill cfg p (sSub (x r) (assocGet old.levels r s0)) else s0
  let issued := bill st.levels
  let other := bill proposal
  let span := (List.finRange R).foldl (fun acc r =>
    sAdd acc (AlgScalar.abs (sSub (issued r) (other r)))) s0
  sDiv (sMul (retentionShare p) (retentionCenter span)) (AlgScalar.ofNat (max 1 R))

/-- Relative cost of staying on two commanded buffers during a
surviving round. Only the difference of the two values is needed.
Each directed move has a feasibility bit and a one-time cost. -/
structure BufferReview (K : Type) where
  service : K
  exit : K
  additional : K
  toProposal : Bool × K
  toIssued : Bool × K
  deriving BEq

namespace BufferReview

/-- A surviving cycle earns the delivery difference. The exit charge
is already weighted by the probability of renewal in that cycle. -/
def flow (v : BufferReview K) : K := sAdd v.service v.exit

def survive (v : BufferReview K) : K :=
  sDiv v.additional (sAdd s1 v.additional)

/-- Either side can pay to move to the other command. An infeasible
descent cannot be used to bound the relative value. -/
def clip (v : BufferReview K) (z : K) : K :=
  let hi := if v.toProposal.1 then sMin z (sMax s0 v.toProposal.2) else z
  if v.toIssued.1 then sMax hi (sNeg (sMax s0 v.toIssued.2)) else hi

def step (v : BufferReview K) (z : K) : K :=
  v.clip (sAdd v.flow (sMul v.survive z))

/-- Closed form for the difference between the two continuation
values at the next review. Repricing an unchanged buffer incurs no
new transition charge. -/
def value (v : BufferReview K) : K :=
  v.clip (sMul (sAdd s1 v.additional) v.flow)

/-- The initial action is fixed on each side. Reoptimization starts
at the next review, and only on survival. -/
def gain (v : BufferReview K) (now : K) : K := sAdd now (sMul v.survive v.value)

end BufferReview

/-- A nominal change of delay can be paid for with pace, or by missing
audio on increases and skipping it on decreases. The symmetric pace
plan returns to normal speed, so it pays twice for changing speed.
The lower deadline must also pass the sender's actual descent test. -/
def bufferMove (cfg : AlgConfig H R K) (p : DerivedParams K)
    (src dst : List (Fin R × K)) : Bool × K :=
  let rs := List.finRange R
  let canMove := allowDownwardJump cfg p || rs.all fun r =>
    AlgScalar.le (drainFloor p src r) (assocGet dst r s0)
  let full := sDiv (sMul p.weights.missed cfg.rate) p.knobs.ermRoundDur
  let total := rs.foldl (fun acc r =>
    let d := AlgScalar.abs (sSub (assocGet dst r s0) (assocGet src r s0))
    sAdd acc (sSub (sMul full d) (refillCredit cfg p d))) s0
  (canMove, sDiv total (AlgScalar.ofNat (max 1 R)))

/-- Re-evaluate the actual two offers under the sender's surviving
delivery estimate. The charge for carrying excess delay out of this
regime uses the same old levels and renewal weight as timerGain.
No realized future deliveries or realized switch rates enter here. -/
def bufferReview [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K)
    (old st : AlgState H R K) (proposal : List (Fin R × K)) : BufferReview K :=
  let rows := (List.finRange R).map fun r =>
    let stats := decisionStats p old st r
    retainedFactors cfg p r st.lastTarget stats (speakerMissRisk cfg p st.edges r stats)
  let point := fun (lv : List (Fin R × K)) (r : Fin R) => assocGet lv r s0
  let price := fun lv => evalBayesErmScoreList cfg p rows st.lastTarget
    ((List.finRange R).map (point lv))
  let exit := fun lv => retentionPrice cfg p old.levels (point lv)
  let n := AlgScalar.ofNat (max 1 R)
  ⟨sDiv (sSub (price st.levels) (price proposal)) n,
    sDiv (sSub (exit st.levels) (exit proposal)) n, holdRounds p,
    bufferMove cfg p st.levels proposal, bufferMove cfg p proposal st.levels⟩

/-- Upper prices per speaker of one additional interruption on each
of the timer's two feasible commands. Identical commands have no
relative price uncertainty. No timer comparison is made at startup. -/
def bridgePair [BEq K] (cfg : AlgConfig H R K) (p : DerivedParams K)
    (old issued proposed : List (Fin R × K)) : K × K :=
  if old.isEmpty || issued == proposed then (s0,s0) else
    let per (lv : List (Fin R × K)) := sDiv
      (bridgePrice cfg p old (fun r => assocGet lv r s0)) (AlgScalar.ofNat (max 1 R))
    (per issued, per proposed)

/-- Reinsert the reserve on each side of the motion comparison. -/
def reservedGain (gain : K) (cuts : K × K) : K :=
  sAdd gain (sDiv (sSub cuts.1 cuts.2) (sAdd s1 s1))

/-- Prices per speaker-second for the raw offer and the command that
can actually be issued. The same full price is used on each side of
the limiter. A discounted fee affects only the raw menu. -/
structure CapPrices (K : Type) where
  menu : K
  full : K
  applied : K

def capPrices (cfg : AlgConfig H R K) (p : DerivedParams K) (prev : List (Fin R × K))
    (score : (Fin R → K) → K) (raw applied : Fin R → K) (fee : K) : CapPrices K :=
  let n := AlgScalar.ofNat (max 1 R)
  let full := fun x => sDiv (sAdd (score x) (jumpThreshold cfg p prev x)) n
  ⟨sDiv (sAdd (score raw) fee) n, full raw, full applied⟩

/-- Signed effect of the limiter and of restoring the full price.
Both are differences between the same two commands. -/
def CapPrices.limiter (a b : CapPrices K) : K :=
  sSub (sSub a.applied a.full) (sSub b.applied b.full)

def CapPrices.repricing (a b : CapPrices K) : K :=
  sSub (sSub a.full a.menu) (sSub b.full b.menu)

def CapPrices.allowance (a b : CapPrices K) (limit : K) : K :=
  sMax s0 (sMin limit (sAdd (a.limiter b) (a.repricing b)))

/-- Worst forecast regrets of keeping the issued command and taking
the alternative, in that order. The endpoints allow a common fraction
of the pace credit and independent fractions of the two break prices.
This comparison leaves changes in future playback in the Bellman residual. -/
def timerRegrets (gain issuedPace proposedPace : K) (cuts : K × K) : K × K :=
  let change := sSub proposedPace issuedPace
  let hi := sAdd (sAdd gain (sMax s0 change)) cuts.1
  let lo := sSub (sAdd gain (sMin s0 change)) cuts.2
  (sMax s0 hi, sMax s0 (sNeg lo))

/-- Minimize worst forecast regret among the two deterministic choices.
Keep the actual command on a tie. -/
def preferProposal (regrets : K × K) : Bool := AlgScalar.lt regrets.2 regrets.1

/-- Extra worst-case forecast regret of the live choice over the
better of these two pure choices. This is a decision diagnostic. -/
def timerKeepGap (regrets : K × K) : K := sMax s0 (sSub regrets.1 regrets.2)

/-- Uniform allowance for transferring the local comparison to the
timer term. The remaining continuation price is separate. -/
def timerGapAllowance (cfg : AlgConfig H R K) (p : DerivedParams K) : K :=
  let pace := refillCredit cfg p (drainStep p)
  let cut := sMax s0 (sDiv p.weights.discontinuities p.knobs.ermRoundDur)
  sDiv (sAdd pace cut) (sAdd s1 s1)

/-- One reciprocal step in the empirical weight, priced at one
deadline. Empty and local histograms have no renewal rounding. -/
def reportRounding [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K)
    (r : Fin R) (n : Nat) : K :=
  if cfg.host r = cfg.sender then s0 else
    let d := AlgScalar.ofNat (n + max 1 (forecastBlocks cfg p r n))
    sMul (forecastMissPrice cfg p) (sDiv (AlgScalar.ofNat n) (sMul d (sAdd d s1)))

abbrev timerBin (p : DerivedParams K) (r : Fin R) (lv : List (Fin R × K)) : Nat :=
  gridFloorIdx (max 1 p.knobs.latGrid) p.knobs.maxLat (assocGet lv r s0)

/-- Rounding cancels when the two feasible commands use the same
delivery bin, even if their timing and transition costs differ. -/
def timerRounding [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K)
    (old st : AlgState H R K) (proposal : List (Fin R × K)) : K :=
  let total := (List.finRange R).foldl (fun acc r =>
    sAdd acc (if timerBin p r st.levels == timerBin p r proposal then s0
      else sMul (sQ 2 1) (reportRounding cfg p r (decisionStats p old st r).total))) s0
  sDiv total (AlgScalar.ofNat (max 1 R))

/-- Late reports still priced as possible entries after all the
observed links and the suffix maximum. Even knowing every missing
neighbor cannot give more additional credit than this. -/
def pairRoom (p : DerivedParams K) (s : AlgSpeakerStats K) (j : Nat) : Nat :=
  let row := entryCounts p.knobs.latGrid s.total s.counts s.neighbors.1
  min (s.total - (s.counts.take (j+1)).sum) (entryCeiling row j)

/-- Upper price of restoring links on one side of a fixed comparison.
Improving the incumbent can reverse a positive gain. Improving the
proposal can reverse a negative one. Matching delivery bins cancel. -/
def timerPairSide [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K)
    (old st : AlgState H R K) (proposal : List (Fin R × K)) (issued : Bool) : K :=
  let bin := fun (lv : List (Fin R × K)) r =>
    gridFloorIdx (max 1 p.knobs.latGrid) p.knobs.maxLat (assocGet lv r s0)
  let price := sMul p.weights.discontinuities (sDiv cfg.rate (AlgScalar.ofNat cfg.capBlock))
  let total := (List.finRange R).foldl (fun acc r =>
    let i := bin st.levels r
    let j := bin proposal r
    let s := decisionStats p old st r
    let d := s.total + max 1 (forecastBlocks cfg p r s.total)
    sAdd acc (if i == j then s0 else
      sMul price (sDiv (AlgScalar.ofNat (pairRoom p s (if issued then i else j)))
        (AlgScalar.ofNat d)))) s0
  sDiv total (AlgScalar.ofNat (max 1 R))

/-- Uniform price of rounding both endpoints, per speaker-second.
For k base blocks and n reports, (k+n)² ≥ 4kn. -/
def timerRoundingCap (cfg : AlgConfig H R K) (p : DerivedParams K) : K :=
  sDiv (forecastMissPrice cfg p) (AlgScalar.ofNat (2 * max 1 p.knobs.priorBlocks))

/-- Only uncertainty beyond the observed gain can reverse a decision.
This price concerns a binary choice. The magnitude of the forecast
itself still has the larger error reported by `timerRounding`. -/
def timerDecisionRounding (gain error : K) : K :=
  sMax s0 (sSub error (AlgScalar.abs gain))

/-- Price uncertainty at the earlier test of a large rise or fall.
The alternatives here are the previous grid point and the unrestricted
proposal, before capping or limiting descent. Reuse the timer's one-sided
pair budget with those two level lists. The gain and fee are group totals.
Return the signed margin, adverse change and possible regret per speaker.
An initial or smooth proposal bypasses this comparison. -/
def jumpPairRisk [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K)
    (old st : AlgState H R K) (best : Fin R → K) (gain : K) : K × K × K :=
  if isLargeStep p old.levels best then
    let levels := fun f : Fin R → K => (List.finRange R).map fun r => (r, f r)
    let fee := jumpThreshold cfg p old.levels best
    let margin := sDiv (sSub gain fee) (AlgScalar.ofNat (max 1 R))
    let holding := { st with levels := levels (previousGrid p old.levels) }
    let room := timerPairSide cfg p old holding (levels best) (AlgScalar.lt fee gain)
    (margin, room, timerDecisionRounding margin room)
  else (s0, s0, s0)

/-- Only predicted disadvantages support retaining the issued action.
Bound confidence by the price of a full second of missed outputs. -/
def timerMargin (missRate gain : K) : K :=
  sMax s0 (sMin missRate (sNeg gain))

/-- Predicted opportunity on this pair. Capping at the nominal
miss rate limits the part assigned to the estimate. Excess actual
gain remains in the conditional continuation error. -/
def BufferReview.credit (v : BufferReview K) (missRate now : K) : K :=
  timerMargin missRate (sNeg (v.gain now))

/-- Signed contribution of a paired replay to the unexplained cost.
On a change recommendation pay only the gain above the assigned
credit. Otherwise keep both signs. Average before clipping. -/
def reviewResidual (forecast credit gain : K) : K :=
  if AlgScalar.lt s0 forecast then sMax s0 (sSub gain credit) else gain

/-- At a noninitial timer commitment the only messages carrying the new
levels are the already gated sync packets. Keep the previous schedule,
switch frame, clock information, packet order and send log unchanged. -/
def useTimerProposal (levels : List (Fin R × K)) (st : AlgState H R K)
    (act : AlgAction H R K) : AlgState H R K × AlgAction H R K :=
  let sends := act.sends.map fun (dst, msg, sym) =>
    match msg with
    | .sync info => (dst, AlgMsg.sync {info with levels}, sym)
    | _ => (dst, msg, sym)
  ({st with levels}, {act with sends})

/-- Marginal cost of increasing the first command beyond a common
deadline. Clipping both the levels and the sync anchor can only reduce
their distances. The tracking derivative is signed. -/
def openingSlope (cfg : AlgConfig H R K) (p : DerivedParams K) (renewal target level : K) : K :=
  let price := sMul (openingShare cfg p renewal)
    (sDiv (sMul p.weights.missed cfg.rate) p.knobs.ermRoundDur)
  sAdd (sAdd price p.weights.latency)
    (sMul p.weights.tracking (sSub (sAdd level level) (sAdd target target)))

/-- Total seconds of initial fill across all speakers. Beyond a grid
deadline the only possible reward for increasing delay is the remaining
decline in the miss term, including any credit on blocked rows. -/
def openingLimitAt (cfg : AlgConfig H R K) (p : DerivedParams K) (renewal target : K)
    (rows : Fin R → List K) (j : Nat) : K :=
  let g := max 1 p.knobs.latGrid
  let L := gridPoint g p.knobs.maxLat j
  let slope := openingSlope cfg p renewal target L
  if AlgScalar.lt s0 slope then
    let pen := sAdd (sMul p.weights.missed cfg.rate)
      (sMul p.weights.discontinuities (sDiv cfg.rate (AlgScalar.ofNat cfg.capBlock)))
    let mass := (List.finRange R).foldl (fun a r =>
      sAdd a (sSub ((rows r).getD j s1) ((rows r).getD g s1))) s0
    sAdd (sMul (AlgScalar.ofNat R) L) (sDiv (sMul pen mass) slope)
  else sMul (AlgScalar.ofNat R) p.knobs.maxLat

/-- Use all grid points, including the horizon itself. -/
def openingLimit (cfg : AlgConfig H R K) (p : DerivedParams K) (renewal target : K)
    (rows : Fin R → List K) : K :=
  (cheapestCap (max 1 p.knobs.latGrid) (openingLimitAt cfg p renewal target rows)).2

/-- Seconds released from the one-time reserve across all speakers.
The recurring part of the balance pays for the rest of the initial fill.
Abrupt descent has no initial reserve. -/
def openingRefund (cfg : AlgConfig H R K) (p : DerivedParams K) (limit : K) : K :=
  if allowDownwardJump cfg p then s0 else
    let weight := sMax s0 (sSub (sSub s1 (startupShare cfg p)) (refillShare p))
    sMul weight (sSub (sMul (AlgScalar.ofNat R) p.knobs.maxLat) limit)

/-- Distribution before mixing in the empirical counts. This is the
same effective sample size as in the sender's risk table. -/
def forecastShare [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K)
    (r : Fin R) (st : AlgSpeakerStats K) : K :=
  let k := max 1 (forecastBlocks cfg p r st.total)
  sDiv (AlgScalar.ofNat k) (AlgScalar.ofNat (st.total + k))

def forecastLate [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K)
    (edges : List (H × AlgEdgeEst K)) (r : Fin R) (st : AlgSpeakerStats K) (j : Nat) : K :=
  let risk := if coldSyncBlocked cfg p edges r st then s1 else deliveryPrediction cfg p edges r st j
  sDiv risk (forecastShare cfg p r st)

/-- Two arrival deadlines give three cells. Their masses change by
the two endpoint errors (up to sign) and their difference. -/
def cellVariation (a b : K) : K :=
  sMax (sMax (AlgScalar.abs a) (AlgScalar.abs b)) (AlgScalar.abs (sSub a b))

/-- Compare two distributions at the actual deadline tests. On a
replay the second distribution puts all its mass on the observed cell. -/
def timerDiscrepancy [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K)
    (old st : AlgState H R K) (proposal : List (Fin R × K)) (late : Fin R → Nat → K) : K :=
  (List.finRange R).foldl (fun acc r =>
    let i := timerBin p r st.levels
    let j := timerBin p r proposal
    let err := fun n =>
      sSub (forecastLate cfg p st.edges r (decisionStats p old st r) n) (late r n)
    sMax acc (if i == j then s0 else cellVariation (err i) (err j))) s0

/-- Upper bound on the prior contribution in objective units for one speaker. -/
def priorCharge [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K)
    (r : Fin R) (st : AlgSpeakerStats K) : K :=
  let pen := sAdd (sMul p.weights.missed cfg.rate)
    (sMul p.weights.discontinuities (sDiv cfg.rate (AlgScalar.ofNat cfg.capBlock)))
  sMul pen (forecastShare cfg p r st)

/-- Price of a unit change in the delivery distribution at a timer.
The two deadlines partition time into three bins. A change of total
variation δ on these bins costs at most δ times this price. Reports,
paired counts, and the two commands are held fixed in this comparison. -/
def timerForecastScale [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K)
    (old st : AlgState H R K) (proposal : List (Fin R × K)) : K :=
  let total := (List.finRange R).foldl (fun acc r =>
    sAdd acc (if timerBin p r st.levels == timerBin p r proposal then s0
      else priorCharge cfg p r (decisionStats p old st r))) s0
  sDiv total (AlgScalar.ofNat (max 1 R))

/-- The blocked row has no reports. Only the range of the timing credit
can move its ranking, even though its miss risk is constant. -/
def decisionPriorCharge [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K)
    (edges : List (H × AlgEdgeEst K)) (tgt : K) (r : Fin R) (st : AlgSpeakerStats K) : K :=
  if coldSyncBlocked cfg p edges r st then
    let g := max 1 p.knobs.latGrid
    let factor := fun j => missPriceShare cfg p tgt (gridPoint g p.knobs.maxLat j)
    sMul (forecastMissPrice cfg p) (sSub (factor 0) (factor g))
  else priorCharge cfg p r st

/-- Synchronization cost of a delay vector around one common anchor. -/
def syncAt (p : DerivedParams K) (lv : Fin R → K) (a : K) : K :=
  (List.finRange R).foldl (fun total r =>
    let d := sSub (lv r) a
    sAdd total (sMul p.weights.sync (sMul d d))) s0

/-- The deadline score selects its best anchor on the same quadratic grid. -/
def gridSpread (p : DerivedParams K) (lv : Fin R → K) : K :=
  let g := max 1 p.knobs.latGrid
  (cheapestCap g fun j => syncAt p lv (gridPoint g p.knobs.maxLat j)).2

/-- The actual command need not lie on the grid. The unnormalized variance
prices the change in spread when restoring the fractional delays. -/
def levelMean (lv : Fin R → K) : K :=
  if R = 0 then s0 else
    sDiv ((List.finRange R).foldl (fun total r => sAdd total (lv r)) s0) (AlgScalar.ofNat R)

def levelSpread (p : DerivedParams K) (lv : Fin R → K) : K :=
  syncAt p lv (levelMean lv)

/-- Extra latency and tracking price when the downward limit raises a level.
Keep the sign of the tracking change, including moves toward the target. -/
def floorPrice (p : DerivedParams K) (target raw chosen : K) : K :=
  sMul (sSub chosen raw) (sAdd p.weights.latency
    (sMul p.weights.tracking (sSub (sAdd chosen raw) (sAdd target target))))

/-- Reduction in the miss term between grid deadlines. This includes
the timing credit on predicted misses. No new bin earns no reduction. -/
def retainedDelivery (cfg : AlgConfig H R K) (p : DerivedParams K)
    (row : List K) (raw retained : K) : K :=
  let idx := gridFloorIdx (max 1 p.knobs.latGrid) p.knobs.maxLat
  let penalty := sAdd (sMul p.weights.missed cfg.rate)
    (sMul p.weights.discontinuities (sDiv cfg.rate (AlgScalar.ofNat cfg.capBlock)))
  sMul penalty (sSub (row.getD (idx raw) s1) (row.getD (idx retained) s1))

/-- Positive part of the change in relative prices. A nonlinear run price
is applied after pooling reports and the prior, so the two endpoints
must be compared after pricing. -/
def intervalCharge (cfg : AlgConfig H R K) (p : DerivedParams K)
    (reported forecast : List K) (i j : Nat) : K :=
  let raw := sSub (reported.getD i s1) (reported.getD j s1)
  let combined := sSub (forecast.getD i s1) (forecast.getD j s1)
  sMul (forecastMissPrice cfg p) (sMax s0 (sSub raw combined))

/-- Direct contribution of the change in interval mass. This calculation
reads four survival probabilities and never evaluates either level score. -/
def intervalMovement (cfg : AlgConfig H R K) (p : DerivedParams K)
    (before after : List K) (i j : Nat) : K :=
  let pen := sAdd (sMul p.weights.missed cfg.rate)
    (sMul p.weights.discontinuities (sDiv cfg.rate (AlgScalar.ofNat cfg.capBlock)))
  let gap := fun t : List K => sSub (t.getD i s1) (t.getD j s1)
  sMul pen (sSub (gap after) (gap before))

/-- Error in the predicted benefit of waiting, priced only on the
blocks between two deadlines. The synchronization anchor cancels. -/
def waitingError (cfg : AlgConfig H R K) (p : DerivedParams K)
    (before after : Fin R → List K) (x z : Fin R → K) : K :=
  let idx := gridFloorIdx (max 1 p.knobs.latGrid) p.knobs.maxLat
  (List.finRange R).foldl (fun a r => sAdd a
    (intervalMovement cfg p (before r) (after r) (idx (x r)) (idx (z r)))) s0

/-- Worst underprediction starting at the projected forecast deadline.
Earlier deadlines are excluded. Staying put gives zero. -/
def waitingPeak (cfg : AlgConfig H R K) (p : DerivedParams K)
    (before after : List K) (i : Nat) : K :=
  sNeg (cheapestCap (max 1 p.knobs.latGrid) fun j =>
    sNeg (intervalMovement cfg p before after i (max i j))).2

def waitingEnvelope (cfg : AlgConfig H R K) (p : DerivedParams K)
    (before after : Fin R → List K) (x : Fin R → K) : K :=
  let idx := gridFloorIdx (max 1 p.knobs.latGrid) p.knobs.maxLat
  (List.finRange R).foldl (fun a r => sAdd a
    (waitingPeak cfg p (before r) (after r) (idx (x r)))) s0

/-- Forecast cost that could be saved by optimizing with the limiter
already in place. This quantity uses only the sender's information.
Skip a second search if projection preserves the forecast minimum. -/
def forecastRefit [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K)
    (prev : List (Fin R × K)) (q : Fin R → List K) (tgt : K) (best : Fin R → K) : K :=
  let rs := List.finRange R
  let score := fun x => evalBayesErmScoreList cfg p (rs.map q) tgt (rs.map x)
  let applied := score (projectOffer cfg p prev best)
  if AlgScalar.le applied (score best) then s0
  else sSub applied (score (chooseReachable cfg p prev q tgt))

/-- Price the extra time of each rescue. Ignore only the sync cost
at the *new* command. A long delay that rescues many blocks can still
be worse than staying at the projected forecast. -/
def pricedPeak (cfg : AlgConfig H R K) (p : DerivedParams K)
    (row : List K) (tgt x : K) : K :=
  let g := max 1 p.knobs.latGrid
  sNeg (cheapestCap g fun j =>
    let y := sMax x (gridPoint g p.knobs.maxLat j)
    sSub (floorPrice p tgt x y) (retainedDelivery cfg p row x y)).2

def pricedWaiting (cfg : AlgConfig H R K) (p : DerivedParams K)
    (rows : Fin R → List K) (tgt : K) (x : Fin R → K) : K :=
  sAdd (gridSpread p x) ((List.finRange R).foldl (fun a r => sAdd a
    (pricedPeak cfg p (rows r) tgt (x r))) s0)

structure WaitingCost (K : Type) where
  refit : K
  envelope : K
  priced : K

def WaitingCost.bound (a : WaitingCost K) : K := sMin (sAdd a.refit a.envelope) a.priced

/-- A charge for the forecast ceiling independent of the hindsight
minimizer. Only the receipt error requires future data. -/
def waitingCost [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K)
    (prev : List (Fin R × K)) (q receipts : Fin R → List K) (tgt : K) (best : Fin R → K) : WaitingCost K :=
  let x := projectOffer cfg p prev best
  ⟨forecastRefit cfg p prev q tgt best, waitingEnvelope cfg p q receipts x, pricedWaiting cfg p receipts tgt x⟩

/-- Reoptimize the common synchronization anchor and all speaker levels,
allowing only increases from x. With future rows this is a hindsight
benchmark. With predicted rows it uses only the sender's inputs. -/
def chooseLater (cfg : AlgConfig H R K) (p : DerivedParams K)
    (rows : Fin R → List K) (tgt : K) (x : Fin R → K) : Fin R → K :=
  let idx := gridFloorIdx (max 1 p.knobs.latGrid) p.knobs.maxLat
  let floor := (List.finRange R).map fun r => idx (x r)
  chooseIndexedLevels cfg p rows tgt fun r j => max j (floor.getD r.val 0)

/-- A target and receipt window weighted by the blocks it actually
covers. The weight can also include the path's likelihood. -/
structure WaitingSample (K : Type) where
  weight : K
  target : K
  rows : List (List K)

def waitingTotal (data : List (WaitingSample K)) (f : WaitingSample K → K) : K :=
  data.foldr (fun d a => sAdd (sMul d.weight (f d)) a) s0

/-- Fit one joint command for all observations with the same starting
vector. Average the target as well as the table. Empty evidence leaves
the command unchanged. Only training observations belong in data. -/
def fitLater (cfg : AlgConfig H R K) (p : DerivedParams K)
    (data : List (WaitingSample K)) (x : Fin R → K) : Fin R → K :=
  let mass := waitingTotal data (fun _ => s1)
  if AlgScalar.lt s0 mass then
    let mean := fun f => sDiv (waitingTotal data f) mass
    let rows := (List.finRange R).map fun r =>
      (List.range (max 1 p.knobs.latGrid + 1)).map fun j =>
        mean fun d => (d.rows.getD r.val []).getD j s1
    chooseLater cfg p (fun r => rows.getD r.val []) (mean WaitingSample.target) x
  else x

/-- The physical service time priced on the sender's delay grid. -/
def physicalDelay (cfg : AlgConfig H R K) (p : DerivedParams K) (r : Fin R)
    (capture arrival : K) : K :=
  sAdd (sAdd (sAdd (sSub arrival capture) (cfg.speakerLead r)) (cfg.outBlockDur r))
    (sAdd (sDiv (AlgScalar.ofNat p.lookahead) cfg.rate) p.knobs.delayPad)

/-- Arrival is the first time the transport makes the block available,
even when feedback never arrives. -/
def physicalBlock (cfg : AlgConfig H R K) (p : DerivedParams K) (r : Fin R)
    (capture : K) (arrival : Option K) (st : AlgSpeakerStats K) : AlgSpeakerStats K :=
  match arrival with
  | none => recordLost st
  | some t => recordDelay p.knobs st (physicalDelay cfg p r capture t)

/-- Inclusive source block indices for one position. The open lookahead
interval excludes the right endpoint at an integral position. -/
def blockRange (bs la : Nat) (x : K) : Nat × Nat :=
  let base := AlgScalar.floorNat x
  let right := if AlgScalar.lt (AlgScalar.ofNat base) x then la else la - 1
  ((base - (la - 1)) / bs, (base + right) / bs)

structure BlockDemand (K : Type) where
  blocks : Nat × Nat
  level : K
  deriving BEq, Inhabited

abbrev Requests (K : Type) := Option (BlockDemand K) × Option (BlockDemand K)

/-- Enumerate the distinct attempts by running the regulator with an open
guard and then excluding its first answer. No cache or receipt data enter. -/
def requests (u : K) (ctrl : Playout K) (target : K) (last : Option (PlayMemory K)) (k : Nat)
    (window : K → Option (BlockDemand K)) : Option (Requests K) :=
  let attempt := availablePosition u ctrl target last k
  (attempt (fun _ => true)).map fun x =>
    let second := attempt (fun y => AlgScalar.lt x y || AlgScalar.lt y x)
    (window x, second.bind window)

/-- Use the grid point priced for the command on the candidate's side
of the switch. Commands may lie between two grid points. -/
def demandAt (bs la sw : Nat) (old new x : K) : Option (BlockDemand K) :=
  if AlgScalar.lt x s0 then none
  else some ⟨blockRange bs la x, if AlgScalar.lt x (AlgScalar.ofNat sw) then old else new⟩

def requestAt [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K)
    (h : H) (st : AlgState H R K) (now : K) (r : Fin R) (orig : K) :
    Option (PlayMemory K) → Nat → Option (Requests K) :=
  let old := gridSnap p (assocGet st.prevLevels r s0)
  let new := gridSnap p (assocGet st.levels r s0)
  if stepAskedFenceOk cfg p h st now then
    match st.capRef with
    | none => fun _ _ => none
    | some (ref, read, _) => fun last k =>
      requests p.knobs.speedBound p.playout (stepAskedTarget cfg p h st r orig ref read k)
        last k (demandAt cfg.capBlock p.lookahead st.switchFrame old new)
  else fun _ _ => none

def BlockDemand.ready (q : BlockDemand K) (ok : Nat → K → Bool) : Bool :=
  (List.range' q.blocks.1 (q.blocks.2 + 1 - q.blocks.1)).all (fun b => ok b q.level)

def served (q : Requests K) (ok : Nat → K → Bool) : Bool :=
  q.1.any (·.ready ok) || q.2.any (·.ready ok)

/-- Delay of the first complete candidate relative to a callback.
The two budgets are supplied by the caller. A tie at either cutoff
does not count as an earlier receipt. -/
inductive WaitBand where
  | withinBlock
  | withinHorizon
  | beyond
  deriving BEq, Inhabited, Repr

/-- Classify a missed request once, even if both candidate windows
are incomplete. The flag records whether every window is too early
even at the physical lower bound. These are observations of fixed
requests. They are never sent back to the controller. -/
def requestMiss (q : Requests K) (first : Nat → Option K) (earliest : Nat → K)
    (asked blockEnd horizon : K) : Option (Bool × WaitBand) :=
  let available := fun t => served q fun b _ => (first b).any fun a => AlgScalar.lt a t
  if available asked then none
  else
    let blocked := !(served q fun b _ => AlgScalar.lt (earliest b) asked)
    let band := if available blockEnd then WaitBand.withinBlock
      else if available horizon then WaitBand.withinHorizon else WaitBand.beyond
    some (blocked, band)

structure Service where
  grid : Bool
  strict : Bool
  inclusive : Bool
  deriving Inhabited, BEq, Repr

/-- Earliest possible callback from the first output of the device
block, using only the hardware lead and the physical clock envelope. -/
def requestFloor (cfg : AlgConfig H R K) (r : Fin R) (firstOutput : K) : K :=
  sSub firstOutput (sMul (sExp maxClockLogRateK) (cfg.speakerLead r))

/-- Compare identical requests at the priced grid deadline and at the
true callback. Bracket ties without assuming zero probability. -/
def service (cfg : AlgConfig H R K) (p : DerivedParams K) (r : Fin R)
    (capture : Nat → K) (first : Nat → Option K) (asked : K) (q : Requests K) : Service :=
  ⟨served q fun b level => (first b).any fun t =>
      AlgScalar.le (physicalDelay cfg p r (capture b) t) level,
   served q fun b _ => (first b).any fun t => AlgScalar.lt t asked,
   served q fun b _ => (first b).any fun t => AlgScalar.le t asked⟩

def Service.gridMiss (s : Service) : Nat := (!s.grid).toNat
def Service.early (s : Service) : Nat := (s.grid && !s.strict).toNat
def Service.slack (s : Service) : Nat := (!s.grid && s.strict).toNat
def Service.upper (s : Service) : Nat := s.gridMiss + s.early - s.slack
def Service.lower (s : Service) : Nat := (!s.inclusive).toNat

/-- The raw miss fraction at every grid point, with zero for an empty
window. Losses and delays beyond the grid stay in the denominator. -/
def rawTable (grid : Nat) (st : AlgSpeakerStats K) : List K :=
  (List.range (max 1 grid + 1)).map fun j =>
    let onTime := ((List.range (j + 1)).map fun i => st.counts.getD i 0).sum
    sDiv (AlgScalar.ofNat (st.total - min st.total onTime)) (AlgScalar.ofNat (max 1 st.total))

/-- A table with every block on time isolates the synchronization,
latency and tracking terms without changing the optimizing grid anchor. -/
def onTimeTable (grid : Nat) : List K := List.replicate (max 1 grid + 1) s0

/-- Deduct the full price of the committed levels from a bound on their
total score. The remainder is available to pay for late source blocks. -/
def lateBudget (bound hindsight command : K) : K :=
  sAdd bound (sSub hindsight command)

structure WindowTerms (K : Type) where
  applied : K
  alternative : K
  hysteresis : K
  prior : K
  reporting : K
  drift : K
  rejected : K
  deriving Inhabited

/-- All terms are in score units summed over speakers. The signed changes
refer to the same pair of delay vectors. A common loss at both levels cancels.
The target at the decision is held fixed for this comparison. -/
def compareWindow [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K)
    (tgt : K) (forecast reported past future : List (List K))
    (applied best alternative : List K) : WindowTerms K :=
  let score := fun tab => evalBayesErmScoreList cfg p tab tgt
  let gap := fun tab => sSub (score tab applied) (score tab alternative)
  let held := score forecast applied
  let opt := score forecast best
  let other := score forecast alternative
  let later := score future applied
  let ref := score future alternative
  let empirical := gap reported
  let physical := gap past
  ⟨later, ref, sSub held opt, sSub empirical (sSub held other),
    sSub physical empirical, sSub (sSub later ref) physical, sSub other opt⟩

end Unisono.Solutions.Adaptive.UnifiedTightWindowKernel
