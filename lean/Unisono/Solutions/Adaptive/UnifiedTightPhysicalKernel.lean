-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Solutions.Adaptive.UnifiedTightDemandKernel

/-!
# Original audio packet on the sender's delivery grid

Use the actual per-link packet ordinal, including earlier sends in the
same batch. The loss tests are disjoint by priority. They do not require
independent outages, storms or packet draws.
-/
@[expose] public section

namespace Unisono.Solutions.Adaptive.UnifiedTightPhysicalKernel

open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedTightWindowKernel

variable {K H Msg : Type} {R : Nat} [prior : Unisono.Spec.WorldPrior K]

/-- Negative part of a device's initial time, averaged over its normal draw. -/
def meanEarlyStart [WorldScalar K] (pi : K) : K :=
  sMul prior.startupStd (sDiv s1 (AlgScalar.sqrt (sMul (sQ 2 1) pi)))

/-- Expected outputs strictly before source frame zero, per speaker.
Only the clock envelope and the last partial sample separate the bounds. -/
def preCaptureBounds [WorldScalar K] (pi rate : K) : K × K :=
  let lead := meanEarlyStart pi
  (sMul (sMul rate (sExp (sNeg maxClockLogRateK))) lead,
    sAdd (sMul (sMul rate (sExp maxClockLogRateK)) lead) s1)

/-- Maximum physical time to a local timer with reading increment `delay`. -/
def probeWaitSeconds [WorldScalar K] (delay : K) : K :=
  sMul (sExp maxClockLogRateK) delay

/-- Outputs at or after first capture handover that can already have been
requested by the probe deadline. A request can commit an entire block.
The extra frame includes the first output in the interval. -/
def probeCommittedFrames [WorldScalar K] (cfg : AlgConfig H R K) (r : Fin R) (delay : K) : K :=
  let fastest := sExp maxClockLogRateK
  let ahead := sMul fastest (sAdd (cfg.speakerLead r) (cfg.outBlockDur r))
  sAdd s1 (sMul cfg.rate (sMul fastest (sAdd (probeWaitSeconds delay) ahead)))

/-- A surviving transmission must outlast either the link's storm-loss
interval or both storms. The shared channel samples its own shifted clock. -/
def stormRelease [WorldScalar K] (loss medium channel : K → K) (offset leave : K) : K :=
  sAdd leave (sMin (loss leave) (sMax (medium leave) (channel (sAdd leave offset))))

/-- Within a regime the beacon release time is nondecreasing, including
at phase wraps. A redraw before release could allow an earlier wake. -/
def beaconRelease [WorldScalar K] (regime : K → Int) (wait : K → K) (t : K) : K :=
  let z := sAdd t (wait t)
  if regime t = regime z then z else t

/-- A packet sent during a loss interval is discarded. A later send
must survive the work that arrived while waiting for the first interval
to clear. Every finite number of rechecks gives a lower bound. Stop
when the next check would inspect the same instant. -/
def clearLoss [WorldScalar K] (step : K → K) : Nat → K → K
  | 0, t => step t
  | n+1, t =>
    let next := step t
    if AlgScalar.lt t next then clearLoss step n next else next

/-- Persistent jitter is driven by a regime and a redrawn mark.
The modulation is bounded below by exp(-volatility). A route jump
has zero volatility. Packet-specific jitter has no such guarantee. -/
structure DelayMark (K : Type) where
  regime : K → Int
  index : K → Int
  scale : Int → K
  volatility : Int → K
  value : Int → K

def DelayMark.minimum [WorldScalar K] (d : DelayMark K) (t : K) : K :=
  sMul (sMul (d.scale (d.regime t)) (sExp (sNeg (d.volatility (d.regime t)))))
    (sMax s0 (d.value (d.index t)))

/-- The actual observation of the mark comes after left and before
the actual base time. If the base time already exceeds the candidate
nothing is owed. Otherwise both indices must be constant through it. -/
def DelayMark.extend [WorldScalar K] (d : DelayMark K) (left base : K) : K :=
  let candidate := sAdd base (d.minimum left)
  if d.regime left = d.regime candidate ∧ d.index left = d.index candidate then candidate else base

structure PathDelays (K : Type) where
  tx : DelayMark K
  route : DelayMark K
  link : DelayMark K
  rx : DelayMark K

/-- The two link terms are sampled at release, even when the MAC
subsequently queues the packet. The receiver samples at arrival. -/
def PathDelays.reach [WorldScalar K] (d : PathDelays K)
    (leave release transmit propagation txNic rxNic : K) : K :=
  let tx := d.tx.extend leave transmit
  let route := d.route.extend release tx
  let link := d.link.extend release route
  let arrival := sAdd (sAdd link txNic) propagation
  sAdd (d.rx.extend arrival arrival) rxNic

/-- The log coupling changes by at most the magnitude of the supplied
modulation coefficient within a regime. A send after the predicted end of the backlog already
pays for the wait. A redraw before that end voids this witness. -/
def stormShare [WorldScalar K] (regime : K → Int) (nominal : K → K)
    (sample finish transmit : K) : K :=
  if AlgScalar.lt transmit finish && decide (regime sample = regime finish) then
    sMin s1 (sMul (nominal sample) (sExp (sNeg (AlgScalar.abs prior.couplingMod))))
  else s0

/-- An extra second spent waiting can drain both queues. Allocate at
most one second of credit per second of waiting, giving the longer
residual first choice. The maximum tries both orders, including ties. -/
def stormAllowance [WorldScalar K] (a b x y : K) : K :=
  let offer := fun u v r s =>
    sAdd (sMul u r) (sMul (sMin v (sSub s1 u)) s)
  sMax (offer a b x y) (offer b a y x)

/-- Earliest transmission including the unavoidable part of two storm
delays. Both workloads are sampled at departure, in different clock
coordinates. Only the channel's coupling depends on the link release. -/
def stormTransmit [WorldScalar K] (medium channel : K → K) (offset : K)
    (hostReg linkReg : K → Int) (hostCoeff linkCoeff : K → K)
    (leave release transmit : K) : K :=
  let m := sAdd leave (medium leave)
  let c := sAdd leave (channel (sAdd leave offset))
  let a := stormShare hostReg hostCoeff leave m transmit
  let b := stormShare linkReg linkCoeff release c transmit
  let x := sMax s0 (sSub m transmit)
  let y := sMax s0 (sSub c transmit)
  sAdd transmit (stormAllowance a b x y)

/-- A later transmission bound may straddle a redraw and lose an
earlier persistent jitter witness. Keep both arrival bounds. -/
def PathDelays.stormReach [WorldScalar K] (d : PathDelays K)
    (leave release transmit later propagation txNic rxNic : K) : K :=
  let first := d.reach leave release transmit propagation txNic rxNic
  if AlgScalar.lt transmit later then
    sMax first (d.reach leave release later propagation txNic rxNic)
  else first

/-- First possible observation for a block available at t. Recheck
only loss gates. Work arriving behind a queued packet cannot delay it
at an ordinary FIFO server. Zero rechecks gives the one-pass bound. -/
def readyAfter [WorldScalar K] (delays : PathDelays K) (rechecks : Nat)
    (sender survive link outage hol wake receiver : K → K)
    (storm : K → K → K → K) (propagation txNic rxNic t : K) : K :=
  let leave := clearLoss survive rechecks (sAdd t (sender t))
  let release := sAdd leave (link leave)
  let clear := clearLoss (fun x => sAdd x (outage x)) rechecks release
  let transmit := wake (sAdd clear (hol clear))
  let later := storm leave clear transmit
  let reach := delays.stormReach leave clear transmit later propagation txNic rxNic
  sAdd reach (receiver reach)

/-- Only sends to this destination advance its packet sequence. -/
def systematicIndex [DecidableEq H] (dst : H) (symbol : Nat × Nat) (start : Nat) :
    List (H × Msg × Option (Nat × Nat)) → Option Nat
  | [] => none
  | (h,_,s) :: sends =>
    if h = dst then
      if s = some symbol then some start else systematicIndex dst symbol (start+1) sends
    else systematicIndex dst symbol start sends

inductive Loss where
  | outage | storm | mac | drop
  deriving BEq, Repr

def packetLoss (outage storm mac drop : Bool) : Option Loss :=
  if outage then some .outage else if storm then some .storm
  else if mac then some .mac else if drop then some .drop else none

/-- Loss environment at the instant of a send. The MAC threshold is
the probability that the first attempt and all permitted retries fail. -/
structure LossInputs (K : Type) where
  outage : Bool
  storm : Bool
  mac : K
  drop : K
  /-- Same regime and release time, with just the two storm boosts removed. -/
  quietMac : K
  deriving Inhabited

def LossInputs.sample [WorldScalar K] (x : LossInputs K) (u v : K) : Option Loss :=
  packetLoss x.outage x.storm (AlgScalar.lt u x.mac) (AlgScalar.lt v x.drop)

/-- Average over just the two fresh uniforms. Keep the common environment
fixed, including any correlation between the two thresholds. -/
def LossInputs.risk [WorldScalar K] (x : LossInputs K) : K :=
  if x.outage || x.storm then s1 else sAdd x.mac (sMul (sSub s1 x.mac) x.drop)

/-- Only the excess over the background union contributes to this term.
This keeps the dependence between outages, storms and packet errors. -/
def LossInputs.disruption [WorldScalar K] (x : LossInputs K) : K :=
  sMax s0 (sSub x.risk (sAdd x.quietMac (sMul (sSub s1 x.quietMac) x.drop)))

/-- Each entry prices loss of the target with at most that many
original erasures in the group, counting the target itself. In the
no-loss branch, surviving the target packet disqualifies the event.
Keep the shared link environment fixed throughout the recursion. -/
def erasureCurve [WorldScalar K] (target limit : Nat) (risk : Nat → K) :
    List Nat → List K
  | [] => List.replicate (limit + 1) s1
  | b :: bs =>
    let prev := erasureCurve target limit risk bs
    let p := risk b
    let survive := if b = target then s0 else sSub s1 p
    List.zipWith (fun same less => sAdd (sMul survive same) (sMul p less)) prev (s0 :: prev)

/-- Group members in reverse handover order. -/
def erasureGroup (k b : Nat) := (List.range' (b / k * k) k).reverse

/-- One sample per handover. Use the data symbol in the first group and
the following packet (a distinct repair row) at each reserved handover
of the next group. The newest handover comes first in the integral. -/
def protectedGroup (k rows b : Nat) := (List.range' (b / k * k) (k + rows)).reverse

/-- The first original and the row after it have the same physical loss
law but use different packet draws. -/
def rowOffset (k b j : Nat) : Nat := if j < (b / k + 1) * k then 0 else 1

/-- Sum surviving uniform intervals. The second component is the next
upper endpoint, so each accepted band is counted once. -/
def retryBands [WorldScalar K] (p : K) (band : K → K) : Nat → K × K
  | 0 => (band s1, p)
  | n + 1 =>
    let prev := retryBands p band n
    (sAdd prev.1 (band prev.2), sMul prev.2 p)

/-- Probability of a timely delivery given the other packet coordinates.
Test the deadline separately on each surviving MAC interval, using its
inclusive left endpoint. -/
def retryMass [WorldScalar K] (fail drop : K) (timely : K → Bool) : K :=
  let band (hi : K) :=
    let lo := sMul hi fail
    if timely lo then sSub hi lo else s0
  sMul (sSub s1 drop) (retryBands fail band prior.retryLimit).1

/-- Sufficient lane capacity for all retained originals, including the
paced parity traffic that can use the same window. -/
def freshSlots [WorldScalar K] (cfg : AlgConfig H R K) (p : DerivedParams K) : Nat :=
  freshReserve (freshSpan cfg) p.fecK p.fecParities

def freshCapacity [WorldScalar K] (cfg : AlgConfig H R K) (p : DerivedParams K) : Bool :=
  let n := freshSlots cfg p
  decide (n ≤ p.freshMsgs ∧ n * cfg.capBlock ≤ p.freshFrames)

inductive Original (K : Type) where
  | unsent
  | lost (why : Loss)
  | delivered (reached observed : K)
  deriving Inhabited

/-- A missed nominal deadline can already be impossible at handover.
Only the remaining two classes could benefit from different packet
scheduling at this same deadline. They need not be recoverable. -/
structure DeadlineCounts where
  impossible : Nat
  openLoss : Nat
  openDelay : Nat
  deriving BEq, Repr

def deadlineCounts [WorldScalar K] (earliestDelay level : K) (packet : Original K)
    (met : Bool) : DeadlineCounts :=
  if AlgScalar.lt level earliestDelay then ⟨1,0,0⟩
  else if met then ⟨0,0,0⟩
  else match packet with
    | .lost _ => ⟨0,1,0⟩
    | _ => ⟨0,0,1⟩

inductive Failure where
  | capture | handover | gate | loss (why : Loss) | transit | receiver
  deriving BEq, Repr

/-- Price the original systematic transmission before any recovery.
A receiver on the capture host already owns the block at handover.
Charge an impossible deadline before looking at packet loss. -/
def failure [WorldScalar K] (cfg : AlgConfig H R K) (p : DerivedParams K)
    (r : Fin R) (capture handed level : K) (kept : Bool) (packet : Original K) :
    Option Failure :=
  let timely := fun t => AlgScalar.le (physicalDelay cfg p r capture t) level
  if !kept then some .capture
  else if !timely handed then some .handover
  else match packet with
    | .unsent => some .gate
    | .lost why => some (.loss why)
    | .delivered reached observed =>
      if timely observed then none
      else if timely reached then some .receiver else some .transit

inductive Repair where
  | copy | decode
  deriving BEq, Repr

/-- Credit the block's own symbol first. Otherwise require a full group
of distinct symbols by *this block's* deadline. Duplicates add no rank. -/
def repair (k parity b : Nat) (arrived : Nat → Bool) : Option Repair :=
  if arrived (b % k) then some .copy
  else if k ≤ ((List.range (k + parity)).filter arrived).length then some .decode
  else none

/-- Attribute the first timely service in send order. A later copy supplies
the block itself. Distinguish the parity symbols completing the rank
from other systematic symbols that supply the final independent row. -/
inductive ServiceKind where
  | initial | copy | parity | decode
  deriving DecidableEq, Repr

def serviceKind (original q : Nat) (own parity : Bool) : ServiceKind :=
  if q ≤ original then .initial
  else if parity then .parity
  else if own then .copy else .decode

/-- Partition an earned credit by the actual transmission that supplied it.
A data symbol can complete the rank without being a parity row. -/
def serviceShare {α : Type} [OfNat α 0] (kind actual : ServiceKind) (mass : α) : α :=
  if actual = kind then mass else 0

/-- Credit only the first symbol that completes delivery. Before the
original is selected its history is fixed. Starting with the original,
integrate each eligible packet at its own deadline, even on failed sends. -/
def serviceCredit [WorldScalar K] (original q : Nat) (pivotal timely : Bool)
    (mass : Unit → K) : K :=
  if pivotal then
    if q < original then (if timely then s1 else s0) else mass ()
  else s0

/-- Remaining product after one chance to complete the block. A packet
that cannot complete it has zero mass and leaves the score unchanged.
With adaptive stopping this product is not a failure probability. -/
def remainingProduct [WorldScalar K] (prior mass : K) : K :=
  sMul prior (sSub s1 mass)

/-- Fraction of a unit of protection that can be funded from budget e.
Branch before division, including for a certain delivery. -/
def protection [WorldScalar K] (e prod : K) : K :=
  if AlgScalar.lt e prod then sDiv e prod else s1

/-- Count all the mass before the threshold, only the affordable part
of the crossing packet, and nothing after the threshold. -/
def cappedCredit [WorldScalar K] (e prior mass : K) : K :=
  sMin mass (sSub s1 (protection e prior))

/-- Include the entire opportunity that takes the remaining product to
or below the budget. Test the incoming product so this uses the same
packets as cappedCredit and does not require the next opportunity. -/
def throughCredit [WorldScalar K] (e prior mass : K) : K :=
  if AlgScalar.lt e prior then mass else s0

/-- Error allowance from stopped credits alone. Apply to expectations,
or average the signed samples without clipping. At e = 1 no packet
is examined and the original loss exposure is the fallback. -/
def stoppedAllowance [WorldScalar K] (e kept gain exposure : K) : K :=
  if AlgScalar.lt e s1 then sDiv (sSub (sMul e kept) gain) (sSub s1 e) else exposure

end Unisono.Solutions.Adaptive.UnifiedTightPhysicalKernel
