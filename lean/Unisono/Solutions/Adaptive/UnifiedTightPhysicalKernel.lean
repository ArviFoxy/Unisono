/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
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

variable {K H Msg : Type} {R : Nat}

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
the probability of exhausting all retries, already raised to power five. -/
structure LossInputs (K : Type) where
  outage : Bool
  storm : Bool
  mac : K
  drop : K
  deriving Inhabited

def LossInputs.sample [WorldScalar K] (x : LossInputs K) (u v : K) : Option Loss :=
  packetLoss x.outage x.storm (AlgScalar.lt u x.mac) (AlgScalar.lt v x.drop)

/-- Average over just the two fresh uniforms. Keep the common environment
fixed, including any correlation between the two thresholds. -/
def LossInputs.risk [WorldScalar K] (x : LossInputs K) : K :=
  if x.outage || x.storm then s1 else sAdd x.mac (sMul (sSub s1 x.mac) x.drop)

/-- Probability of a timely delivery given the other packet coordinates.
The five surviving MAC intervals have different retry delays. Test the
actual deadline separately on each, using its inclusive left endpoint. -/
def retryMass [WorldScalar K] (fail drop : K) (timely : K → Bool) : K :=
  let band (hi : K) :=
    let lo := sMul hi fail
    if timely lo then sSub hi lo else s0
  let p2 := sMul fail fail
  let p3 := sMul p2 fail
  let p4 := sMul p3 fail
  sMul (sSub s1 drop) (sAdd (sAdd (sAdd (sAdd (band s1) (band fail)) (band p2))
    (band p3)) (band p4))

/-- Natural ceiling without an extra slot at an integral boundary. -/
def ceilSlots [WorldScalar K] (x : K) : Nat :=
  let n := AlgScalar.floorNat x
  if AlgScalar.lt (AlgScalar.ofNat n) x then n+1 else n

/-- Sufficient lane capacity for all retained originals, including the
paced parity traffic that can use the same window. -/
def freshSlots [WorldScalar K] (cfg : AlgConfig H R K) (p : DerivedParams K) : Nat :=
  let drift := sExp (sMul (sQ 2 1) maxClockLogRateK)
  let span := cfg.capBuffer + ceilSlots (sMul (sMul drift physRateBoundK)
    (sDiv cfg.rate (AlgScalar.ofNat cfg.capBlock)))
  span + min 2 p.fecParities * (span / p.fecK + 1) + 2

def freshCapacity [WorldScalar K] (cfg : AlgConfig H R K) (p : DerivedParams K) : Bool :=
  let n := freshSlots cfg p
  decide (n ≤ p.freshMsgs ∧ n * cfg.capBlock ≤ p.freshFrames)

inductive Original (K : Type) where
  | unsent
  | lost (why : Loss)
  | delivered (reached observed : K)
  deriving Inhabited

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

/-- Credit only the first symbol that completes delivery. Before the
original is selected its history is fixed. Starting with the original,
integrate each eligible packet at its own deadline, even on failed sends. -/
def serviceCredit [WorldScalar K] (original q : Nat) (pivotal timely : Bool)
    (mass : Unit → K) : K :=
  if pivotal then
    if q < original then (if timely then s1 else s0) else mass ()
  else s0

end Unisono.Solutions.Adaptive.UnifiedTightPhysicalKernel
