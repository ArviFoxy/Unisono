/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedTightWindowKernel

/-!
# Charging playback demand to individual capture blocks

A failure needs *both* alternatives to fail. Charge the rightmost block
of the fallback when present, otherwise that of the first attempt.
The remaining cases distinguish changes in price, earlier blocks in
the lookahead window, and the boundaries of the accounting interval.
-/
@[expose] public section

namespace Unisono.Solutions.Adaptive.UnifiedTightDemandKernel

open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedTightWindowKernel

variable {K H : Type} {R : Nat}

def focusWindow (q : Requests K) : Option (BlockDemand K) :=
  q.2 <|> q.1

def endpoint (q : Option (Requests K)) : Option Nat :=
  (q.bind focusWindow).map (·.blocks.2)

def meetsGrid [WorldScalar K] (cfg : AlgConfig H R K) (p : DerivedParams K) (r : Fin R)
    (capture : Nat → K) (first : Nat → Option K) (b : Nat) (level : K) : Bool :=
  (first b).any fun t => AlgScalar.le (physicalDelay cfg p r (capture b) t) level

/-- A missing price means this block is outside the source interval. -/
def senderLate (price : Nat → Option K) (ready : Nat → K → Bool) (b : Nat) : Bool :=
  (price b).any fun level => !ready b level

inductive Spill where
  | boundary
  | unpositioned
  | reprice
  | fringe
  deriving BEq, Repr

/-- Only failures not already covered by the endpoint charge need a correction. -/
def correction (price : Nat → Option K) (ready : Nat → K → Bool)
    (q : Option (Requests K)) (grid : Bool) : Option Spill :=
  if grid then none else
    match q.bind focusWindow with
    | none => some .unpositioned
    | some w =>
      let b := w.blocks.2
      match price b with
      | none => some .boundary
      | some level =>
        if !ready b level then none
        else if ready b w.level then some .fringe else some .reprice

/-- Credit a late endpoint when the receiver could still serve the request. -/
def saved (price : Nat → Option K) (ready : Nat → K → Bool)
    (q : Option (Requests K)) (grid : Bool) : Nat :=
  (grid && (endpoint q).any (senderLate price ready)).toNat

/-- One source block of capacity for each late block actually requested,
plus only the demand beyond its capacity. -/
def blockCharge (size uses : Nat) : Nat :=
  (if uses = 0 then 0 else size) + (uses - size)

/-- Undo the source-window normalization to recover a number of late
speaker-blocks. A zero price or empty denominator supplies no information
about the count. In that case retain the physical count. -/
def lateBlockLimit [WorldScalar K] (penalty : K) (denominator : Nat)
    (allowance : K) (count : Nat) : K :=
  if denominator == 0 then AlgScalar.ofNat count else
    let unit := sDiv penalty (AlgScalar.ofNat denominator)
    if AlgScalar.lt s0 unit then sDiv allowance unit else AlgScalar.ofNat count

end Unisono.Solutions.Adaptive.UnifiedTightDemandKernel
