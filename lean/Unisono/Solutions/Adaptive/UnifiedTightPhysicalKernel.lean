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

end Unisono.Solutions.Adaptive.UnifiedTightPhysicalKernel
