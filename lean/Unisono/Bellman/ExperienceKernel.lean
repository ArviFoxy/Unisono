-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Solutions.Adaptive.UnifiedTightWindowKernel

/-!
# Learning the sign of a buffer change from paired continuations

Only the two signs are needed at decision time. Each training world contributes
a signed price, including zero for a missing timer or identical commands.
No later observation from the test world is used to select a command.
-/
@[expose] public section

namespace Unisono.Solutions.Tight.Bellman.Experience

open Unisono.Spec.UnifiedWorldKernel

abbrev Cell := Bool × Bool

variable {K : Type} [WorldScalar K]

/-- Is holding the proposal worthwhile? Is it still worthwhile after
accounting for the initial move and the possibility of reversing it? -/
def cell (flow gain : K) : Cell := (AlgScalar.lt s0 flow, AlgScalar.lt s0 gain)

/-- Limit how much of a continuation difference can be assigned to
one timer. The remaining price is accounted for separately. -/
def mark (exposure miss gain : K) : K :=
  let m := sMul exposure miss
  sMax (sNeg m) (sMin m gain)

/-- Best single gain including the option to leave playback alone.
The second input is the best gain from strictly later replays. -/
def waitValue (now later : K) : K := sMax (sMax s0 now) later

/-- Return the part also available later. A harmful replay keeps its
full negative mark. These operations are for offline pricing only. -/
def overlap (now later : K) : K := sMin (sMax s0 now) (sMax s0 later)

def incremental (now later : K) : K := sSub now (overlap now later)

/-- Expected loss from getting a sign wrong, bounded using the
population mean and variance of one world's total. At a tie both
decisions have zero regret, including when the variance is zero. -/
def signPrice (mean variance : K) (worlds : Nat) : K :=
  let den := sAdd variance (sMul (AlgScalar.ofNat worlds) (sMul mean mean))
  if AlgScalar.lt s0 den then sMul (AlgScalar.abs mean) (sDiv variance den) else s0

/-- Four signed sums, with no list of worlds or chain of function updates. -/
structure Table (K : Type) where
  neither : K
  move : K
  hold : K
  both : K

def empty : Table K := ⟨s0,s0,s0,s0⟩

def Table.read (t : Table K) : Cell → K
  | (false,false) => t.neither
  | (false,true) => t.move
  | (true,false) => t.hold
  | (true,true) => t.both

def Table.add (t : Table K) (x : K) : Cell → Table K
  | (false,false) => {t with neither := sAdd t.neither x}
  | (false,true) => {t with move := sAdd t.move x}
  | (true,false) => {t with hold := sAdd t.hold x}
  | (true,true) => {t with both := sAdd t.both x}

/-- The conditional mean has the same sign as its unnormalized sum.
Keep the issued command in a tie, including an empty cell. -/
def take (score : K) : Bool := AlgScalar.lt s0 score

def Table.choose (t : Table K) (c : Cell) : Bool := take (t.read c)

/-- Process the labels once. With several decisions per world, append
the decisions in that world before going on to the next one. -/
def fit (data : List (Cell × K)) : Table K :=
  data.foldl (fun t row => t.add row.2 row.1) empty

end Unisono.Solutions.Tight.Bellman.Experience
