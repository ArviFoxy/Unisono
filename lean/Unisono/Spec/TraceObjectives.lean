/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Models.UnifiedWorldKernel

/-!
Executable arithmetic for the six objectives in Objectives. The caller supplies
true capture/output times and the actual, authorized playback trace. A finite
trace can only see covers and successor steps through the end of its drain.
-/
@[expose] public section
namespace Unisono.Spec.TraceObjectives
open UnifiedWorldKernel

variable {K : Type} [WorldScalar K]

@[inline] def square (v : K) := sMul v v

/-- First source frame that a later step could still cover after
observing position x. At an integer, a step can start exactly there.
A negative sentinel for no playback leaves the entire prefix open. -/
@[inline] def frameFrontier (x : K) : Nat :=
  (-(AlgScalar.floorInt (sSub s0 x))).toNat

@[inline] def continuous (x y : K) : Bool :=
  AlgScalar.lt x y && AlgScalar.lt y (sAdd x (sQ 2 1))

/-- Extra missed samples on resumption. The preceding silence was already counted. -/
@[inline] def extraMissed (x y : K) (gap : Nat) : Nat :=
  let dy := sSub y x
  (AlgScalar.floorInt (sSub dy s1) - (gap : Int)).toNat +
    (AlgScalar.floorInt (sSub s1 dy)).toNat

@[inline] def interpolate (x y a b : K) (n : Nat) : K :=
  sAdd a (sMul (sDiv (sSub (AlgScalar.ofNat n) x) (sSub y x)) (sSub b a))

@[inline] def captured (capture : Nat → K) (x : K) : K :=
  let n := AlgScalar.floorNat x
  let a := capture n
  sAdd a (sMul (sSub x (AlgScalar.ofNat n)) (sSub (capture (n+1)) a))

/-- Worst relative rate error between the output and source oscillators.
The resume calculation uses this only on intervals containing silence. -/
def clockExcess : K :=
  sSub (sExp (sMul (sQ 2 1) maxClockLogRateK)) s1

/-- Allow for clock drift from the preceding played sample through the
first sample after a gap. The gap itself was already counted as silence. -/
def resumeDrift (gap : Nat) : K :=
  sMul clockExcess (AlgScalar.ofNat (gap + 1))

/-- Positive decrease in physical playback latency across a gap, in
source frames at the maximum source clock rate. -/
def resumeDrop (rate : K) (capture : Nat → K) (x y before after : K) : K :=
  let oldLag := sSub before (captured capture x)
  let newLag := sSub after (captured capture y)
  sMul (sMul rate (sExp maxClockLogRateK)) (sMax s0 (sSub oldLag newLag))

/-- Whole frames only. A fractional discrepancy never crosses a gap
boundary to combine with a later one. -/
def resumeCap (drift drop : K) : Nat :=
  AlgScalar.floorNat (sAdd drift drop)

@[inline] def speed (capture : Nat → K) (x y a b : K) : K :=
  sDiv (sSub (captured capture y) (captured capture x)) (sSub b a)

@[inline] def roughness (v v' mid mid' : K) : K :=
  sDiv (square (sSub v' v)) (sSub mid' mid)

/-- One unresolved roughness term per speaker can straddle the end of
a finite trace. Its two midpoints are separated by at least the drain
minus one maximum output period. Use only for a longer drain. -/
def roughnessDrainCap (rate u drain : K) : K :=
  let e := sMul (sQ 2 1) maxClockLogRateK
  let hi := sMul (sAdd s1 u) (sExp e)
  let lo := sMul (sSub s1 u) (sExp (sNeg e))
  sDiv (square (sSub hi lo)) (sSub drain (sDiv (sExp maxClockLogRateK) rate))

/-- Sum over *unordered* speaker pairs, including only speakers covering this frame.
The normalization uses the entire deployment, even on partial playback. -/
@[inline] def frameCosts (times : Array (Option K)) (cap target dt : K) : K × K × K := Id.run do
  let mut sync := s0
  let mut lat := s0
  let mut trk := s0
  for i in [:times.size] do
    if let some t := times[i]?.join then
      let l := sSub t cap
      lat := sAdd lat (sMax s0 l)
      trk := sAdd trk (square (sSub l target))
      for j in [:i] do
        if let some t' := times[j]?.join then
          sync := sAdd sync (square (sSub t t'))
  let r : K := AlgScalar.ofNat (max 1 times.size)
  return (sMul dt (sDiv sync (square r)), sMul dt (sDiv lat r), sMul dt (sDiv trk r))

end Unisono.Spec.TraceObjectives
