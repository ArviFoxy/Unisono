/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module

public import Unisono.Solutions.Adaptive.UnifiedAlgKernel

/-!
The existing playback proof extracts these read-only expressions from
`stepAsked`. Use the same expressions to inspect the inputs of a rejected
sample in the native evaluator. No transport history enters the controller.
-/
@[expose] public section

namespace Unisono.Solutions.Tight
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel

variable {H K : Type} {R : Nat} [WorldScalar K] [DecidableEq H]

/-- Physical bound on the error of the receiver's local output estimate,
including the entire range of its device ring and clamped reports. -/
def startupDeviceError (cfg : AlgConfig H R K) (p : DerivedParams K) (r : Fin R) : K :=
  let lead := cfg.speakerLead r
  let history := sMul (AlgScalar.ofNat p.devWin) (cfg.outBlockDur r)
  let span := sAdd history lead
  let two := sQ 2 1
  let slip := sMul (sSub (sExp (sMul two maxClockLogRateK)) s1) span
  sMax (sAdd (sAdd slip (sMul two (sAdd lead history))) p.knobs.devClampTol)
    (sAdd (sAdd (sMul (sMul physRateBoundK physRateBoundK) lead) history) p.knobs.devClampTol)

/-- Time over which relative clock drift can accumulate between the
sender's synchronization probe and a fenced receiver decision. -/
def startupDriftSpan (cfg : AlgConfig H R K) (p : DerivedParams K) (r : Fin R) : K :=
  let rate := sExp (sMul (sQ 2 1) maxClockLogRateK)
  let age := sAdd (sMul rate (sAdd (sAdd (sAdd (cfg.speakerLead r) (cfg.outBlockDur r))
    p.fenceAge) p.pongRttCap)) p.fenceAge
  sAdd (sAdd (sMul (sQ 9 4) p.knobs.syncWin) p.fenceAge) age

/-- Worst error in the sender-clock estimate when the synchronization
and freshness checks admit a target. The RTT ceiling uses only known
parameters. No actual link delay is needed. -/
def startupClockError (cfg : AlgConfig H R K) (p : DerivedParams K) (r : Fin R) : K :=
  let dev := startupDeviceError cfg p r
  if cfg.host r = cfg.sender then dev
  else
    let b := Unisono.Solutions.Adaptive.UnifiedBoundKernel.baseRttCeiling p.syncBudget p.knobs.maxReplyLag
    let off := sAdd (sAdd (sMul (sQ 1 2) b) p.syncBudget) (sMul (sQ 1 8) p.syncErrGate)
    let skew := sSub (sExp (sMul (sQ 2 1) maxClockLogRateK)) s1
    let drift := sMul skew (sMax s0 (startupDriftSpan cfg p r))
    sDiv (sAdd dev (sAdd off drift)) (sSub s1 maxRelSkewK)

/-- Last possible time, relative to capture zero, for a mute due to
a negative first target. This is an analysis cutoff, never a timeout
for the receiver. A speaker need not ever start. -/
def startupCutoff (cfg : AlgConfig H R K) (p : DerivedParams K) (r : Fin R) : K :=
  sMul (sExp maxClockLogRateK)
    (sAdd (sAdd p.knobs.maxLat (startupClockError cfg p r)) cfg.capBufDur)

/-- Synchronized `(syncBase, syncSlope)` affine map evaluated by `stepAsked` at host `h`. -/
def stepAskedSyncPair (cfg : AlgConfig H R K) (h : H) (st : AlgState H R K) (orig1 : K) :
    K × K :=
  if h = cfg.sender then (orig1, s1)
  else match st.sync with
    | none => (orig1, s1)
    | some info =>
        let s := clampSkewK info.slope
        let inv1s := sDiv s1 (sAdd s1 s)
        (sAdd info.refTime (sMul inv1s (sSub (sSub orig1 info.off) info.refTime)), inv1s)

/-- Device-origin estimate computed by `stepAsked` on block `b` with outputs `outs` and report
`rep`. -/
def stepAskedOrig1 (cfg : AlgConfig H R K) (p : DerivedParams K) (st : AlgState H R K)
    (now : K) (r : Fin R) (outs : List Nat) (rep : K) : K :=
  let b := assocGet st.outCount r 0
  let first := outs.head?.getD 0
  let outD := cfg.outBlockDur r
  let safeRep0 := safeOutReport cfg p.knobs r now rep
  let safeRep := sSub safeRep0
    (sDiv (sSub (AlgScalar.ofNat first) (AlgScalar.ofNat (b * cfg.outBlock r))) cfg.rate)
  (updateDevOrigin p.devWin outD b safeRep (assocGet st.outRing r [])).2

/-- Concrete playout guard predicate enforced by `stepAsked` on every emitted sample `(k, x)`. -/
def stepAskedGuard (cfg : AlgConfig H R K) (p : DerivedParams K) (h : H) (st : AlgState H R K)
    (r : Fin R) (orig1 : K) (ref : Nat) (refRead : K) (k : Nat) : K → Bool := fun x =>
  let sp := stepAskedSyncPair cfg h st orig1
  let lvlOld := sMax s0 (sMin (assocGet st.prevLevels r s0) p.knobs.maxLat)
  let lvlNew := sMax s0 (sMin (assocGet st.levels r s0) p.knobs.maxLat)
  let swF : K := AlgScalar.ofNat st.switchFrame
  let swCoolF : K := AlgScalar.ofNat (levelSwitchCooldown cfg p.knobs)
  let invRate := sDiv s1 cfg.rate
  let maxLatGuard := sAdd p.knobs.maxLat p.knobs.lqrClampDur
  let syncedOut := sAdd sp.1 (sMul sp.2 (sMul (AlgScalar.ofNat k) invRate))
  candPlayableK p.lookahead st.held x &&
  let capTimeX := sAdd refRead (sMul (sSub x (AlgScalar.ofNat ref)) invRate)
  let latX := sSub syncedOut capTimeX
  let lvlX := if AlgScalar.lt x swF then lvlOld else lvlNew
  AlgScalar.le s0 latX && AlgScalar.le latX maxLatGuard
    && AlgScalar.le (AlgScalar.abs (sSub latX lvlX)) (sMul p.knobs.lqrGateFrac p.syncErrGate)
    && AlgScalar.le (AlgScalar.abs (sSub (AlgScalar.ofNat ref) x))
      (sMul (sAdd maxLatGuard cfg.capBufDur) cfg.rate)
    && AlgScalar.le swF (sAdd x swCoolF)

/-- Concrete fence-freshness check used by `stepAsked`. -/
def stepAskedFenceOk (cfg : AlgConfig H R K) (p : DerivedParams K) (h : H)
    (st : AlgState H R K) (now : K) : Bool :=
  if h = cfg.sender then true
  else match st.pongFence, st.capRef, st.sync with
    | some (_, t3, t4), some (_, refRead, _), some info =>
        AlgScalar.le t4 now
          && AlgScalar.le (sSub now t4) p.fenceAge
          && AlgScalar.le (sSub t3 refRead) (sAdd p.knobs.maxLat p.knobs.syncWin)
          && AlgScalar.le (sSub t3 info.refTime) p.fenceAge
          && AlgScalar.le (sSub info.refTime t3) p.fenceAge
    | _, _, _ => false

/-- Concrete target frame position computed by `stepAsked` at sample `k`. -/
def stepAskedTarget (cfg : AlgConfig H R K) (p : DerivedParams K) (h : H)
    (st : AlgState H R K) (r : Fin R) (orig1 : K) (ref : Nat) (refRead : K) (k : Nat) : K :=
  let sp := stepAskedSyncPair cfg h st orig1
  let lvlOld := sMax s0 (sMin (assocGet st.prevLevels r s0) p.knobs.maxLat)
  let lvlNew := sMax s0 (sMin (assocGet st.levels r s0) p.knobs.maxLat)
  let swF : K := AlgScalar.ofNat st.switchFrame
  let invRate := sDiv s1 cfg.rate
  let syncedOut := sAdd sp.1 (sMul sp.2 (sMul (AlgScalar.ofNat k) invRate))
  let tgtOld := sAdd (AlgScalar.ofNat ref) (sMul (sSub (sSub syncedOut refRead) lvlOld) cfg.rate)
  if AlgScalar.lt tgtOld swF then tgtOld
  else sAdd (AlgScalar.ofNat ref) (sMul (sSub (sSub syncedOut refRead) lvlNew) cfg.rate)

/-- The first candidate with a complete audio window, if one exists.
This uses the regulator's own search, including the second attempt after
a gap. It does not advance the actual regulator state. -/
def availablePosition (u : K) (ctrl : Playout K) (target : K) (last : Option (Nat × K)) (k : Nat)
    (hasWindow : K → Bool) : Option K :=
  (playSampleStep u ctrl hasWindow target last k).2

/-- A fresh-sync mute is charged once. The timing category requires a
complete audio window in the bounded receiver cache. -/
inductive FreshMute where
  | fence
  | startup
  | delivery
  | cache
  | timing
  | catchup
  deriving DecidableEq, Repr

/-- The second position can advance beyond the first only on a
resumption whose first buffered position falls short of the target. -/
def canCatchUp (last : Option (Nat × K)) (k : Nat) (x target : K) : Bool :=
  last.any fun prev => k != prev.1 + 1 && AlgScalar.lt x target

/-- A cached position can fail timing while another position succeeds.
Check the same guarded candidates before recording a miss. The catch-up
category now means both attempts failed with a later target. -/
def candidateFailure (u : K) (ctrl : Playout K) (target : K) (last : Option (Nat × K)) (k : Nat)
    (inCache delivered guard : K → Bool) : Option FreshMute :=
  match availablePosition u ctrl target last k inCache with
  | some x =>
    if guard x || (availablePosition u ctrl target last k guard).isSome then none
    else some (if canCatchUp last k x target then .catchup else .timing)
  | none =>
    if last.isNone && AlgScalar.lt target s0 then some .startup
    else if (availablePosition u ctrl target last k delivered).isSome then some .cache
    else some .delivery

/-- Check the inputs before a fresh-sync decision, using the host state
at the start of the request and the last proposed play before this sample. -/
def freshMuteAt (cfg : AlgConfig H R K) (p : DerivedParams K) (h : H)
    (st : AlgState H R K) (now : K) (r : Fin R) (orig1 : K)
    (delivered : K → Bool) (last : Option (Nat × K)) (k : Nat) : Option FreshMute :=
  if stepAskedFenceOk cfg p h st now then
    match st.capRef with
    | none => some .fence
    | some (ref, refRead, _) =>
      candidateFailure p.knobs.speedBound p.playout
        (stepAskedTarget cfg p h st r orig1 ref refRead k) last k
        (candPlayableK p.lookahead st.held) delivered
        (stepAskedGuard cfg p h st r orig1 ref refRead k)
  else some .fence

end Unisono.Solutions.Tight
