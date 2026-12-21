-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Solutions.Adaptive.UnifiedTightGuardKernel

/-! Observation time for the two endpoints of a scored playback step. -/
@[expose] public section

namespace Unisono.Solutions.Tight
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel

variable {H K : Type} {R : Nat} [WorldScalar K] [prior : Unisono.Spec.WorldPrior K] [DecidableEq H]

/-- Include one output period for the second endpoint. A local
speaker uses the same device error envelope as the startup check. -/
def speakerFrameDrain (cfg : AlgConfig H R K) (p : DerivedParams K) (r : Fin R) : K :=
  let two := sQ 2 1
  let kn := p.knobs
  let buffer := sMul two cfg.capBufDur
  let duration := if cfg.host r = cfg.sender then
      sAdd (sAdd (sAdd (sMul two (sAdd kn.maxLat kn.lqrClampDur)) cfg.blockDur) buffer)
        (startupDeviceError cfg p r)
    else
      sAdd (sAdd (sAdd (sAdd (sAdd (cfg.speakerLead r) (cfg.outBlockDur r))
        (sMul two kn.maxLat)) kn.lqrClampDur) (sMul (sAdd two physRateBoundK) kn.syncWin)) buffer
  sMul (sExp maxClockLogRateK) (sAdd duration (sDiv s1 cfg.rate))

/-- A fallback observation horizon. It does not affect the controller. -/
def frameDrain (cfg : AlgConfig H R K) (p : DerivedParams K) : K :=
  (List.finRange R).foldr (fun r acc => sMax (speakerFrameDrain cfg p r) acc)
    (sDiv (sExp maxClockLogRateK) cfg.rate)

/-- Number of sender decisions sufficient to include every handover
strictly before a given time, even at the fastest capture rate. -/
def handoversThrough (cfg : AlgConfig H R K) (stop : K) : Nat :=
  ceilSlots (sDiv (sMul (sMul cfg.rate (sExp maxClockLogRateK)) stop)
    (AlgScalar.ofNat cfg.capBlock))

end Unisono.Solutions.Tight
