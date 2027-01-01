-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Kernel

/-!
# Pricing the history of the clock estimate used at playback

All parameters here select a bound on the existing controller. They
neither affect a receiver decision nor observe the simulated path.
-/
@[expose] public section
namespace Unisono.Solutions.Tight.Bellman.ProbeGrid
open Unisono.Spec.UnifiedWorldKernel Unisono.Spec.TraceObjectives
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel

variable {H : Type} {R : Nat} [DecidableEq H]
  {K : Type} [WorldScalar K] [prior : Unisono.Spec.WorldPrior K]

/-- Amount by which the sender history must precede capture. The
rightmost probe interval in the active half only needs one extra
probe window after subtracting the full synchronization window. -/
def advance (cfg : AlgConfig H R K) (p : DerivedParams K) (r : Fin R) : K :=
  let e := sExp maxClockLogRateK
  sSub (sAdd (sAdd (sMul e (sDiv e cfg.rate)) (outputSyncAge cfg p r))
    (probeWindow p)) p.knobs.syncWin

/-- Latest sender reading relative to capture N frames earlier
when the guard's timestamp error is at most b seconds. -/
def latest (cfg : AlgConfig H R K) (p : DerivedParams K) (N : Nat) (b : K) : K :=
  let e := sExp maxClockLogRateK
  sAdd (sMul e (sMul e (sDiv (AlgScalar.ofNat N) cfg.rate)))
    (sMul e (sAdd (guardSeconds p) b))

/-- Charge propagation once per remote path, then account for
failed attempts on the remaining routes throughout the whole history. -/
def playbackRoute (cfg : AlgConfig H R K) (p : DerivedParams K) (r : Fin R)
    (pi d gate z β reserve allowance : K) (retry : RetryScreen K)
    (line : ExposureLine K) (pairs order : Nat) : K :=
  if cfg.host r = cfg.sender then s0 else
    let slots := admissionSlots p d
    let width := releaseWindow cfg p d
    let leg := sAdd (fifoExposure cfg p pi d gate pairs) (survivingExposure cfg p pi d gate pairs)
    sAdd (Transit.routeTail pi gate pairs)
      (sAdd (sAdd (sAdd (sAdd (dropShare cfg p r pi d gate z β) (combinedShare slots leg line))
        (interfaceRisk pi gate reserve order)) (beaconRisk pi gate width allowance))
        (failureRisk pi gate width retry.ceiling))

/-- The full price increment is incurred outside the selected
timing margin. The second moment of the actual timestamp error
pays for these frames without a distributional assumption. -/
def playbackFixed (cfg : AlgConfig H R K) (p : DerivedParams K) (r : Fin R)
    (c : EvalWeights K) (pi : K) (pairs : Nat) (d b extra : K) : K :=
  sAdd (energy cfg p r (exchangePrice p d))
    (sMul (sDiv extra (square b)) (square (lateRms cfg p c pi pairs r)))

/-- The shift preserves frame counts. A slow capture interval can
replace a fast one, so convert duration with the clock-rate ratio. -/
def playbackMoment (fixed extra routes delays : K) : K :=
  let e := sExp maxClockLogRateK
  sAdd fixed (sMul extra (sMul (sMul e e) (sAdd (sMax s0 routes) (sMax s0 delays))))

end Unisono.Solutions.Tight.Bellman.ProbeGrid
