/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.Algorithm
public import Unisono.Spec.Models.UnifiedWorld

/-!
# The unified blind adaptive coded algorithm (`UnifiedAlgorithm`)

This module defines the **one and only** headline coded streaming algorithm for `UnifiedWorld`,
parameterized strictly by the known deployment topology and local hardware contract
`dep : Deployment H R` (plus `lookahead`, objective weights `c`, speed bound `u`, and explicit
algorithm parameters `knobs : UnifiedKnobs ℝ`: `adaptTime`, `ermWindow`, `maxLat`, `latGrid`,
`slopeGridHalf`, `devSlowCap`, `devWinHalf`, `fecK`, `ctrlMsgsCap`). It has **zero** hardcoded
grid sizes or latency horizons and receives **zero** environment, link, clock, or disturbance
hyperparameters (no `pairShape`, no static `targetLatency`, no `reportOutlierCap`, no leaked
`rateBound`), and is strictly computable over any ordered field `K` (including `ℚ`) with bounded
memory, ready for Rust porting.

Reusing the pure algebraic primitives from `Unisono.Solutions.Adaptive.Algorithm` (`deriveLqrGains`,
`SpeakerStats`, `EdgeObs`, `EdgeEst`, `SyncInfo`, `Msg`, `Lane`, `playStep`, `playBlock`,
`gateSends`, `exactGraphBlue`, `coupledIdx`, `medianOf`, `pauseGateAccepts`, etc.), this module
resolves all six algorithmic limitations identified on `UnifiedWorld`:

1. **Zero environment leakage (`UnifiedConfig.ofDeployment`):** uses only `Deployment H R` and the
   universal physical oscillator tolerance `physRateBound := 10006 / 10000 > exp maxClockLogRate`.
2. **Drift-compensated joint slope + one-way-minimum edge estimation (`driftCompOneWayEst`):**
   maximizes `f(s) + b(s)` over a parametric symmetric rational `slopeGrid slopeGridHalf`
   (`2 * slopeGridHalf + 1` points in `[-maxRelSkew, +maxRelSkew]`) plus continuous endpoint
   `pairSlopeKnots`, eliminating `-δ W / 2` offset bias and negative-RTT collapse.
3. **Audio-device oscillator skew + origin estimation (`deviceFilter` / `deviceFilterWithSlow`):**
   estimates relative device-vs-host crystal skew via pause-gated half-window pairwise median slope
   (clamped to `[-maxRelSkew, +maxRelSkew]`) and drift-compensated median origin with parametric
   ring capacity `devSlowCap` and window `2 * devWinHalf + 1`.
4. **Pure blind measured-RTT Graph-BLUE (`blindBlueSolve`):** weights edges strictly by
   `1 / max(rttFloor, e.minRtt)²` with zero `pairShape` leakage.
5. **Live dynamic `World.target n` tracking:** tracks `unifiedBaseTarget(tgtLat) + excess_r`
   using live target latency from `.handed` frames (`capRef`) and records
   `excessDelay := max 0 (d - baseTarget)` on a parametric quadratic grid
   `unifiedLatencyGrid latGrid maxLat j = maxLat * (j / latGrid)²`.
6. **Sliding-window forgetting ERM:** runs fixed-duration `adaptTime` rounds and optimizes over a
   bounded FIFO ring buffer of the newest `ermWindow` rounds, adapting continuously across
   `UnifiedWorld`'s Poisson regime switches without freezing.
-/

@[expose] public section

namespace Unisono.Solutions.Adaptive.Unified

open Unisono.Solutions.Adaptive Unisono.Solutions.Optimal.V2
open Unisono.Solutions.Optimal.ExactLaplacian

/-! ## Universal physical constants and zero-leakage deployment configuration -/

/-- Universal physical clock-advance upper bound per true-time second: `10006 / 10000 = 1.0006`,
strictly exceeding `exp (5 / 10000) ≈ 1.000500125` (`maxClockLogRate`). -/
def physRateBound {K : Type} [Field K] : K := 10006 / 10000

/-- Maximum relative clock skew magnitude `1 / 1000` (`1000 ppm = 2 * maxClockLogRate`). -/
def maxRelSkew {K : Type} [Field K] : K := 1 / 1000

/-- Known deployment configuration with **zero** environment hyperparameters. -/
structure UnifiedConfig (H : Type) (R : ℕ) (K : Type) where
  rate : K
  sender : H
  host : Fin R → H
  device : Fin R → Fin R
  messages : ℕ
  frames : ℕ
  devBlockSize : Option (Fin R) → ℕ
  capBuffer : ℕ
  speakerLead : Fin R → K

namespace UnifiedConfig

variable {H : Type} {R : ℕ} {K : Type} (cfg : UnifiedConfig H R K)

def hosts [DecidableEq H] : List H := (cfg.sender :: (List.finRange R).map cfg.host).dedup
def remotes [DecidableEq H] : List H := cfg.hosts.filter fun d => decide (d ≠ cfg.sender)
def peers [DecidableEq H] (h : H) : List H := cfg.hosts.filter fun d => decide (d ≠ h)
def speakersOn [DecidableEq H] (h : H) : List (Fin R) :=
  (List.finRange R).filter fun r => decide (cfg.host r = h)
def capBlock : ℕ := max 1 (cfg.devBlockSize none)
def outBlock (r : Fin R) : ℕ := max 1 (cfg.devBlockSize (some (cfg.device r)))
def blockDur [Field K] : K := (cfg.capBlock : K) / cfg.rate
def outBlockDur [Field K] (r : Fin R) : K := (cfg.outBlock r : K) / cfg.rate
/-- Nominal duration of the capture ring buffer (`capBuffer` capture blocks). -/
def capBufDur [Field K] : K := (cfg.capBuffer : K) * cfg.blockDur

/-- Embed into `ToldConfig` using strictly neutral zero placeholders (only for reusing pure
algebraic/measurability helpers; never reads any environment parameter). -/
def toNeutralTold [Field K] : ToldConfig H R K :=
  { rate := cfg.rate, sender := cfg.sender, host := cfg.host, device := cfg.device
    messages := cfg.messages, frames := cfg.frames, devBlockSize := cfg.devBlockSize
    capBuffer := cfg.capBuffer, speakerLead := cfg.speakerLead
    targetLatency := 0, rateBound := physRateBound
    reportOutlierCap := 0, pairShape := fun _ _ => 0 }

end UnifiedConfig

/-- **Explicit algorithm parameters (`UnifiedKnobs`):** zero hardcoded grid sizes, latency
horizons, window lengths, ring capacities, FEC block counts, or control-lane caps. Every
error bound is expressed parametrically as an explicit function of `(dep, lookahead, c, u, knobs)`.
-/
structure UnifiedKnobs (K : Type) where
  /-- Round duration (in seconds) between ERM adaptation epochs and probe window span (`> 0`). -/
  adaptTime : K
  /-- Number of recent completed rounds kept in the sliding ERM window (`≥ 1`). -/
  ermWindow : ℕ+
  /-- Maximum latency horizon (in seconds) covered by the ERM grid and frame cache (`> 0`). -/
  maxLat : K
  /-- Causal age and pong-fence safety slack (in seconds) added to `maxLat` (`> 0`). -/
  ageSlack : K
  /-- Number of intervals on the quadratic ERM latency grid (`latGrid + 1` points on `[0, maxLat]`).
  -/
  latGrid : ℕ+
  /-- Half-size of the symmetric rational slope grid (`2 * slopeGridHalf + 1` points on
  `[-maxRelSkew, +maxRelSkew]`, spacing `maxRelSkew / slopeGridHalf`). -/
  slopeGridHalf : ℕ+
  /-- Endpoint probe count per window edge for continuous `pairSlopeKnots`. -/
  knotEnds : ℕ+
  /-- Dimensionless L1 slope regularization fraction (`pen = slopePenFrac * max 0 (now - tCut)`,
  `0 ≤ slopePenFrac < 1 / 2`). -/
  slopePenFrac : K
  /-- Maximum accepted probe reply lag (in seconds, `> 0`). -/
  maxReplyLag : K
  /-- Maximum anchors kept in the strided long-horizon device slope ring. -/
  devSlowCap : ℕ+
  /-- Minimum strided anchors before `deviceFilterWithSlow` switches to the slow slope ring. -/
  slowMinAnchors : ℕ+
  /-- Target duration (in seconds) between consecutive strided device slope anchors (`> 0`). -/
  slowStrideDur : K
  /-- Half-width of the odd pause-gated device filter window (`devWin = 2 * devWinHalf + 1`). -/
  devWinHalf : ℕ+
  /-- Floor (in seconds) on upper device-report cross-check tolerance (`> 0`). -/
  biasTolFloor : K
  /-- Floor (in seconds) on lower callback scheduling jitter tolerance (`> 0`). -/
  cbJitterTol : K
  /-- Minimum RTT floor (in seconds) for blind Graph-BLUE edge weights (`> 0`). -/
  rttFloor : K
  /-- Anti-windup per-block target clamp half-width (in seconds, `> 0`). -/
  clampDur : K
  /-- Safety delay margin (in seconds) added to recorded playout delay in ERM (`≥ 0`). -/
  delayPad : K
  /-- Systematic block count per MDS-FEC coding group (`fecK ≥ 1`). -/
  fecK : ℕ+
  /-- Cumulative round NACK threshold to escalate adaptive MDS-FEC from 1 to 2 parities. -/
  fecHighNacks : ℕ+
  /-- Inverse low-loss NACK rate threshold (`nacks * fecLowNackInv ≤ roundBlocks` keeps 1 parity).
  -/
  fecLowNackInv : ℕ+
  /-- Per-block ARQ retransmission cooldown (in seconds, `> 0`). -/
  retxCooldown : K
  /-- Minimum interval (in seconds) between consecutive ARQ retransmission bursts (`> 0`). -/
  retxPace : K
  /-- Per-peer control-lane message cap per second (`ctrlMsgsCap ≥ 1`). -/
  ctrlMsgsCap : ℕ+

/-- Parameters derived solely from `UnifiedConfig`, `lookahead`, objective weights, speed bound
`u`, and explicit algorithm parameters `knobs : UnifiedKnobs K`. -/
structure UnifiedParams (K : Type) where
  base : ProtocolParams K
  knobs : UnifiedKnobs K
  ermWindow : ℕ
  /-- Stride (in capture blocks) for the strided long-horizon device slope ring. -/
  capSlowStride : ℕ

/-- Compute the strided anchor spacing in blocks for target stride duration `strideDur` and block
duration `D`. -/
def devSlowStride {K : Type} [Field K] (toNat : K → ℕ) (strideDur D : K) : ℕ :=
  max 1 (toNat (strideDur / D))

/-- Derive all protocol parameters purely from `UnifiedConfig` and explicit user/algorithm
parameters `knobs : UnifiedKnobs K` (zero hardcoded grid sizes, horizons, or magic defaults):
- Caps per-peer control lanes (`ping`, `pong`, `report`, `timerFeedback`) at `knobs.ctrlMsgsCap`,
- Splits the remaining per-link budget across `.audioFresh` and `.audioRetx` summing identically to
  `(cfg.messages, cfg.frames)`,
- Uses `knobs.maxLat`, `knobs.latGrid`, `knobs.slopeGridHalf`, `knobs.devSlowCap`,
  `knobs.devWinHalf`, `knobs.fecK`, `knobs.adaptTime`, and `knobs.ermWindow` directly. -/
def deriveUnifiedParams {H : Type} {R : ℕ} {K : Type} [Field K] [LinearOrder K]
    (toNat : K → ℕ) (sqrtK : K → K) (cfg : UnifiedConfig H R K) (lookahead : ℕ+)
    (w : ObjectiveWeights K) (u : K) (knobs : UnifiedKnobs K) : UnifiedParams K :=
  let blockRate := cfg.rate / (cfg.capBlock : K)
  let window : K := physRateBound
  let baseAudio := toNat (blockRate * window) + 1
  let baseFrames := baseAudio * cfg.capBlock
  let spare := cfg.messages - min cfg.messages baseAudio
  let ctrlMsgs := min (knobs.ctrlMsgsCap : ℕ) (spare / 4)
  let pingMsgs := ctrlMsgs
  let pongMsgs := ctrlMsgs
  let fbMsgs := ctrlMsgs
  let reportMsgs := ctrlMsgs
  let audioMsgs := cfg.messages - pingMsgs - pongMsgs - fbMsgs - reportMsgs
  let tick : K := if 2 < pingMsgs
    then window / ((pingMsgs - 2 : ℕ) : K) else knobs.adaptTime
  let fecK : ℕ := knobs.fecK
  let fecParities : ℕ :=
    if (fecK + 2) * baseAudio ≤ fecK * audioMsgs ∧ (fecK + 2) * baseFrames ≤ fecK * cfg.frames
      then 2
    else if (fecK + 1) * baseAudio ≤ fecK * audioMsgs ∧ (fecK + 1) * baseFrames ≤ fecK * cfg.frames
      then 1
    else 0
  let baseFresh := (baseAudio + cfg.capBuffer)
    + fecParities * ((baseAudio + cfg.capBuffer) / fecK + 1) + (fecParities + 1)
  let freshMsgs := min audioMsgs baseFresh
  let retxMsgs := audioMsgs - freshMsgs
  let freshFrames := min cfg.frames (freshMsgs * cfg.capBlock)
  let retxFrames := cfg.frames - freshFrames
  let maxLat : K := knobs.maxLat
  let rttFloor := knobs.rttFloor
  let cacheCap := max fecK (toNat (maxLat * blockRate) + 2)
  let grace := cacheCap - 1
  let maxRetxBursts := toNat (window / knobs.retxPace) + 1
  let arqBatchCap := max 1 (min retxMsgs (retxFrames / cfg.capBlock) / maxRetxBursts)
  let lqrGains := deriveLqrGains sqrtK w cfg.rate
  let base : ProtocolParams K :=
    { lookahead, speedBound := u, gainE := lqrGains.2, gain := lqrGains.1
      weights := { w with
        missed := w.missed * cfg.rate
        discontinuities := w.discontinuities * blockRate }
      adaptTime := knobs.adaptTime, maxLat, rttFloor, pingMsgs, pongMsgs, reportMsgs, fbMsgs
      freshMsgs, retxMsgs, freshFrames, retxFrames, tick
      maxReplyLag := knobs.maxReplyLag, probeCap := toNat (2 * knobs.adaptTime / tick) + 2
      devWin := 2 * (knobs.devWinHalf : ℕ) + 1
      fecK := knobs.fecK, fecParities, retxCooldown := knobs.retxCooldown
      arqBatchCap, grace, cacheCap }
  { base := base, knobs := knobs, ermWindow := (knobs.ermWindow : ℕ)
    capSlowStride := devSlowStride toNat knobs.slowStrideDur cfg.blockDur }

/-- The six dedicated lane budgets of `deriveUnifiedParams` sum identically to
`(cfg.messages, cfg.frames)`. -/
theorem deriveUnifiedParams_lanes {H : Type} {R : ℕ} {K : Type} [Field K] [LinearOrder K]
    (toNat : K → ℕ) (sqrtK : K → K) (cfg : UnifiedConfig H R K) (lookahead : ℕ+)
    (w : ObjectiveWeights K) (u : K) (knobs : UnifiedKnobs K) :
    let p := (deriveUnifiedParams toNat sqrtK cfg lookahead w u knobs).base
    p.pingMsgs + p.pongMsgs + p.reportMsgs + p.fbMsgs + p.freshMsgs + p.retxMsgs = cfg.messages
      ∧ p.freshFrames + p.retxFrames = cfg.frames := by
  dsimp only [deriveUnifiedParams]
  omega

/-- Probe message rate in `deriveUnifiedParams` is bounded by `knobs.ctrlMsgsCap`. -/
theorem deriveUnifiedParams_pingMsgs_le {H : Type} {R : ℕ} {K : Type} [Field K] [LinearOrder K]
    (toNat : K → ℕ) (sqrtK : K → K) (cfg : UnifiedConfig H R K) (lookahead : ℕ+)
    (w : ObjectiveWeights K) (u : K) (knobs : UnifiedKnobs K) :
    (deriveUnifiedParams toNat sqrtK cfg lookahead w u knobs).base.pingMsgs
      ≤ knobs.ctrlMsgsCap := by
  dsimp only [deriveUnifiedParams]
  omega

/-- The timer period `tick` of `deriveUnifiedParams` is strictly positive whenever
`0 < knobs.adaptTime`. -/
theorem deriveUnifiedParams_tick_pos {H : Type} {R : ℕ} {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (toNat : K → ℕ) (sqrtK : K → K) (cfg : UnifiedConfig H R K)
    (lookahead : ℕ+) (w : ObjectiveWeights K) (u : K) (knobs : UnifiedKnobs K)
    (hT : 0 < knobs.adaptTime) :
    0 < (deriveUnifiedParams toNat sqrtK cfg lookahead w u knobs).base.tick := by
  dsimp only [deriveUnifiedParams]
  split_ifs with h
  · have hpos : (0 : K) < physRateBound := by unfold physRateBound; norm_num
    have hden : (0 : K) < (((min (knobs.ctrlMsgsCap : ℕ)
        ((cfg.messages - min cfg.messages
          (toNat (cfg.rate / ↑cfg.capBlock * physRateBound) + 1)) / 4) - 2 : ℕ) : K)) := by
      exact_mod_cast (show 0 < min (knobs.ctrlMsgsCap : ℕ)
        ((cfg.messages - min cfg.messages
          (toNat (cfg.rate / ↑cfg.capBlock * physRateBound) + 1)) / 4) - 2 by omega)
    exact div_pos hpos hden
  · exact hT

/-! ## Component 1: Drift-compensated joint slope + one-way-minimum edge estimator -/

/-- Clamp a relative clock slope to `[-maxRelSkew, maxRelSkew]`. -/
def clampSkew {K : Type} [Field K] [LinearOrder K] (s : K) : K :=
  max (-maxRelSkew) (min maxRelSkew s)

/-- Continuous pairwise slope knots from the earliest and latest `knotEnds` probes in `recent`
(clamped to `[-maxRelSkew, maxRelSkew]`). -/
def pairSlopeKnots {K : Type} [Field K] [LinearOrder K] (knotEnds : ℕ+)
    (recent : List (EdgeObs K)) : List K :=
  let m : ℕ := knotEnds
  let ends := recent.take m ++ recent.drop (recent.length - m)
  ends.flatMap fun x => ends.flatMap fun y =>
    (if x.sendTime < y.sendTime then
      [clampSkew (((y.replyRecvTime - y.sendTime) - (x.replyRecvTime - x.sendTime))
        / (y.sendTime - x.sendTime))]
    else []) ++
    (if x.recvTime < y.recvTime then
      [clampSkew (-(((y.recvTime - y.replySendTime) - (x.recvTime - x.replySendTime))
        / (y.recvTime - x.recvTime)))]
    else [])

/-- Parametric symmetric rational slope grid (`2 * slopeGridHalf + 1` points over
`[-maxRelSkew, +maxRelSkew]`, step `maxRelSkew / slopeGridHalf`). -/
def slopeGrid {K : Type} [Field K] (slopeGridHalf : ℕ+) : List K :=
  (List.range (2 * (slopeGridHalf : ℕ) + 1)).map fun i =>
    maxRelSkew * (((i : ℤ) - ((slopeGridHalf : ℕ) : ℤ) : ℤ) : K) / ((slopeGridHalf : ℕ) : K)

/-- Compensated forward one-way delay at reference reading `now` for candidate relative slope `s`:
`t₂ - t₁ - s * (t₁ - now)`. -/
def compFwdDelay {K : Type} [Ring K] (now s : K) (x : EdgeObs K) : K :=
  x.replyRecvTime - x.sendTime - s * (x.sendTime - now)

/-- Compensated backward one-way delay at reference reading `now` for candidate relative slope `s`:
`t₄ - t₃ + s * (t₄ - now)`. -/
def compBwdDelay {K : Type} [Ring K] (now s : K) (x : EdgeObs K) : K :=
  x.recvTime - x.replySendTime + s * (x.recvTime - now)

/-- Evaluate candidate relative slope `s` over `recent`: returns `(f + b, (f - b) / 2, s)` where
`f = min compFwdDelay` and `b = min compBwdDelay`. The sum `f + b` is concave in `s` and maximized
at the true relative clock skew `δ`, eliminating `-δ W / 2` bias and negative-RTT collapse. -/
def evalSlopeCand {K : Type} [Field K] [LinearOrder K] (now : K) (recent : List (EdgeObs K))
    (s : K) : Option (K × K × K) :=
  match recent.argmin (compFwdDelay now s), recent.argmin (compBwdDelay now s) with
  | some fN, some bN =>
      if fN.sendTime ≤ now ∧ bN.recvTime ≤ now then
        let f := compFwdDelay now s fN
        let b := compBwdDelay now s bN
        some (f + b, (f - b) / 2, s)
      else none
  | _, _ => none

/-- Regularized candidate score `f(s) + b(s) - pen * |s|`: with `pen = slopePenFrac * W`
(`0 ≤ slopePenFrac < 1 / 2`), retains zero bias at exact quiet clock skew while shrinking spurious
high-jitter slope estimates toward `0`. -/
def slopeCandScore {K : Type} [Ring K] [LinearOrder K] (pen : K) (c : K × K × K) : K :=
  c.1 - pen * (if 0 ≤ c.2.2 then c.2.2 else -c.2.2)

/-- Pick the candidate maximizing the regularized compensated round-trip gap `score`. -/
def bestSlopeCandPen {K : Type} [Ring K] [LinearOrder K] (pen : K) :
    List (K × K × K) → Option (K × K × K)
  | [] => none
  | x :: xs =>
      some (xs.foldl (fun best cur =>
        if slopeCandScore pen best < slopeCandScore pen cur then cur else best) x)

/-- Unpenalized candidate selector (`pen = 0`). -/
def bestSlopeCand {K : Type} [LinearOrder K] : List (K × K × K) → Option (K × K × K)
  | [] => none
  | x :: xs =>
      some (xs.foldl (fun best cur => if best.1 < cur.1 then cur else best) x)

/-- **Drift-compensated continuous-knot + regularized one-way-minimum edge estimator
(`driftCompOneWayEst`):** searches `slopeGrid slopeGridHalf ++ pairSlopeKnots knotEnds recent` over
`[-maxRelSkew, +maxRelSkew]` on recent valid exchanges (`tCut ≤ sendTime`) to maximize
`f(s) + b(s) - slopePenFrac * max 0 (now - tCut) * |s|`. -/
def driftCompOneWayEst {K : Type} [Field K] [LinearOrder K] (slopeGridHalf knotEnds : ℕ+)
    (slopePenFrac maxReplyLag rttFloor now tCut : K) (xs : List (EdgeObs K)) :
    Option (EdgeEst K) :=
  let valid := validExchanges maxReplyLag xs
  match valid.argmin EdgeObs.rtt with
  | none => none
  | some best =>
      let recent := valid.filter fun x => decide (tCut ≤ x.sendTime)
      match recent with
      | [] => some ⟨best.offsetEst, 0, best.midTime, max rttFloor best.rtt⟩
      | [x] => some ⟨x.offsetEst, 0, x.midTime, max rttFloor x.rtt⟩
      | _ =>
          let pen := slopePenFrac * max 0 (now - tCut)
          let cands := (slopeGrid slopeGridHalf ++ pairSlopeKnots knotEnds recent).filterMap
            (evalSlopeCand now recent)
          match bestSlopeCandPen pen cands with
          | some (rttEst, offEst, sEst) =>
              some ⟨offEst, sEst, now, max rttFloor rttEst⟩
          | none =>
              some ⟨best.offsetEst, 0, best.midTime, max rttFloor best.rtt⟩

/-- Edge estimate from a peer's probe window using `driftCompOneWayEst` over the full
`[now - adaptTime, now]` window with parametric `slopeGridHalf`, `knotEnds`, and `slopePenFrac`. -/
def unifiedPeerEdge {K : Type} [Field K] [LinearOrder K] (slopeGridHalf knotEnds : ℕ+)
    (slopePenFrac : K) (p : ProtocolParams K) (now : K) (xs : List (EdgeObs K)) :
    Option (EdgeEst K) :=
  driftCompOneWayEst slopeGridHalf knotEnds slopePenFrac p.maxReplyLag p.rttFloor now
    (now - p.adaptTime) xs

/-! ## Component 2: Audio-device oscillator skew + origin filter -/

/-- Estimated audio-device clock state relative to its host clock: anchor block `refBlock`,
drift-compensated origin `origin` at `refBlock`, and estimated relative oscillator skew
`devSlope ∈ [-1000 ppm, +1000 ppm]`. -/
structure DevEst (K : Type) where
  refBlock : ℕ
  origin : K
  devSlope : K
  deriving DecidableEq

/-- Predict host-clock reading of device sample/frame index `idx` from `DevEst`. -/
def DevEst.readAt {K : Type} [Field K] (rate blockDur : K) (e : DevEst K) (idx : ℕ) : K :=
  let nomT := (idx : K) / rate
  e.origin + nomT + e.devSlope * (nomT - (e.refBlock : K) * blockDur)

/-- Pairwise half-window slope estimates over sorted accepted `(block, residual)` pairs. -/
def halfWindowSlopes {K : Type} [Field K] [LinearOrder K] (D : K)
    (acc : List (ℕ × K)) : List K :=
  let half := acc.length / 2
  let left := acc.take half
  let right := acc.drop (acc.length - half)
  (left.zip right).filterMap fun ((b₁, r₁), (b₂, r₂)) =>
    if b₁ < b₂ then
      some (clampSkew ((r₂ - r₁) / (((b₂ - b₁ : ℕ) : K) * D)))
    else none

/-- Host-clock cross-check upper tolerance for rejecting persistent driver timestamp-bias episodes
(parametric floor `biasTolFloor`, scaling with block duration and worst-case `2 * maxRelSkew` skew
over `|refOff|`). -/
def devBiasTol {K : Type} [Field K] [LinearOrder K] (biasTolFloor D refOff : K) : K :=
  let absOff := if 0 ≤ refOff then refOff else -refOff
  max biasTolFloor (2 * D + 2 * maxRelSkew * absOff)

/-- **Host-clock cross-checked device report (`devSafeReport`):** accepts `adjRep` untouched
whenever it agrees with the one-sided host callback anchor `now + refOff` within
`[-max cbJitterTol biasTol, +biasTol]`, and substitutes `now + refOff` during persistent driver
timestamp-bias episodes or gross outliers. -/
def devSafeReport {K : Type} [Field K] [LinearOrder K] (cbJitterTol biasTol refOff now adjRep : K) :
    K :=
  let anchor := now + refOff
  let loTol := max cbJitterTol biasTol
  if anchor - loTol ≤ adjRep ∧ adjRep ≤ anchor + biasTol then adjRep else anchor

/-- Append the newest pause-gated `(block, residual)` anchor to `slowRing` (parametric cap
`slowCap : ℕ+`) whenever at least `stride` blocks have elapsed since the previous strided anchor. -/
def updateSlowRing {K : Type} (slowCap : ℕ+) (stride : ℕ) (slowRing acc : List (ℕ × K)) :
    List (ℕ × K) :=
  match acc.getLast? with
  | none => slowRing
  | some (bAcc, residAcc) =>
      let canPush := match slowRing.getLast? with
        | none => true
        | some (bLast, _) => decide (bLast + stride ≤ bAcc)
      if canPush then pushBounded (slowCap : ℕ) (bAcc, residAcc) slowRing else slowRing

/-- **Pause-gated outlier-resistant device oscillator filter (`deviceFilter`):**
1. Filters the newest `win` callbacks through `pauseGateAccepts`.
2. Estimates relative device-vs-host oscillator skew `devSlope` via median of half-window pairwise
   slopes (robust to `< 1/4` gross outliers, `O(win)` time).
3. Computes drift-compensated median origin anchored at the newest accepted block `bRef`. -/
def deviceFilter {K : Type} [Field K] [LinearOrder K] (win : ℕ) (tol D : K)
    (ring : List (ℕ × K × K)) : Option (DevEst K) :=
  let accBlocks := ((ring.drop (ring.length - win)).map Prod.fst).filter
    (pauseGateAccepts win tol D (ringValue D Prod.fst ring))
  let acc := accBlocks.map fun b => (b, ringValue D Prod.snd ring b - (b : K) * D)
  match acc.getLast? with
  | none => none
  | some (bRef, _) =>
      let slopes := halfWindowSlopes D acc
      let slope := if slopes.isEmpty then 0 else medianOf slopes
      let origs := acc.map fun (b, r) => r - slope * (((b : K) - (bRef : K)) * D)
      some ⟨bRef, medianOf origs, slope⟩

/-- **Long-horizon strided pause-gated device filter (`deviceFilterWithSlow`):**
maintains a bounded strided ring (parametric cap `slowCap`, minimum anchor threshold
`slowMinAnchors`, spacing `stride`) of pause-gated anchors for long-horizon slope estimation, while
computing the drift-compensated median origin over the newest `win` accepted callbacks. -/
def deviceFilterWithSlow {K : Type} [Field K] [LinearOrder K] (slowCap slowMinAnchors : ℕ+)
    (win stride : ℕ) (tol D : K) (ring : List (ℕ × K × K)) (slowRing : List (ℕ × K)) :
    Option (DevEst K) × List (ℕ × K) :=
  let accBlocks := ((ring.drop (ring.length - win)).map Prod.fst).filter
    (pauseGateAccepts win tol D (ringValue D Prod.fst ring))
  let acc := accBlocks.map fun b => (b, ringValue D Prod.snd ring b - (b : K) * D)
  let nextSlow := updateSlowRing slowCap stride slowRing acc
  let est? := match acc.getLast? with
    | none => none
    | some (bRef, _) =>
        let slopeSrc := if (slowMinAnchors : ℕ) ≤ nextSlow.length then nextSlow else acc
        let slopes := halfWindowSlopes D slopeSrc
        let slope := if slopes.isEmpty then 0 else medianOf slopes
        let origs := acc.map fun (b, r) => r - slope * (((b : K) - (bRef : K)) * D)
        some ⟨bRef, medianOf origs, slope⟩
  (est?, nextSlow)

/-! ## Component 3: Pure blind measured-RTT Graph-BLUE (zero `pairShape`) -/

/-- **Pure blind precision-weighted Graph-BLUE (`blindBlueSolve`):** ignores edges older than
`adaptTime`, weights every active link purely by `measuredEdgeWeight p.rttFloor e.minRtt`
(`1 / max(rttFloor, e.minRtt)²`, **zero** `pairShape` or environment hyperparameters), and solves
the grounded Laplacian via `exactGraphBlue`. -/
def blindBlueSolve {H : Type} {R : ℕ} {K : Type} [DecidableEq H] [Field K] [LinearOrder K]
    (cfg : UnifiedConfig H R K) (p : ProtocolParams K) (edges : List (H × H × EdgeEst K))
    (now : K) : H → K × K :=
  let active := freshEdges p.adaptTime now edges
  let w : H → H → K := fun u v =>
    if u = v then 0 else ((edgeLookup active u v).map fun e =>
      measuredEdgeWeight p.rttFloor e.minRtt).getD 0
  let off := exactGraphBlue cfg.remotes cfg.sender w fun u v =>
    ((edgeLookup active u v).map fun e => e.offsetAt now).getD 0
  let slope := exactGraphBlue cfg.remotes cfg.sender w fun u v =>
    ((edgeLookup active u v).map EdgeEst.slope).getD 0
  fun h => (off h, slope h)

/-! ## Component 4: Parametric quadratic ERM grid & sliding-window forgetting ERM -/

/-- **Parametric quadratic latency grid (`unifiedLatencyGrid`, `latGrid + 1` points on
`[0, maxLat]`):** `G(j) = maxLat * (j / latGrid)²`.
- Zero hardcoded magic constants, breakpoints, or grid sizes;
- Exact endpoints `G(0) = 0` and `G(latGrid) = maxLat`;
- Quadratic spacing gives `O(maxLat / latGrid²)` resolution near `0` and global adjacent step
  `≤ 2 * maxLat / latGrid` (purely rational over `ℚ`, ready for Rust porting). -/
def unifiedLatencyGrid {K : Type} [Field K] (latGrid : ℕ+) (maxLat : K)
    (j : Fin ((latGrid : ℕ) + 1)) : K :=
  maxLat * ((j.val : K) / ((latGrid : ℕ) : K)) ^ 2

/-- Global adjacent step bound `2 * maxLat / latGrid` of `unifiedLatencyGrid latGrid maxLat`. -/
def unifiedStepBound {K : Type} [Field K] (latGrid : ℕ+) (maxLat : K) : K :=
  2 * maxLat / ((latGrid : ℕ) : K)

/-- Empty delay statistics for a latency grid of `latGrid` intervals (`latGrid + 1` buckets). -/
def SpeakerStats.emptyN (latGrid : ℕ+) : SpeakerStats :=
  ⟨List.replicate ((latGrid : ℕ) + 1) 0, 0, 0⟩

/-- Smallest grid index `j` with `d ≤ unifiedLatencyGrid latGrid maxLat j`, or `none` if
`maxLat < d`. -/
def unifiedBucketIdx {K : Type} [Field K] [LinearOrder K] (latGrid : ℕ+) (maxLat d : K) :
    Option (Fin ((latGrid : ℕ) + 1)) :=
  (List.finRange ((latGrid : ℕ) + 1)).find? fun j =>
    decide (d ≤ unifiedLatencyGrid latGrid maxLat j)

/-- Record a recovered block delay `d` into the parametric `unifiedLatencyGrid` histogram. -/
def recordRecoveredUnified {K : Type} [Field K] [LinearOrder K] (latGrid : ℕ+) (maxLat : K)
    (s : SpeakerStats) (d : K) : SpeakerStats :=
  match unifiedBucketIdx latGrid maxLat d with
  | some j =>
      { s with
        counts := s.counts.set j.val (s.counts.getD j.val 0 + 1)
        total := s.total + 1 }
  | none =>
      { s with
        unrecovered := s.unrecovered + 1
        total := s.total + 1 }

/-- Exact weight-aware base playout target before adding ERM `excess`:
- When `w.tracking = 0` and `w.latency > 0` (low-latency mode): `0` (ERM drives playout down to the
  minimum causal delivery latency).
- When `w.tracking = 0` and `w.latency = 0`: `tgtLat`.
- When `w.tracking > 0`: exact unconstrained minimizer
  `max 0 (tgtLat - w.latency / (2 * w.tracking))` of
  `w.latency * L + w.tracking * (L - tgtLat)²`. -/
def unifiedBaseTarget {K : Type} [Field K] [LinearOrder K]
    (p : ProtocolParams K) (tgtLat : K) : K :=
  if p.weights.tracking = 0 then
    if p.weights.latency = 0 then tgtLat else 0
  else max 0 (tgtLat - p.weights.latency / (2 * p.weights.tracking))

/-- Exact linear excess holding weight around `unifiedBaseTarget p tgtLat`, eliminating
`w.latency` double-counting across all four weight quadrants:
- When `w.tracking = 0`: `w.latency`.
- When `w.tracking > 0`: `max 0 (w.latency - 2 * w.tracking * tgtLat)` (`0` whenever
  `tgtLat ≥ w.latency / (2 * w.tracking)` because the linear `+w.latency * e` and tracking
  cross-term `-w.latency * e` cancel identically!). -/
def unifiedExcessLinearWeight {K : Type} [Field K] [LinearOrder K]
    (p : ProtocolParams K) (tgtLat : K) : K :=
  if p.weights.tracking = 0 then p.weights.latency
  else max 0 (p.weights.latency - 2 * p.weights.tracking * tgtLat)

/-- **Exact 4-quadrant shifted holding-cost identity (`unifiedBaseTarget_excess_holding_eq`):**
for every `e : K`, `0 ≤ p.weights.tracking`, and `tgtLat : K`, playing at
`L = unifiedBaseTarget p tgtLat + e` incurs holding cost
`H(base) + unifiedExcessLinearWeight p tgtLat * e + p.weights.tracking * e²` (zero `w.latency`
double-counting!). -/
theorem unifiedBaseTarget_excess_holding_eq {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (p : ProtocolParams K) (htrk : 0 ≤ p.weights.tracking)
    (tgtLat e : K) :
    let base := unifiedBaseTarget p tgtLat
    p.weights.latency * (base + e) + p.weights.tracking * (base + e - tgtLat) ^ 2
      = (p.weights.latency * base + p.weights.tracking * (base - tgtLat) ^ 2)
        + unifiedExcessLinearWeight p tgtLat * e + p.weights.tracking * e ^ 2 := by
  intro base
  by_cases hT0 : p.weights.tracking = 0
  · simp only [unifiedExcessLinearWeight, hT0, ↓reduceIte, zero_mul, add_zero]
    ring
  · have hTpos : 0 < p.weights.tracking := lt_of_le_of_ne htrk (Ne.symm hT0)
    have h2T : (0 : K) < 2 * p.weights.tracking := by linarith
    have hbase : base = max 0 (tgtLat - p.weights.latency / (2 * p.weights.tracking)) := by
      dsimp only [base]; unfold unifiedBaseTarget; simp only [hT0, ↓reduceIte]
    have hlin : unifiedExcessLinearWeight p tgtLat
        = max 0 (p.weights.latency - 2 * p.weights.tracking * tgtLat) := by
      unfold unifiedExcessLinearWeight; simp only [hT0, ↓reduceIte]
    rw [hbase, hlin]
    by_cases hcmp : p.weights.latency ≤ 2 * p.weights.tracking * tgtLat
    · have h1 : 0 ≤ tgtLat - p.weights.latency / (2 * p.weights.tracking) := by
        rw [sub_nonneg, div_le_iff₀ h2T]; linarith
      have h2 : p.weights.latency - 2 * p.weights.tracking * tgtLat ≤ 0 := by linarith
      rw [max_eq_right h1, max_eq_left h2]
      field_simp [h2T.ne']
      ring
    · have hgt : 2 * p.weights.tracking * tgtLat < p.weights.latency := not_le.mp hcmp
      have h1 : tgtLat - p.weights.latency / (2 * p.weights.tracking) ≤ 0 := by
        rw [sub_nonpos, le_div_iff₀ h2T]; linarith
      have h2 : 0 ≤ p.weights.latency - 2 * p.weights.tracking * tgtLat := by linarith
      rw [max_eq_left h1, max_eq_right h2]
      ring

/-- Add two `SpeakerStats` records elementwise for a latency grid of `latGrid` intervals. -/
def SpeakerStats.addN (latGrid : ℕ+) (a b : SpeakerStats) : SpeakerStats where
  counts :=
    (List.range ((latGrid : ℕ) + 1)).map fun i => a.counts.getD i 0 + b.counts.getD i 0
  unrecovered := a.unrecovered + b.unrecovered
  total := a.total + b.total

/-- Sum a list of `SpeakerStats` records across the sliding window for `latGrid` intervals. -/
def sumSpeakerStats (latGrid : ℕ+) (xs : List SpeakerStats) : SpeakerStats :=
  xs.foldl (SpeakerStats.addN latGrid) (SpeakerStats.emptyN latGrid)

/-- Exact target-relative coupled grid cost for speaker excess level `G j ≥ 0` above
`unifiedBaseTarget p tgtLat` (zero `w.latency` double-counting):
- Sync error `(base + G j) - (base + G m) = G j - G m` gives `c.sync * (G j - G m)²`,
- Shifted latency + tracking excess gives
  `unifiedExcessLinearWeight p tgtLat * G j + c.tracking * (G j)²`,
- Delay penalty uses non-censoring empirical miss rate on `excessDelay = max 0 (d - base)`. -/
def excessLevelCostFromTab {R : ℕ} {K : Type} [Field K] [LinearOrder K] (latGrid : ℕ+)
    (p : ProtocolParams K) (tgtLat : K) (stats : Fin R → SpeakerStats) (aboveTab : Fin R → List ℕ)
    (r : Fin R) (m j : Fin ((latGrid : ℕ) + 1)) : K :=
  let G := unifiedLatencyGrid latGrid p.maxLat
  let s := stats r
  let late : ℕ := s.unrecovered + (aboveTab r).getD j.val 0
  let rate : K := if s.total = 0 then 0 else (late : K) / (s.total : K)
  let linW := unifiedExcessLinearWeight p tgtLat
  p.weights.sync * (G j - G m) ^ 2
    + (linW * G j + p.weights.tracking * (G j) ^ 2)
    + (p.weights.missed + p.weights.discontinuities) * rate

/-- **Exact sliding-window forgetting ERM (`chooseWindowExcess`):** selects optimal target-relative
excess buffer levels `excess : Fin R → K` over the aggregated rolling window `winStats` using the
parametric `unifiedLatencyGrid latGrid p.maxLat` and exact `unifiedExcessLinearWeight p tgtLat`. -/
def chooseWindowExcess {R : ℕ} {K : Type} [Field K] [LinearOrder K] (latGrid : ℕ+)
    (p : ProtocolParams K) (tgtLat : K) (winStats : Fin R → SpeakerStats) : Fin R → K :=
  let aboveTab : Fin R → List ℕ := fun r => suffixStrictSums (winStats r).counts
  let cost := excessLevelCostFromTab latGrid p tgtLat winStats aboveTab
  let idx : Fin R → Fin ((latGrid : ℕ) + 1) :=
    if p.weights.sync = 0 then fun r => argminFin (cost r 0) else coupledIdx cost
  fun r => unifiedLatencyGrid latGrid p.maxLat (idx r)

/-! ## Host state and event handlers -/

/-- Bounded-memory host state for the unified blind adaptive algorithm. -/
structure UnifiedState (H : Type) (R : ℕ) (K : Type) where
  log : Lane → H → List (K × ℕ)
  ticking : Bool
  probes : H → List (EdgeObs K)
  edges : List (H × H × EdgeEst K)
  blue : H → K × K
  blueRef : K
  sync : Option (SyncInfo R K)
  ready : Bool
  capRing : List (ℕ × K × K)
  capCount : ℕ
  lastCapEst : Option (DevEst K)
  lastTarget : K
  outRing : Fin R → List (ℕ × K × K)
  outCount : Fin R → ℕ
  lastSpkEst : Fin R → Option (DevEst K)
  cache : List (ℕ × ℕ × K × K)
  lastRetx : H → List (ℕ × K)
  held : List (ℕ × ℕ)
  capRef : Option (ℕ × K × K)
  /-- Host clock reading when `capRef` was last written (prevents stale playback during stalls). -/
  capRefRx : K
  /-- Latest bounded-RTT pong fence `(t1, t3, t4)` from `sender` (bounds audio flight age). -/
  pongFence : Option (K × K × K)
  rxMax : Option ℕ
  rxSeen : List ℕ
  missing : List ℕ
  epochId : ℕ
  epochStart : K
  epochCap : ℕ
  /-- Current-round fresh delay statistics (reset at every fixed-duration round boundary). -/
  curRoundStats : Fin R → SpeakerStats
  /-- Bounded FIFO history of the newest `ermWindow` completed rounds at the sender. -/
  roundHist : List (Fin R → SpeakerStats)
  /-- Target-relative excess buffer level per speaker (`playoutLevel = baseTarget + excess r`). -/
  excess : Fin R → K
  lastPlayed : Fin R → Option (ℕ × K)
  lqr : Fin R → K × K
  needTop : Fin R → K
  pend : H → Option (K × K)
  /-- Strided pause-gated capture anchor ring (capacity `knobs.devSlowCap`). -/
  capSlowRing : List (ℕ × K)
  /-- Strided pause-gated playback anchor ring per speaker (capacity `knobs.devSlowCap`). -/
  outSlowRing : Fin R → List (ℕ × K)
  /-- Per-destination adaptive MDS-FEC parity count (`0..p.fecParities`, `0` on lossless links). -/
  fecPar : H → ℕ
  /-- Per-destination missing-block count reported during the current round (reset on rotation). -/
  dstNacks : H → ℕ

/-- Initial host state before any event (zero leaked environment parameters, zero hardcoded grid
sizes or target latency). -/
def UnifiedState.init {H : Type} {R : ℕ} {K : Type} [Field K] (latGrid : ℕ+) :
    UnifiedState H R K :=
  { log := fun _ _ => [], ticking := false, probes := fun _ => [], edges := []
    blue := fun _ => (0, 0), blueRef := 0, sync := none, ready := false
    capRing := [], capCount := 0, lastCapEst := none, lastTarget := 0
    outRing := fun _ => [], outCount := fun _ => 0, lastSpkEst := fun _ => none
    cache := [], lastRetx := fun _ => [], held := [], capRef := none
    capRefRx := 0, pongFence := none
    rxMax := none, rxSeen := [], missing := []
    epochId := 0, epochStart := 0, epochCap := 0
    curRoundStats := fun _ => SpeakerStats.emptyN latGrid, roundHist := []
    excess := fun _ => 0, lastPlayed := fun _ => none, lqr := fun _ => (0, 0)
    needTop := fun _ => 0, pend := fun _ => none
    capSlowRing := [], outSlowRing := fun _ => []
    fecPar := fun _ => 0, dstNacks := fun _ => 0 }

/-- Outcome of one unified event handler before budget gating and timer scheduling. -/
structure UnifiedOutcome (H : Type) (R : ℕ) (K : Type) where
  state : UnifiedState H R K
  ctrl : List (H × Msg H R K)
  audio : List (H × Msg H R K × ℕ × ℕ)
  plays : List (ℕ × K)

section Handlers

variable {H : Type} {R : ℕ} {K : Type} [DecidableEq H] [Field K] [LinearOrder K]

/-- Parametric causal age check (`unifiedAgeBounded`): position `x` lies within
`maxLat + ageSlack` seconds before, and `capBlock + lookahead` frames after, `capRef`. -/
def unifiedAgeBounded (rate : K) (capBlock lookahead : ℕ) (maxLat ageSlack : K)
    (capRef : Option (ℕ × K × K)) (x : K) : Bool :=
  match capRef with
  | none => false
  | some (ref, _, _) =>
      decide ((ref : K) ≤ x + (maxLat + ageSlack) * rate ∧ x ≤ (ref : K) + capBlock + lookahead)

/-- Time-paced parity slot selector for previous group `b / k - 1`: emits at most ONE parity
symbol per capture handover (`j = 0` at `b % k = 0`, `j = 1` at `b % k = k / 2`), interleaving
parity symbols across distinct capture instants to survive burst outages, and emitting `none`
whenever adaptive `effPar = 0` (lossless wired LAN). -/
def pacedParityIdx (k effPar b : ℕ) : Option ℕ :=
  if 1 ≤ b / k then
    let slot := b % k
    if slot = 0 ∧ 0 < effPar then some 0
    else if slot = k / 2 ∧ 0 < k / 2 ∧ 1 < effPar then some 1
    else none
  else none

/-- Anti-windup per-block target clamp around the causal playout anchor `anchor`:
keeps normal tracking (`|rawTarget j - pred| ≤ clampDur * rate`) bit-for-bit identical while
deterministically bounding `|target j - s.1| ≤ 2 * clampDur * rate + 1 + outBlock * u` on every
continuous played sample, so `dep.rate` cancels completely in `roughnessCost`. When `last = some
(kLast, xLast)` is older than `maxLat + ageSlack` seconds behind `capRef`, `first` cannot play
continuously so the anchor immediately snaps to `max (xLast + 1 + u) (max 0 (rawTarget first))`. -/
def unifiedClampBlockTarget (rate u maxLat ageSlack clampDur : K) (capRef : Option (ℕ × K × K))
    (last : Option (ℕ × K)) (first : ℕ) (rawTarget : ℕ → K) (j : ℕ) : K :=
  let notTooOld (x : K) : Bool :=
    match capRef with
    | none => false
    | some (ref, _, _) => decide ((ref : K) ≤ x + (maxLat + ageSlack) * rate)
  let anchor : K := match last with
    | none => max 0 (rawTarget first)
    | some (kLast, xLast) =>
        if first = kLast + 1 ∧ notTooOld (xLast + 1 + u) = true then xLast + 1
        else max (xLast + 1 + u) (max 0 (rawTarget first))
  let pred := anchor + ((j : K) - (first : K))
  let cap := clampDur * rate
  max (pred - cap) (min (pred + cap) (rawTarget j))

def unifiedSyncFor (cfg : UnifiedConfig H R K) (p : ProtocolParams K)
    (st : UnifiedState H R K) (dst : H) : SyncInfo R K :=
  ⟨(st.blue dst).1, (st.blue dst).2, st.blueRef,
    (List.finRange R).map fun r => (r, st.excess r), st.epochId,
    (edgeLookup (freshEdges p.adaptTime st.blueRef st.edges) cfg.sender dst).isSome⟩

/-- Apply sync updates: adopts the first ready `SyncInfo` immediately at startup, and once ready
rotates `sync` at most once per adaptation epoch (`prev.epochId < info.epochId`) alongside
`excess` so intra-epoch clock extrapolation stays smooth without per-pong phase thrashing. -/
def unifiedApplySync (latGrid : ℕ+) (st : UnifiedState H R K) (info : SyncInfo R K) :
    UnifiedState H R K :=
  let accept := match st.sync with
    | none => true
    | some prev => !prev.ready
        || (info.ready && decide (prev.epochId < info.epochId)
            && decide (prev.refTime ≤ info.refTime))
  let rotated := st.epochId < info.epochId
  let nextExcess := if rotated
    then info.levels.foldl (fun f x => Function.update f x.1 x.2) st.excess else st.excess
  let nextStats := if rotated then fun _ => SpeakerStats.emptyN latGrid else st.curRoundStats
  let nextEpoch := if rotated then info.epochId else st.epochId
  if accept then
    { st with
      sync := some info, ready := st.ready || info.ready
      epochId := nextEpoch, excess := nextExcess, curRoundStats := nextStats }
  else
    { st with epochId := nextEpoch, excess := nextExcess, curRoundStats := nextStats }

def unifiedOffsetFromSender (cfg : UnifiedConfig H R K) (h : H) (st : UnifiedState H R K)
    (t : K) : K :=
  if h = cfg.sender then 0
  else match st.sync with
    | none => 0
    | some info =>
        let s := max (-(2 * maxRelSkew)) (min (2 * maxRelSkew) info.slope)
        info.off + s * (t - info.off - info.refTime) / (1 + s)

def unifiedNeededExcess (cfg : UnifiedConfig H R K) (delayPad : K) (p : ProtocolParams K)
    (st : UnifiedState H R K) (r : Fin R) (s : ℕ) : K :=
  if ((s * cfg.capBlock : ℕ) : K) < st.needTop r + ((p.lookahead : ℕ) : K)
  then min p.maxLat (st.excess r + delayPad) else 0

/-- Clamp safety-padded ERM excess delay into `[0, maxLat]` whenever the unpadded excess
`rawNoPad - baseTgt` itself fits within `maxLat`, while preserving `unrecovered` (`> maxLat`)
for genuinely late arrivals (`maxLat < rawNoPad - baseTgt`). -/
def unifiedPaddedExcess (maxLat pad baseTgt rawNoPad neededExc : K) : K :=
  if maxLat < rawNoPad - baseTgt then rawNoPad - baseTgt
  else min maxLat (max (max 0 (rawNoPad + pad - baseTgt)) neededExc)

/-- **Capture handover (`unifiedStepHanded`):** tracks live `tgtLat` from `.handed` frames,
cross-checks device reports against the host clock (`devSafeReport`), estimates capture device
origin + long-horizon oscillator skew via `deviceFilterWithSlow`, emits systematic + adaptive
time-paced MDS-FEC parity symbols (at most 1 parity per handover, 0 on lossless links), and
records target-relative excess delays on the parametric quadratic `unifiedLatencyGrid`. -/
def unifiedStepHanded (cfg : UnifiedConfig H R K) (up : UnifiedParams K) (h : H)
    (st : UnifiedState H R K) (now : K) (frames : List (ℕ × K)) (reported : K) :
    UnifiedOutcome H R K :=
  let p := up.base
  let b := st.capCount
  let first := (frames.head?.map Prod.fst).getD (b * cfg.capBlock)
  let tgtLat := (frames.head?.map Prod.snd).getD st.lastTarget
  let safeReported := devSafeReport up.knobs.cbJitterTol
    (devBiasTol up.knobs.biasTolFloor cfg.blockDur (-cfg.blockDur)) (-cfg.blockDur)
    now reported
  let safeRep := safeReported - ((first : K) - ((b * cfg.capBlock : ℕ) : K)) / cfg.rate
  let ring := pushBounded (2 * p.devWin) (b, now, safeRep) st.capRing
  let filt := deviceFilterWithSlow up.knobs.devSlowCap up.knobs.slowMinAnchors p.devWin
    up.capSlowStride (gateTol physRateBound p.devWin cfg.blockDur) cfg.blockDur ring st.capSlowRing
  let capEst? := filt.1
  let nextCapSlow := filt.2
  let nextCapEst := capEst?.or st.lastCapEst
  let rawCapRead := match nextCapEst with
    | some e => e.readAt cfg.rate cfg.blockDur first
    | none => (first : K) / cfg.rate
  let capRead := max (now - 2 * cfg.capBufDur) (min now rawCapRead)
  let lost := frames.isEmpty
  let cache := if lost then st.cache
    else pushBounded p.cacheCap (b, first, capRead, tgtLat) st.cache
  let k : ℕ := p.fecK
  let audio := cfg.remotes.flatMap fun dst =>
    let info := unifiedSyncFor cfg p st dst
    if lost then []
    else
      let sys := (dst, Msg.audio b first capRead tgtLat true info, b / k, b % k)
      let effPar := min p.fecParities (st.fecPar dst)
      let parities :=
        match pacedParityIdx k effPar b with
        | some j =>
            let prevG := b / k - 1
            if groupCached (st.cache.map Prod.fst) (prevG * k + k) k = true then
              [(dst, Msg.audio b first capRead tgtLat true info, prevG, k + j)]
            else []
        | none => []
      sys :: parities
  let pad := up.knobs.delayPad
  let baseTgt := unifiedBaseTarget p tgtLat
  let stats1 := (cfg.speakersOn h).foldl (fun acc r =>
    let rawDNoPad := now - capRead + cfg.speakerLead r + cfg.outBlockDur r
      + ((p.lookahead : ℕ) : K) / cfg.rate
    let excD := unifiedPaddedExcess p.maxLat pad baseTgt rawDNoPad
      (unifiedNeededExcess cfg pad p st r b)
    Function.update acc r
      (if lost then (acc r).recordUnrecovered
       else recordRecoveredUnified up.knobs.latGrid p.maxLat (acc r) excD))
    st.curRoundStats
  ⟨{ st with
      capRing := ring, capCount := b + 1, lastCapEst := nextCapEst, lastTarget := tgtLat
      capSlowRing := nextCapSlow
      cache := cache, held := addHeld p.cacheCap st.held (frames.map Prod.fst)
      capRef := if lost then st.capRef else some (first, capRead, tgtLat)
      capRefRx := if lost then st.capRefRx else now
      curRoundStats := stats1 }, [], audio, []⟩

/-- **Playback block request (`unifiedStepAsked`):** cross-checks device reports against the host
clock (`devSafeReport`), estimates speaker device origin + long-horizon oscillator skew via
`deviceFilterWithSlow`, computes live playout target using live `tgtLat` from `capRef` plus
target-relative `st.excess r`, and runs the clamped LQR regulator `playBlock`. -/
def unifiedStepAsked (toNat : K → ℕ) (cfg : UnifiedConfig H R K) (up : UnifiedParams K) (h : H)
    (st : UnifiedState H R K) (now : K) (r : Fin R) (outputs : List ℕ) (reported : K) :
    UnifiedOutcome H R K :=
  let p := up.base
  let b := st.outCount r
  let first := outputs.head?.getD 0
  let outD := cfg.outBlockDur r
  let safeReported := devSafeReport up.knobs.cbJitterTol
    (devBiasTol up.knobs.biasTolFloor outD (cfg.speakerLead r)) (cfg.speakerLead r) now reported
  let safeRep := safeReported - ((first : K) - ((b * cfg.outBlock r : ℕ) : K)) / cfg.rate
  let ring := pushBounded (2 * p.devWin) (b, now, safeRep) (st.outRing r)
  let outStride := devSlowStride toNat up.knobs.slowStrideDur outD
  let filt := deviceFilterWithSlow up.knobs.devSlowCap up.knobs.slowMinAnchors p.devWin outStride
    (gateTol physRateBound p.devWin outD) outD ring (st.outSlowRing r)
  let spkEst? := filt.1
  let nextOutSlow := filt.2
  let nextSpkEst := spkEst?.or (st.lastSpkEst r)
  let guard : K → Bool := fun x =>
    (decide (h = cfg.sender) || st.ready) && candPlayable toNat p.lookahead st.held x
      && unifiedAgeBounded cfg.rate cfg.capBlock p.lookahead p.maxLat up.knobs.ageSlack st.capRef x
      && decide (now - st.capRefRx ≤ (p.maxLat + up.knobs.ageSlack) * physRateBound)
  let rawTarget : ℕ → K := fun j =>
    match st.capRef with
    | none => 0
    | some (ref, refRead, tgtLat) =>
        let outRead := match nextSpkEst with
          | some e => e.readAt cfg.rate outD j
          | none => (j : K) / cfg.rate
        let lvl := max 0 (min (unifiedBaseTarget p tgtLat + st.excess r) p.maxLat)
        (ref : K) + (outRead - unifiedOffsetFromSender cfg h st outRead - refRead - lvl) * cfg.rate
  let target : ℕ → K :=
    unifiedClampBlockTarget cfg.rate p.speedBound p.maxLat up.knobs.ageSlack up.knobs.clampDur
      st.capRef (st.lastPlayed r) first rawTarget
  let pb := playBlock p guard target (st.lastPlayed r) (st.lqr r) outputs
  ⟨{ st with
      outRing := Function.update st.outRing r ring
      outCount := Function.update st.outCount r (b + 1)
      lastSpkEst := Function.update st.lastSpkEst r nextSpkEst
      outSlowRing := Function.update st.outSlowRing r nextOutSlow
      lastPlayed := Function.update st.lastPlayed r pb.1
      lqr := Function.update st.lqr r pb.2.1
      needTop := Function.update st.needTop r
        (playTop p guard
          (unifiedAgeBounded cfg.rate cfg.capBlock p.lookahead p.maxLat up.knobs.ageSlack st.capRef)
          target (st.lastPlayed r) (st.lqr r) outputs (st.needTop r)) }, [], [], pb.2.2⟩

/-- **Pong arrival (`unifiedReceivePong`):** updates drift-compensated `unifiedPeerEdge` and
pure blind `blindBlueSolve` (zero `pairShape`). -/
def unifiedReceivePong (cfg : UnifiedConfig H R K) (knobs : UnifiedKnobs K)
    (p : ProtocolParams K) (h origin : H) (st : UnifiedState H R K) (now : K) (x : EdgeObs K) :
    UnifiedState H R K × List (H × Msg H R K) :=
  let kept := (st.probes origin ++ [x]).filter fun y => decide (now - p.adaptTime ≤ y.sendTime)
  let st1 := { st with
    probes := Function.update st.probes origin (kept.drop (kept.length - p.probeCap)) }
  if h = cfg.sender then
    let wasReady := (edgeLookup (freshEdges p.adaptTime st.blueRef st.edges)
      cfg.sender origin).isSome
    match unifiedPeerEdge knobs.slopeGridHalf knobs.knotEnds knobs.slopePenFrac
        p now (st1.probes origin) with
    | some e =>
        let edges := setEdge st1.edges h origin e
        let st2 := { st1 with edges, blue := blindBlueSolve cfg p edges now, blueRef := now }
        let syncNow := if !wasReady then [(origin, Msg.sync (unifiedSyncFor cfg p st2 origin))]
          else []
        (st2, syncNow)
    | none => (st1, [])
  else
    let st2 :=
      if origin = cfg.sender ∧ now - x.sendTime ≤ (2 * p.maxLat + knobs.ageSlack) * physRateBound
      then { st1 with pongFence := some (x.sendTime, x.replySendTime, now) }
      else st1
    (st2, [])

/-- **Audio arrival at a non-sender (`unifiedReceiveAudio`):** records target-relative excess
delays `max 0 (rawD - baseTgt)` into the current round's fresh stats `curRoundStats`. -/
def unifiedReceiveAudio (cfg : UnifiedConfig H R K) (knobs : UnifiedKnobs K) (p : ProtocolParams K)
    (h : H) (st : UnifiedState H R K) (now : K) (seq first : ℕ) (capRead tgtLat : K)
    (brought : List ℕ) : UnifiedState H R K × List (H × Msg H R K) :=
  let broughtBlocks := (brought.map fun n => n / cfg.capBlock).dedup
  let start := (st.rxMax.map (· + 1)).getD 0
  let maxBrought := broughtBlocks.foldl max seq
  let top := max maxBrought (st.rxMax.getD maxBrought)
  let newlyArrived := broughtBlocks.filter fun s =>
    decide (s ∉ st.rxSeen ∧ (start ≤ s ∨ s ∈ st.missing))
  let seen := (st.rxSeen ++ broughtBlocks).dedup
  let gap := (List.range' start (top + 1 - start)).filter fun s => decide (s ∉ seen)
  let open1 := sortNat ((st.missing ++ gap).filter fun s => decide (s ∉ seen))
  let spks := cfg.speakersOn h
  let effGrace := p.cacheCap - 1
  let expired := open1.filter fun s => decide (s + effGrace ≤ top)
  let pad := knobs.delayPad
  let baseTgt := unifiedBaseTarget p tgtLat
  let stats1 := if st.ready then
      let sAfterArr := newlyArrived.foldl (fun acc (s : ℕ) =>
        let capReadS := capRead - ((seq : K) - (s : K)) * cfg.blockDur
        let netDelay := now - unifiedOffsetFromSender cfg h st now - capReadS
        spks.foldl (fun acc2 r =>
          let rawDNoPad := netDelay + cfg.speakerLead r + cfg.outBlockDur r
            + ((p.lookahead : ℕ) : K) / cfg.rate
          let excD := unifiedPaddedExcess p.maxLat pad baseTgt rawDNoPad
            (unifiedNeededExcess cfg pad p st r s)
          Function.update acc2 r
            (recordRecoveredUnified knobs.latGrid p.maxLat (acc2 r) excD)) acc) st.curRoundStats
      expired.foldl (fun acc _ =>
        spks.foldl (fun acc2 r =>
          Function.update acc2 r (acc2 r).recordUnrecovered) acc) sAfterArr
    else st.curRoundStats
  let fenceCap :=
    (2 * p.maxLat + 2 * cfg.capBufDur + 2 * p.tick + 2 * knobs.ageSlack) * physRateBound
  let fenced := match st.pongFence with
    | none => false
    | some (_, t3, t4) => decide (now - t4 ≤ fenceCap ∧ t3 - capRead ≤ fenceCap)
  let updRef := st.rxMax.all (· ≤ seq) && fenced
  let missing1 := open1.filter fun s => decide (top < s + effGrace)
  let st1 := { st with
    rxSeen := seen.filter fun s => decide (top < s + p.cacheCap), rxMax := some top
    missing := missing1, curRoundStats := stats1
    capRef := if updRef then some (first, capRead, tgtLat) else st.capRef
    capRefRx := if updRef then now else st.capRefRx }
  let nack := if !gap.isEmpty ∧ !missing1.isEmpty then
      [(cfg.sender, Msg.feedback st.epochId missing1 (spks.map fun r => (r, stats1 r)))]
    else []
  (st1, nack)

/-- **Feedback at the sender (`unifiedReceiveFeedback`):** accepts stats belonging to the current
round (`fbEpoch = st.epochId`) with larger `total`, updates per-destination observed NACK count and
adaptive MDS-FEC parity level (`0 → 1 → p.fecParities`), and triggers urgency-ordered paced ARQ. -/
def unifiedReceiveFeedback (cfg : UnifiedConfig H R K) (knobs : UnifiedKnobs K)
    (p : ProtocolParams K) (origin : H) (st : UnifiedState H R K) (now : K) (fbEpoch : ℕ)
    (missing : List ℕ) (stats : List (Fin R × SpeakerStats)) :
    UnifiedState H R K × List (H × Msg H R K × ℕ × ℕ) :=
  let nextStats := if fbEpoch = st.epochId then
      stats.foldl (fun acc x =>
        if (acc x.1).total ≤ x.2.total then Function.update acc x.1 x.2 else acc) st.curRoundStats
    else st.curRoundStats
  let qAll := sortNat missing.dedup
  let newNacks := st.dstNacks origin + qAll.length
  let nextNacks := if qAll.isEmpty then st.dstNacks
    else Function.update st.dstNacks origin newNacks
  let nextFec := if qAll.isEmpty then st.fecPar
    else
      let targetPar := min p.fecParities (if (knobs.fecHighNacks : ℕ) ≤ newNacks then 2 else 1)
      Function.update st.fecPar origin (max (st.fecPar origin) targetPar)
  let st1 := { st with curRoundStats := nextStats, dstNacks := nextNacks, fecPar := nextFec }
  let info := unifiedSyncFor cfg p st1 origin
  let k : ℕ := p.fecK
  let step : List (H × Msg H R K × ℕ × ℕ) × List (ℕ × K) → ℕ →
      List (H × Msg H R K × ℕ × ℕ) × List (ℕ × K) := fun acc s =>
    if acc.1.length < p.arqBatchCap ∧ !onRetxCooldown p.retxCooldown acc.2 now s then
      match st.cache.find? fun e => decide (e.1 = s ∧ now - e.2.2.1 ≤ p.maxLat) with
      | some e =>
          (acc.1 ++ [(origin, Msg.audio e.1 e.2.1 e.2.2.1 e.2.2.2 false info, e.1 / k, e.1 % k)],
           recordRetx p.cacheCap acc.2 s now)
      | none => acc
    else acc
  let paced := (st.log .audioRetx origin).all fun x => decide (knobs.retxPace ≤ now - x.1)
  let res := if paced then qAll.foldl step ([], st.lastRetx origin) else ([], st.lastRetx origin)
  ({ st1 with lastRetx := Function.update st1.lastRetx origin res.2 }, res.1)

def unifiedStepReceived (cfg : UnifiedConfig H R K) (up : UnifiedParams K) (h : H)
    (st : UnifiedState H R K) (now : K) (origin : H) (contents : Msg H R K) (brought : List ℕ)
    (stamp : K) : UnifiedOutcome H R K :=
  let p := up.base
  let st0 := { st with held := addHeld p.cacheCap st.held brought }
  match contents with
  | .ping t1 =>
      ⟨if (st0.pend origin).all fun x => decide (x.1 < t1)
        then { st0 with pend := Function.update st0.pend origin (some (t1, stamp)) } else st0,
        [], [], []⟩
  | .pong t1 t2 t3 =>
      let res := unifiedReceivePong cfg up.knobs p h origin st0 now ⟨t1, t2, t3, stamp⟩
      ⟨res.1, res.2, [], []⟩
  | .edgeReport peer e =>
      let ref := min now (e.refTime
        - ((edgeLookup st0.edges cfg.sender origin).map fun eo => eo.offsetAt now).getD 0)
      if h = cfg.sender ∧ origin ≠ peer ∧ peer ≠ cfg.sender ∧ 0 < e.minRtt
          ∧ (edgeLookup st0.edges cfg.sender origin).isSome
          ∧ ((edgeLookup st0.edges origin peer).all fun old => decide (old.refTime ≤ ref)) then
        let edges := setEdge st0.edges origin peer ⟨e.off, e.slope, ref, e.minRtt⟩
        ⟨{ st0 with edges, blue := blindBlueSolve cfg p edges now, blueRef := now }, [], [], []⟩
      else ⟨st0, [], [], []⟩
  | .sync info =>
      ⟨if h = cfg.sender then st0 else unifiedApplySync up.knobs.latGrid st0 info, [], [], []⟩
  | .audio seq first capRead tgtLat _ info =>
      if h = cfg.sender ∨ origin ≠ cfg.sender then ⟨st0, [], [], []⟩
      else
        let res := unifiedReceiveAudio cfg up.knobs p h
          (unifiedApplySync up.knobs.latGrid st0 info) now seq first capRead tgtLat brought
        ⟨res.1, res.2, [], []⟩
  | .feedback fbEpoch missing stats =>
      if h = cfg.sender then
        let res := unifiedReceiveFeedback cfg up.knobs p origin st0 now fbEpoch missing stats
        ⟨res.1, [], res.2, []⟩
      else ⟨st0, [], [], []⟩

/-- **Periodic timer (`unifiedStepTimer`):** runs **fixed-duration** `p.adaptTime` rounds (never
growing `(epochId + 1) * adaptTime`), pushes the completed round's `curRoundStats` into the
bounded FIFO history `roundHist` (keeping at most `up.ermWindow` rounds), aggregates `winStats`
across `roundHist`, selects `excess` via `chooseWindowExcess`, and resets `curRoundStats`. -/
def unifiedStepTimer (cfg : UnifiedConfig H R K) (up : UnifiedParams K) (h : H)
    (st : UnifiedState H R K) (now : K) : UnifiedOutcome H R K :=
  let p := up.base
  let pings := (cfg.peers h).map fun d => (d, Msg.ping now)
  let pongs := (cfg.peers h).filterMap fun d =>
    (st.pend d).map fun x => (d, Msg.pong x.1 x.2 now)
  if h = cfg.sender then
    let activeEdges := freshEdges p.adaptTime now st.edges
    let roundBlocks := st.capCount - st.epochCap
    let roundDone := decide (0 < roundBlocks ∧ p.adaptTime ≤ (roundBlocks : K) * cfg.blockDur)
    let nextHist := if roundDone
      then pushBounded up.ermWindow st.curRoundStats st.roundHist else st.roundHist
    let winStats : Fin R → SpeakerStats := fun r =>
      sumSpeakerStats up.knobs.latGrid (nextHist.map (· r))
    let newExcess := if roundDone
      then chooseWindowExcess up.knobs.latGrid p st.lastTarget winStats else st.excess
    let nextFecPar : H → ℕ := if roundDone then fun d =>
        let nacks := st.dstNacks d
        if nacks = 0 then st.fecPar d - 1
        else if nacks * (up.knobs.fecLowNackInv : ℕ) ≤ roundBlocks then min p.fecParities 1
        else p.fecParities
      else st.fecPar
    let nextDstNacks : H → ℕ := if roundDone then fun _ => 0 else st.dstNacks
    let st1 := { st with
      edges := activeEdges, blue := blindBlueSolve cfg p activeEdges now, blueRef := now
      epochId := if roundDone then st.epochId + 1 else st.epochId
      epochStart := if roundDone then now else st.epochStart
      epochCap := if roundDone then st.capCount else st.epochCap
      roundHist := nextHist
      curRoundStats := if roundDone then fun _ => SpeakerStats.emptyN up.knobs.latGrid
        else st.curRoundStats
      excess := newExcess
      fecPar := nextFecPar
      dstNacks := nextDstNacks }
    ⟨st1, pings ++ (cfg.remotes.map fun d => (d, Msg.sync (unifiedSyncFor cfg p st1 d))) ++ pongs,
      [], []⟩
  else
    let reports := if st.ready then
        (cfg.peers h).filterMap fun d =>
          if d = cfg.sender then none
          else (unifiedPeerEdge up.knobs.slopeGridHalf up.knobs.knotEnds up.knobs.slopePenFrac
            p now (st.probes d)).map fun e => (cfg.sender, Msg.edgeReport d e)
      else []
    let spks := cfg.speakersOn h
    let hasStats := spks.any fun r => 0 < (st.curRoundStats r).total
    let fb := if !hasStats ∧ st.missing.isEmpty then []
      else [(cfg.sender, Msg.feedback st.epochId st.missing
        (spks.map fun r => (r, st.curRoundStats r)))]
    ⟨st, pings ++ reports ++ fb ++ pongs, [], []⟩

def unifiedLaneBudget (p : ProtocolParams K) : Lane → ℕ × ℕ
  | .ping => (p.pingMsgs, 0)
  | .pong => (p.pongMsgs, 0)
  | .report => (p.reportMsgs, 0)
  | .timerFeedback => (p.fbMsgs, 0)
  | .audioFresh => (p.freshMsgs, p.freshFrames)
  | .audioRetx => (p.retxMsgs, p.retxFrames)

/-- **One event of host `h` (`unifiedStepHost`):** enforces sender-only audio symbols, gates every
send through `gateSends` with universal physical window `physRateBound`, and snaps timers to the
clock-aligned `tick` grid. -/
def unifiedStepHost (toNat : K → ℕ) (floorInt : K → ℤ) (cfg : UnifiedConfig H R K)
    (up : UnifiedParams K) (h : H) (st : UnifiedState H R K) (e : HostEvent H R K) :
    UnifiedState H R K × HostAction H R K :=
  let p := up.base
  let stInit := if st.ticking then st else { st with epochStart := e.reading }
  let o : UnifiedOutcome H R K :=
    match e.obs with
    | .handed frames reported => unifiedStepHanded cfg up h stInit e.reading frames reported
    | .asked r outputs reported =>
        unifiedStepAsked toNat cfg up h stInit e.reading r outputs reported
    | .received origin contents brought stamp =>
        unifiedStepReceived cfg up h stInit e.reading origin contents brought stamp
    | .timer => unifiedStepTimer cfg up h stInit e.reading
  let audio := if h = cfg.sender then o.audio else []
  let cands := audio.map (fun a => (a.1, a.2.1, some a.2.2))
    ++ o.ctrl.map fun c => (c.1, c.2, none)
  let gated := gateSends (unifiedLaneBudget p) (fun s => if s.isSome then cfg.capBlock else 0)
    physRateBound e.reading o.state.log cands
  let tick := (match e.obs with | .timer => true | _ => false) || !o.state.ticking
  ({ o.state with log := gated.1, ticking := true },
    ⟨gated.2, if tick then [nextTimer floorInt p.tick e.reading] else [], o.plays⟩)

def runUnifiedHostStep (toNat : K → ℕ) (floorInt : K → ℤ) (cfg : UnifiedConfig H R K)
    (up : UnifiedParams K) (h : H) (view : List (HostEvent H R K)) :
    UnifiedState H R K × HostAction H R K :=
  view.foldl (fun acc e => unifiedStepHost toNat floorInt cfg up h acc.1 e)
    (UnifiedState.init up.knobs.latGrid, ⟨[], [], []⟩)

end Handlers

/-! ## Kernel-checked rational verification of all six algorithmic upgrades -/

/-- **1. Wired LAN with off-grid `37 ppm` clock skew:** `driftCompOneWayEst` recovers exact
continuous-knot slope `37 ppm` (zero grid quantization floor!), zero `-δ W / 2` offset bias
(`off = 10` exactly), and positive exact `minRtt = 2 / 10000`. -/
theorem driftCompOneWayEst_wired_skew_rat_check :
    let δ : ℚ := 37 / 1000000 -- 37 ppm off-grid relative clock skew
    let rtt : ℚ := 2 / 10000 -- 0.2 ms wired LAN RTT (0.1 ms each way)
    let now : ℚ := 10
    let mkObs : ℚ → EdgeObs ℚ := fun t₁ =>
      let t₂ := 10 + δ * (t₁ - now) + rtt / 2 + t₁
      let t₃ := t₂ + 1 / 1000
      let t₄ := t₁ + 1 / 1000 + rtt
      ⟨t₁, t₂, t₃, t₄⟩
    let xs := [mkObs 2, mkObs 6, mkObs 10]
    (driftCompOneWayEst ⟨20, by omega⟩ ⟨4, by omega⟩ (1 / 8) (1 / 10) (1 / 100000) now 2 xs).any
      fun e => decide (e.slope = δ ∧ |e.off - 10| ≤ 1 / 1000000 ∧ |e.minRtt - rtt| ≤ 1 / 1000000)
      := by
  decide +kernel

/-- **2. Audio-device oscillator skew + gross outliers:** `deviceFilter` recovers exact `50 ppm`
DAC skew and exact drift-compensated origin `100` despite 20% gross `10 s` timestamp outliers. -/
theorem deviceFilter_skew_outlier_rat_check :
    let D : ℚ := 1 / 200 -- 5 ms audio block
    let skew : ℚ := 1 / 20000 -- 50 ppm DAC-vs-host skew
    let ring : List (ℕ × ℚ × ℚ) := (List.range 10).map fun (b : ℕ) =>
      let tcb : ℚ := 100 + (b : ℚ) * D
      let rep : ℚ := if b = 3 ∨ b = 7 then tcb + 10
        else 100 + (b : ℚ) * D * (1 + skew)
      (b, tcb, rep)
    deviceFilter 10 (1 / 1000) D ring = some ⟨9, 100 + 9 * D * skew, skew⟩ := by
  decide +kernel

/-- **3. Sliding-window forgetting ERM adapts across regime switches without freezing:**
after 1 congested round (`1 s` delay), selects `1 s`; after 2 quiet rounds (`0 s` excess) flush
the `ermWindow = 2` ring buffer, cleanly drops back to `0 s`. -/
theorem forgetting_erm_regime_switch_rat_check :
    let cfg : UnifiedConfig Unit 1 ℚ :=
      { rate := 100, sender := (), host := fun _ => (), device := fun r => r
        messages := 200, frames := 1000, devBlockSize := fun _ => 4, capBuffer := 2
        speakerLead := fun _ => 1 / 10 }
    let knobs : UnifiedKnobs ℚ :=
      { adaptTime := 2 / 5, ermWindow := ⟨2, by omega⟩, maxLat := 4, ageSlack := 1
        latGrid := ⟨20, by omega⟩, slopeGridHalf := ⟨10, by omega⟩, knotEnds := ⟨4, by omega⟩
        slopePenFrac := 1 / 8, maxReplyLag := 1 / 20
        devSlowCap := ⟨20, by omega⟩, slowMinAnchors := ⟨8, by omega⟩, slowStrideDur := 1 / 4
        devWinHalf := ⟨10, by omega⟩, biasTolFloor := 1 / 100, cbJitterTol := 1 / 32
        rttFloor := 1 / 10000, clampDur := 1 / 2, delayPad := 1 / 250
        fecK := ⟨4, by omega⟩, fecHighNacks := ⟨4, by omega⟩, fecLowNackInv := ⟨100, by omega⟩
        retxCooldown := 1 / 4, retxPace := 1 / 10, ctrlMsgsCap := ⟨10, by omega⟩ }
    let up := deriveUnifiedParams ratFloor ratSqrt cfg 1 ⟨0, 1000, 0, 100, 0, 0⟩ (1 / 100) knobs
    let recN : ℕ → ℚ → SpeakerStats → SpeakerStats := fun n d s =>
      (List.replicate n d).foldl (recordRecoveredUnified knobs.latGrid up.base.maxLat) s
    let sCong := recN 10 1 (SpeakerStats.emptyN knobs.latGrid)
    let sQuiet := recN 10 0 (SpeakerStats.emptyN knobs.latGrid)
    let st0 : UnifiedState Unit 1 ℚ :=
      { UnifiedState.init knobs.latGrid with
        ticking := true, capCount := 10, curRoundStats := fun _ => sCong }
    let st1 := (unifiedStepTimer cfg up () st0 (2 / 5)).state
    let st2 := (unifiedStepTimer cfg up ()
      { st1 with capCount := 20, curRoundStats := fun _ => sQuiet } (4 / 5)).state
    let st3 := (unifiedStepTimer cfg up ()
      { st2 with capCount := 30, curRoundStats := fun _ => sQuiet } (6 / 5)).state
    st1.excess 0 = 1 ∧ st1.epochId = 1
      ∧ st3.excess 0 = 0 ∧ st3.epochId = 3 ∧ st3.roundHist.length = 2 := by
  decide +kernel

/-- **4. Live dynamic `World.target n` tracking, low-latency mode, and exact `w_L/(2 w_Θ)` shift:**
- With pure tracking (`w_L = 0, w_Θ = 100`), tracks `50 ms → 120 ms` (`95 → 88` frames at `100 Hz`),
- With pure low-latency mode (`w_L = 10, w_Θ = 0`), immediately targets `0` base latency (`100`),
- With mixed `(w_L = 1, w_Θ = 100)`, shifts by exact `w_L / (2 w_Θ) = 5 ms` (`95.5` frames). -/
theorem live_target_tracking_rat_check :
    let cfg : UnifiedConfig Unit 1 ℚ :=
      { rate := 100, sender := (), host := fun _ => (), device := fun r => r
        messages := 200, frames := 1000, devBlockSize := fun _ => 4, capBuffer := 2
        speakerLead := fun _ => 1 / 10 }
    let knobs : UnifiedKnobs ℚ :=
      { adaptTime := 5, ermWindow := ⟨4, by omega⟩, maxLat := 4, ageSlack := 1
        latGrid := ⟨20, by omega⟩, slopeGridHalf := ⟨10, by omega⟩, knotEnds := ⟨4, by omega⟩
        slopePenFrac := 1 / 8, maxReplyLag := 5 / 8
        devSlowCap := ⟨20, by omega⟩, slowMinAnchors := ⟨8, by omega⟩, slowStrideDur := 1 / 4
        devWinHalf := ⟨10, by omega⟩, biasTolFloor := 1 / 100, cbJitterTol := 1 / 32
        rttFloor := 1 / 10000, clampDur := 1 / 2, delayPad := 1 / 250
        fecK := ⟨4, by omega⟩, fecHighNacks := ⟨4, by omega⟩, fecLowNackInv := ⟨100, by omega⟩
        retxCooldown := 1 / 4, retxPace := 1 / 10, ctrlMsgsCap := ⟨10, by omega⟩ }
    let upTrk := deriveUnifiedParams ratFloor ratSqrt cfg 1 ⟨0, 0, 100, 100, 0, 0⟩ (1 / 100) knobs
    let upLow := deriveUnifiedParams ratFloor ratSqrt cfg 1 ⟨0, 10, 0, 100, 0, 0⟩ (1 / 100) knobs
    let upMix := deriveUnifiedParams ratFloor ratSqrt cfg 1 ⟨0, 1, 100, 100, 0, 0⟩ (1 / 100) knobs
    let st0 : UnifiedState Unit 1 ℚ :=
      { UnifiedState.init knobs.latGrid with
        ticking := true, ready := true
        held := [(0, 200)], capRef := some (100, 1, 1 / 20)
        lastSpkEst := fun _ => some ⟨0, 0, 0⟩ }
    let o1 := unifiedStepAsked ratFloor cfg upTrk () st0 (9 / 10) 0 [100] 1
    let o2 := unifiedStepAsked ratFloor cfg upTrk ()
      { st0 with capRef := some (100, 1, 12 / 100) } (9 / 10) 0 [100] 1
    let oLow := unifiedStepAsked ratFloor cfg upLow () st0 (9 / 10) 0 [100] 1
    let oMix := unifiedStepAsked ratFloor cfg upMix () st0 (9 / 10) 0 [100] 1
    o1.plays = [(100, 95)] ∧ o2.plays = [(100, 88)]
      ∧ oLow.plays = [(100, 100)] ∧ oMix.plays = [(100, 191 / 2)] := by
  decide +kernel

/-- **5. Event-driven ARQ NACK on gap detection:** when sequence `2` arrives after sequence `0`,
`unifiedReceiveAudio` immediately emits a `.feedback` NACK for missing block `[1]` without
waiting for a timer tick. -/
theorem event_driven_nack_rat_check :
    let cfg : UnifiedConfig (Fin 2) 1 ℚ :=
      { rate := 100, sender := 0, host := fun _ => 1, device := fun r => r
        messages := 200, frames := 1000, devBlockSize := fun _ => 4, capBuffer := 2
        speakerLead := fun _ => 1 / 10 }
    let knobs : UnifiedKnobs ℚ :=
      { adaptTime := 5, ermWindow := ⟨4, by omega⟩, maxLat := 4, ageSlack := 1
        latGrid := ⟨20, by omega⟩, slopeGridHalf := ⟨10, by omega⟩, knotEnds := ⟨4, by omega⟩
        slopePenFrac := 1 / 8, maxReplyLag := 5 / 8
        devSlowCap := ⟨20, by omega⟩, slowMinAnchors := ⟨8, by omega⟩, slowStrideDur := 1 / 4
        devWinHalf := ⟨10, by omega⟩, biasTolFloor := 1 / 100, cbJitterTol := 1 / 32
        rttFloor := 1 / 10000, clampDur := 1 / 2, delayPad := 1 / 250
        fecK := ⟨4, by omega⟩, fecHighNacks := ⟨4, by omega⟩, fecLowNackInv := ⟨100, by omega⟩
        retxCooldown := 1 / 4, retxPace := 1 / 10, ctrlMsgsCap := ⟨10, by omega⟩ }
    let up := deriveUnifiedParams ratFloor ratSqrt cfg 1 ⟨0, 0, 100, 100, 0, 0⟩ (1 / 100) knobs
    let st0 : UnifiedState (Fin 2) 1 ℚ :=
      { UnifiedState.init knobs.latGrid with ready := true, rxMax := some 0, rxSeen := [0] }
    let res := unifiedReceiveAudio cfg knobs up.base 1 st0 1 2 8 1 (1 / 20) [8, 9, 10, 11]
    res.1.missing = [1] ∧ res.2.length = 1 := by
  decide +kernel

/-- **6. Exact `w.latency` non-double-counting & parametric quadratic ERM grid:**
with `w.latency = 10, w.tracking = 100`, at `tgtLat = 1/10 ≥ w_L/(2 w_T) = 1/20`,
`unifiedExcessLinearWeight = 0` (no double-counting!), and on `(maxLat = 4, latGrid = 20)` index `1`
equals `4 / 400 = 1 / 100`. -/
theorem excess_no_latency_double_count_rat_check :
    let cfg : UnifiedConfig Unit 1 ℚ :=
      { rate := 100, sender := (), host := fun _ => (), device := fun r => r
        messages := 200, frames := 1000, devBlockSize := fun _ => 4, capBuffer := 2
        speakerLead := fun _ => 1 / 10 }
    let knobs : UnifiedKnobs ℚ :=
      { adaptTime := 5, ermWindow := ⟨4, by omega⟩, maxLat := 4, ageSlack := 1
        latGrid := ⟨20, by omega⟩, slopeGridHalf := ⟨10, by omega⟩, knotEnds := ⟨4, by omega⟩
        slopePenFrac := 1 / 8, maxReplyLag := 5 / 8
        devSlowCap := ⟨20, by omega⟩, slowMinAnchors := ⟨8, by omega⟩, slowStrideDur := 1 / 4
        devWinHalf := ⟨10, by omega⟩, biasTolFloor := 1 / 100, cbJitterTol := 1 / 32
        rttFloor := 1 / 10000, clampDur := 1 / 2, delayPad := 1 / 250
        fecK := ⟨4, by omega⟩, fecHighNacks := ⟨4, by omega⟩, fecLowNackInv := ⟨100, by omega⟩
        retxCooldown := 1 / 4, retxPace := 1 / 10, ctrlMsgsCap := ⟨10, by omega⟩ }
    let up := deriveUnifiedParams ratFloor ratSqrt cfg 1 ⟨0, 10, 100, 100, 0, 0⟩ (1 / 100) knobs
    let sFine := recordRecoveredUnified knobs.latGrid up.base.maxLat
      (SpeakerStats.emptyN knobs.latGrid) (1 / 100)
    unifiedExcessLinearWeight up.base (1 / 10) = 0
      ∧ unifiedExcessLinearWeight up.base (1 / 40) = 5
      ∧ unifiedLatencyGrid knobs.latGrid up.base.maxLat ⟨1, by decide⟩ = 1 / 100
      ∧ chooseWindowExcess knobs.latGrid up.base (1 / 10)
          (fun (_ : Fin 1) => sFine) 0 = 1 / 100 := by
  decide +kernel

/-- **7. Long-horizon strided `deviceFilterWithSlow` resists USB quantization & persistent bias:**
- At `1.33 ms` PipeWire blocks with `0.5 ms` quantization noise and `50 ppm` true skew, the
  strided slope ring recovers slope within `150 ppm` (never saturating `±1000 ppm`),
- Under a `+50 ms` persistent driver timestamp bias, `devSafeReport` rejects the excursion and
  keeps the report locked to the host callback anchor. -/
theorem deviceFilterWithSlow_usb_and_bias_rat_check :
    let D : ℚ := 1 / 750 -- 1.333 ms PipeWire quantum (64 frames @ 48 kHz)
    let skew : ℚ := 1 / 20000 -- 50 ppm DAC-vs-host skew
    let slow : List (ℕ × ℚ) := (List.range 80).map fun i =>
      let b : ℕ := i * 187 -- ≈ 0.25 s stride
      let qErr : ℚ := if i % 2 = 0 then 1 / 2000 else -(1 / 2000) -- ±0.5 ms USB quantization
      (b, 100 + (b : ℚ) * D * skew + qErr)
    let ring : List (ℕ × ℚ × ℚ) := (List.range 10).map fun k =>
      let b : ℕ := 80 * 187 + k
      let tcb : ℚ := 100 + (b : ℚ) * D
      let qErr : ℚ := if k % 2 = 0 then 1 / 2000 else -(1 / 2000)
      (b, tcb, 100 + (b : ℚ) * D * (1 + skew) + qErr)
    let res := deviceFilterWithSlow ⟨81, by omega⟩ ⟨8, by omega⟩ 10 187 (1 / 1000) D ring slow
    let biasTol := devBiasTol (1 / 100) D (-D)
    let safePosBias := devSafeReport (1 / 32) biasTol (-D) 10 (10 - D + 1 / 20)
    let safeNegBias := devSafeReport (1 / 32) biasTol (-D) 10 (10 - D - 1 / 20)
    (res.1.any fun e => decide (|e.devSlope - skew| ≤ 15 / 100000))
      ∧ safePosBias = 10 - D ∧ safeNegBias = 10 - D := by
  decide +kernel

/-- **8. Adaptive time-paced MDS-FEC & parametric control-lane cap:**
- On high-bandwidth links (`messages = 10000`), `pingMsgs = knobs.ctrlMsgsCap`,
- On lossless wired LAN (`fecPar = 0`), `unifiedStepHanded` emits only the 1 systematic packet
  (0 FEC overhead),
- After a NACK activates FEC (`fecPar = 2`), parities `0` and `1` are emitted on DISTINCT
  handovers (`b = 4` and `b = 6`), never bursted together on `b = 3`! -/
theorem adaptive_paced_fec_and_probe_cap_rat_check :
    let cfg : UnifiedConfig (Fin 2) 1 ℚ :=
      { rate := 100, sender := 0, host := fun _ => 1, device := fun r => r
        messages := 10000, frames := 50000, devBlockSize := fun _ => 4, capBuffer := 4
        speakerLead := fun _ => 1 / 10 }
    let knobs : UnifiedKnobs ℚ :=
      { adaptTime := 5, ermWindow := ⟨4, by omega⟩, maxLat := 4, ageSlack := 1
        latGrid := ⟨20, by omega⟩, slopeGridHalf := ⟨10, by omega⟩, knotEnds := ⟨4, by omega⟩
        slopePenFrac := 1 / 8, maxReplyLag := 5 / 8
        devSlowCap := ⟨20, by omega⟩, slowMinAnchors := ⟨8, by omega⟩, slowStrideDur := 1 / 4
        devWinHalf := ⟨10, by omega⟩, biasTolFloor := 1 / 100, cbJitterTol := 1 / 32
        rttFloor := 1 / 10000, clampDur := 1 / 2, delayPad := 1 / 250
        fecK := ⟨4, by omega⟩, fecHighNacks := ⟨4, by omega⟩, fecLowNackInv := ⟨100, by omega⟩
        retxCooldown := 1 / 4, retxPace := 1 / 10, ctrlMsgsCap := ⟨10, by omega⟩ }
    let up := deriveUnifiedParams ratFloor ratSqrt cfg 1 ⟨0, 0, 100, 100, 0, 0⟩ (1 / 100) knobs
    let stLossless : UnifiedState (Fin 2) 1 ℚ :=
      { UnifiedState.init knobs.latGrid with
        ticking := true, capCount := 4
        cache := [(0, 0, 0, 1 / 20), (1, 4, 1 / 25, 1 / 20),
          (2, 8, 2 / 25, 1 / 20), (3, 12, 3 / 25, 1 / 20)] }
    let oLossless := unifiedStepHanded cfg up 0 stLossless (4 / 25) [(16, 1 / 20)] (4 / 25)
    let stNacked := (unifiedReceiveFeedback cfg knobs up.base 1 stLossless (4 / 25) 0
      [0, 1, 2, 3] []).1
    let oPar0 := unifiedStepHanded cfg up 0 stNacked (4 / 25) [(16, 1 / 20)] (4 / 25)
    let oPar1 := unifiedStepHanded cfg up 0 { stNacked with capCount := 6 } (6 / 25)
      [(24, 1 / 20)] (6 / 25)
    up.base.pingMsgs = 10
      ∧ oLossless.audio.length = 1
      ∧ stNacked.fecPar 1 = 2
      ∧ oPar0.audio.length = 2 ∧ (oPar0.audio.map fun a => a.2.2) = [(1, 0), (0, 4)]
      ∧ oPar1.audio.length = 2 ∧ (oPar1.audio.map fun a => a.2.2) = [(1, 2), (0, 5)] := by
  decide +kernel

end Unisono.Solutions.Adaptive.Unified

/-! ## The unified coded solution over `ℝ` for `UnifiedWorld` -/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Solutions.Adaptive

variable {H : Type} {R : ℕ}

/-- Construct the zero-leakage `UnifiedConfig` purely from `dep : Deployment H R`. -/
def UnifiedConfig.ofDeployment (dep : Deployment H R) : UnifiedConfig H R ℝ where
  rate := dep.rate
  sender := dep.sender
  host := dep.host
  device := dep.device
  messages := dep.messages
  frames := dep.frames
  devBlockSize := dep.devBlockSize
  capBuffer := dep.captureBuffer
  speakerLead := dep.speakerLead

/-- Derive protocol parameters purely from `dep : Deployment H R`, objective weights `c`,
speed bound `u`, and explicit algorithm parameters `knobs : UnifiedKnobs ℝ`. -/
def paramsOfDeployment (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) (knobs : UnifiedKnobs ℝ) : UnifiedParams ℝ :=
  deriveUnifiedParams Nat.floor Real.sqrt (UnifiedConfig.ofDeployment dep) lookahead
    (ObjectiveWeights.ofWeights c) u knobs

/-- **The one and only unified blind adaptive coded solution for `UnifiedWorld`**, parameterized
strictly by `dep : Deployment H R`, `lookahead`, `c : Weights`, `u`, and explicit algorithm
parameters `knobs : UnifiedKnobs ℝ` (zero hardcoded grid sizes, zero hardcoded latency horizon,
zero environment hyperparameters). -/
def unifiedSolution [DecidableEq H] (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) (knobs : UnifiedKnobs ℝ) : CodedSolution H R (Msg H R ℝ) :=
  let cfg := UnifiedConfig.ofDeployment dep
  let up := paramsOfDeployment dep lookahead c u knobs
  fun h view =>
    (runUnifiedHostStep Nat.floor Int.floor cfg up h (view.map toHostEvent)).2.toCodedAction
      up.base.fecK cfg.capBlock

/-- Only the sender ever sends coded audio symbols in `unifiedStepHost`. -/
theorem unifiedStepHost_symbol_sender [DecidableEq H] {K : Type} [Field K] [LinearOrder K]
    (toNat : K → ℕ) (floorInt : K → ℤ) (cfg : UnifiedConfig H R K) (up : UnifiedParams K)
    (h : H) (st : UnifiedState H R K) (e : HostEvent H R K)
    {c : H × Msg H R K × Option (ℕ × ℕ)}
    (hc : c ∈ (unifiedStepHost toNat floorInt cfg up h st e).2.sends) (hs : c.2.2.isSome) :
    h = cfg.sender := by
  by_contra hne
  simp only [unifiedStepHost] at hc
  have hmem := gateSends_mem hc
  simp only [hne, ite_false, List.map_nil, List.nil_append, List.mem_map] at hmem
  obtain ⟨a, -, rfl⟩ := hmem
  simp at hs

/-- **Direct sender-incident audio transport (`unifiedSolution_carriesFrames`):** `unifiedSolution`
sends audio symbols strictly from `dep.sender`, satisfying `UnifiedCompared.carriesFrames`. -/
theorem unifiedSolution_carriesFrames [DecidableEq H] (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u : ℝ) (knobs : UnifiedKnobs ℝ) :
    (unifiedSolution dep lookahead c u knobs).CarriesFramesOn
      fun h dst => h = dep.sender ∨ dst = dep.sender := by
  intro h view dst msg send hmem hne
  unfold unifiedSolution at hmem
  simp only [HostAction.toCodedAction, List.mem_map] at hmem
  obtain ⟨s, hs, hseq⟩ := hmem
  let cfg := UnifiedConfig.ofDeployment dep
  let up := paramsOfDeployment dep lookahead c u knobs
  have hsend : send = codedSendOf up.base.fecK cfg.capBlock s.2.2 := by
    have := congrArg (fun x => x.2.2) hseq
    exact this.symm
  cases hs2 : s.2.2 with
  | none =>
      rw [hsend, hs2] at hne
      simp [codedSendOf, CodedSend.needs] at hne
  | some g =>
      cases hview : view.reverse with
      | nil =>
          have hv : view = [] := List.reverse_eq_nil_iff.mp hview
          rw [hv] at hs
          simp [runUnifiedHostStep] at hs
      | cons last revInit =>
          have hv : view = revInit.reverse ++ [last] := by
            have := congrArg List.reverse hview
            simpa using this
          rw [hv, List.map_append, List.map_singleton] at hs
          unfold runUnifiedHostStep at hs
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at hs
          exact Or.inl (unifiedStepHost_symbol_sender _ _ _ _ _ _ _ hs (by simp [hs2]))

/-- **Universal physical clock advance bound on `UnifiedWorld`:** in every outcome
`p : UnifiedSpace H R`, every host clock advances by strictly less than `physRateBound` per
second of true time (`exp (5 / 10000) < 10006 / 10000`). -/
theorem unifiedWorld_clock_sub_le [DecidableEq H] (dep : Deployment H R) (p : UnifiedSpace H R)
    (h : H) {t₁ t₂ : Time} (h12 : t₁ ≤ t₂) :
    ((unifiedWorld dep p).clock h).read t₂ - ((unifiedWorld dep p).clock h).read t₁
      ≤ physRateBound * (t₂ - t₁) := by
  have hca := (StreamingWorld.clockAdvance_sub_bounds
    (PathSample.continuous_hostLogRateAt _ _ (extractRegular p.1 p.2) h)
    (PathSample.abs_hostLogRateAt_le _ _ h) h12).2
  have hexp : Real.exp maxClockLogRate ≤ physRateBound := by
    unfold maxClockLogRate physRateBound
    have h1 : (1 - (5 / 10000 : ℝ)) ≤ Real.exp (-(5 / 10000 : ℝ)) := by
      have := Real.add_one_le_exp (-(5 / 10000 : ℝ))
      linarith
    have h2 : Real.exp (5 / 10000 : ℝ) ≤ (1 - (5 / 10000 : ℝ))⁻¹ := by
      rw [← inv_inv (Real.exp (5 / 10000 : ℝ)), ← Real.exp_neg]
      exact inv_anti₀ (by norm_num) h1
    exact h2.trans (by norm_num)
  have hsub : ((unifiedWorld dep p).clock h).read t₂ - ((unifiedWorld dep p).clock h).read t₁
      = clockAdvance (PathSample.hostLogRateAt (extractHyper p.1) (extractDyn p.2) h) t₂
        - clockAdvance (PathSample.hostLogRateAt (extractHyper p.1) (extractDyn p.2) h) t₁ := by
    change PathSample.hostReading _ _ h t₂ - PathSample.hostReading _ _ h t₁ = _
    unfold PathSample.hostReading; ring
  rw [hsub]
  exact hca.trans (mul_le_mul_of_nonneg_right hexp (sub_nonneg.mpr h12))

end Unisono.Solutions.Adaptive.Unified
