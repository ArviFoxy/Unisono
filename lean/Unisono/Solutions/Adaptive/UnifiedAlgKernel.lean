-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Spec.Models.UnifiedWorldKernel
public import Unisono.Solutions.Adaptive.UnifiedBoundKernel

/-!
# Shared Scalar-Polymorphic Unified Adaptive Algorithm Kernel (`UnifiedAlgKernel`)

Single source of truth for the **one** unified, zero-leakage, bounded-memory, Rust-portable blind
adaptive coded streaming algorithm for `UnifiedWorld`, polymorphic over `WorldScalar K`:
- Instantiated at `K = Float` inside `lean/UnifiedEval.lean` so the canonical Lean discrete-event
  simulator executes the **exact** Lean algorithm (zero duplication between simulation and proofs).
- Instantiated at `K = ℝ` inside `Unisono.Solutions.Adaptive.UnifiedTightAlgorithm` to produce the
  formal `CodedSolution H R (AlgMsg H R ℝ)` analyzed on `UnifiedWorld`.

Controller components

1. **Playback timing** requires fresh synchronization for remote speakers.
   Estimated latency must lie in `[0, maxLat + lqrClampDur]` and within
   `lqrGateFrac * syncErrGate` of the selected level. Clock and timestamp
   errors enter the bound on physical latency.
2. **Continuous bounded two-half-window one-way-minimum + slope sync:** `O(1)` memory per peer,
   updating sync continuously every `knobs.syncUpdatePeriod` (decoupled from ERM epochs).
3. **Deadline selection** combines the delay histogram with a forecast from
   `UnifiedBoundKernel` based on observations and the supplied population.
   The controller never observes the sampled parameters.
-/

@[expose] public section

namespace Unisono.Solutions.Adaptive.UnifiedAlgKernel

open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel

/-! ## Universal physical oscillator constants (ONLY constants allowed) -/

/-- Universal physical clock-advance upper bound per true-time second:
`10006 / 10000 = 1.0006 > exp (5 / 10000) = exp maxClockLogRate`. -/
def physRateBoundK {K : Type} [AlgScalar K] : K := AlgScalar.ofFrac 10006 10000

/-- Slope clamp at twice the physical log-rate limit. -/
def maxRelSkewK {K : Type} [AlgScalar K] : K := AlgScalar.ofFrac 1 1000

/-! ## Zero-leakage deployment configuration and parametric knobs -/

/-- Known deployment topology and hardware contract (zero environment hyperparameters). -/
structure AlgConfig (H : Type) (R : Nat) (K : Type) where
  rate : K
  sender : H
  host : Fin R → H
  device : Fin R → Fin R
  messages : Nat
  frames : Nat
  devBlockSize : Option (Fin R) → Nat
  capBuffer : Nat
  speakerLead : Fin R → K

namespace AlgConfig

variable {H : Type} {R : Nat} {K : Type} (cfg : AlgConfig H R K)

def hosts [DecidableEq H] : List H :=
  (cfg.sender :: (List.finRange R).map cfg.host).eraseDups

def remotes [DecidableEq H] : List H :=
  cfg.hosts.filter fun d => decide (d ≠ cfg.sender)

def peers [DecidableEq H] (h : H) : List H :=
  cfg.hosts.filter fun d => decide (d ≠ h)

def speakersOn [DecidableEq H] (h : H) : List (Fin R) :=
  (List.finRange R).filter fun r => decide (cfg.host r = h)

def capBlock : Nat := max 1 (cfg.devBlockSize none)

def outBlock (r : Fin R) : Nat := max 1 (cfg.devBlockSize (some (cfg.device r)))

def blockDur [AlgScalar K] : K :=
  AlgScalar.div (AlgScalar.ofNat cfg.capBlock) cfg.rate

def outBlockDur [AlgScalar K] (r : Fin R) : K :=
  AlgScalar.div (AlgScalar.ofNat (cfg.outBlock r)) cfg.rate

def capBufDur [AlgScalar K] : K :=
  AlgScalar.mul (AlgScalar.ofNat cfg.capBuffer) cfg.blockDur

end AlgConfig

/-- Algorithm inputs shared by the simulator and proofs. -/
structure TightKnobs (K : Type) where
  /-- Hard playout latency horizon (s) on the synced sender clock (`> 0`). -/
  maxLat : K
  /-- Sliding two-half-window duration (s) for one-way-minimum + slope clock sync (`> 0`). -/
  syncWin : K
  /-- Nonnegative price multiplier for the squared uncertainty radius
  in the admission decision. The timing bound uses the full radius. -/
  syncRisk : K
  /-- Continuous sync update acceptance period (s) at receivers (`> 0`). -/
  syncUpdatePeriod : K
  /-- Maximum accepted probe reply lag `t₃ - t₂` (s, `> 0`). -/
  maxReplyLag : K
  /-- Per-peer control-lane message cap per second (`≥ 4`). -/
  ctrlMsgsCap : Nat
  /-- Half-width of odd device timestamp median window (`devWin = 2 * devWinHalf + 1`). -/
  devWinHalf : Nat
  /-- Host-clock cross-check clamp half-width (s) on audio device reports (`> 0`). -/
  devClampTol : K
  /-- Duration (s) of each ERM round (`> 0`). -/
  ermRoundDur : K
  /-- Number of recent completed ERM rounds kept in sliding FIFO window (`≥ 1`). -/
  ermWindow : Nat
  /-- Number of intervals on the quadratic latency grid (`latGrid + 1` points on `[0, maxLat]`). -/
  latGrid : Nat
  /-- Base model count before path renewal (clamped to at least one block). -/
  priorBlocks : Nat
  /-- Conservative macro-field posterior margin (in standard-normal units) for Empirical-Bayes. -/
  bayesMargin : K
  /-- Empirical-Bayes shrinkage factor toward prior mean (`∈ (0, 1]`). -/
  bayesShrink : K
  /-- Weight on `minRtt` vs `meanJitter` in Empirical-Bayes macro estimate (`∈ [0, 1]`). -/
  bayesRttWeight : K
  /-- Lower/upper clamp on estimated macro impairment `wnHat` (in standard-normal units). -/
  bayesMinZ : K
  bayesMaxZ : K
  /-- Upper cap (s) on excess-jitter samples included in blind mean-jitter estimator (`> 0`). -/
  jitCap : K
  /-- Minimum RTT/jitter floor (s) for blind precision weights and log safety (`> 0`). -/
  rttFloor : K
  /-- Systematic blocks per MDS-FEC coding group (`≥ 1`). -/
  fecK : Nat
  /-- Round NACK threshold to cover the largest reported loss in one group (`≥ 1`). -/
  fecHighNacks : Nat
  /-- Inverse low-loss NACK rate threshold (`nacks * fecLowNackInv ≤ roundBlocks` ⇒ 1 parity). -/
  fecLowNackInv : Nat
  /-- Per-block ARQ retransmission cooldown (s, `> 0`). -/
  retxCooldown : K
  /-- Minimum interval (s) between ARQ retransmission bursts (`> 0`). -/
  retxPace : K
  /-- RTT multiplier for ARQ delay margin in posterior-predictive tail (`> 0`). -/
  retxRttMult : K
  /-- Fraction of the deadline slack assigned to jitter and packet retries.
  The rest covers queues. Clipped to the unit interval in the forecast. -/
  jitterShare : K
  /-- Safety delay margin (s) added to recorded ERM delivery delays (`≥ 0`). -/
  delayPad : K
  /-- Anti-windup per-block LQR target clamp half-width (s, `> 0`). -/
  lqrClampDur : K
  /-- Positive multiple of `syncErrGate` allowed between the estimated
  latency and the selected level. -/
  lqrGateFrac : K
  /-- Resampler speed bound `u ∈ [0, 1)`. -/
  speedBound : K

/-- Last output index, rendered source position and last continuous advance
in excess of one frame, followed by the index where this run began. A
restart has no continuous incoming step and resets the run index. -/
abbrev PlayMemory (K : Type) := Nat × K × K × Nat

/-- Per-sample regulator settings. The lag is in whole capture frames. -/
structure Playout (K : Type) where
  gain : K
  lagFrames : Nat

/-- Derived lane budgets, timer period, and LQR regulator gains computed solely from `AlgConfig`,
`lookahead`, all 6 objective weights `w`, and `knobs : TightKnobs K`. -/
structure DerivedParams (K : Type) where
  lookahead : Nat
  weights : EvalWeights K
  knobs : TightKnobs K
  pingMsgs : Nat
  pongMsgs : Nat
  syncMsgs : Nat
  fbMsgs : Nat
  freshMsgs : Nat
  retxMsgs : Nat
  freshFrames : Nat
  retxFrames : Nat
  tick : K
  devWin : Nat
  fecK : Nat
  fecParities : Nat
  arqPaced : Nat
  arqReserve : Nat
  cacheCap : Nat
  grace : Nat
  playout : Playout K
  syncErrGate : K
  /-- Outer clock envelope, including single-receiver announcements. -/
  syncBudget : K
  pairedBudget : K
  fenceAge : K
  pongRttCap : K
  syncSlopeCap : K

/-- Message traffic lanes with disjoint per-second budgets summing to `(cfg.messages, cfg.frames)`.
-/
inductive AlgLane where
  | ping
  | pong
  | sync
  | feedback
  | audioFresh
  | audioRetx
  deriving DecidableEq, Repr

/-! ## Sync, ERM, and message data structures -/

/-- `O(1)` half-window accumulator for one-way-minimum + slope sync estimation. -/
structure HalfSyncWin (K : Type) where
  hasObs : Bool
  winStart : K
  minF : K
  tMinF : K
  minB : K
  tMinB : K
  minRtt : K

/-- Per-peer two-completed-half-window + active-half-window sync state (`O(1)` memory). -/
structure PeerSyncState (K : Type) where
  prev2 : HalfSyncWin K
  prev1 : HalfSyncWin K
  cur : HalfSyncWin K

/-- Estimated sender-to-host clock offset, slope, reference reading, and minimum RTT. -/
structure AlgEdgeEst (K : Type) where
  off : K
  slope : K
  refTime : K
  minRtt : K

/-- Sync + frame-synchronized playout-level payload piggybacked on audio and periodic sync messages. -/
structure AlgSyncInfo (R : Nat) (K : Type) where
  off : K
  slope : K
  refTime : K
  prevLevels : List (Fin R × K)
  levels : List (Fin R × K)
  switchFrame : Nat
  epochId : Nat
  ready : Bool

/-- Blind per-speaker delay histogram + consecutive-difference jitter accumulator for one round. -/
structure AlgSpeakerStats (K : Type) where
  counts : List Nat
  unrecovered : Nat
  total : Nat
  hasPrev : Bool
  prevDelay : K
  jitSum : K
  jitCnt : Nat
  /-- Histogram of the smaller bucket in each observed adjacent pair,
  and the last source block with its delay bucket. -/
  neighbors : List Nat × Option (Nat × Nat) := ([], none)

/-- Wire messages exchanged between hosts (strictly zero leaked environment parameters). -/
inductive AlgMsg (H : Type) (R : Nat) (K : Type) where
  | ping (t1 : K)
  | pong (t1 t2 t3 : K)
  | sync (info : AlgSyncInfo R K)
  | audio (seq first : Nat) (capRead tgtLat : K) (fresh : Bool) (info : AlgSyncInfo R K)
  | feedback (epochId : Nat) (missing : List Nat) (stats : List (Fin R × AlgSpeakerStats K))

/-- Host observation mirroring `Unisono.Spec.Observation`. -/
inductive AlgObs (H : Type) (R : Nat) (K : Type) where
  | handed (frames : List (Nat × K)) (reported : K)
  | asked (r : Fin R) (outputs : List Nat) (reported : K)
  | received (origin : H) (contents : AlgMsg H R K) (brought : List Nat) (stamp : K)
  | timer

/-- Timestamped host event mirroring `Unisono.Spec.Event`. -/
structure AlgEvent (H : Type) (R : Nat) (K : Type) where
  reading : K
  obs : AlgObs H R K

/-- Host action mirroring `Unisono.Spec.CodedTransport.CodedAction`. -/
structure AlgAction (H : Type) (R : Nat) (K : Type) where
  sends : List (H × AlgMsg H R K × Option (Nat × Nat))
  timers : List K
  plays : List (Nat × K)

/-- Bounded-memory per-host state for the unified blind adaptive algorithm (strictly flat bounded
association lists — ZERO nested closure chains, real-time Rust-portable!). -/
structure AlgState (H : Type) (R : Nat) (K : Type) where
  log : List ((AlgLane × H) × List (K × Nat))
  ticking : Bool
  peerSync : List (H × PeerSyncState K)
  edges : List (H × AlgEdgeEst K)
  sync : Option (AlgSyncInfo R K)
  syncRxTime : K
  capRing : List (Nat × K)
  capCount : Nat
  capOrigin : K
  hasCapOrigin : Bool
  lastTarget : K
  outRing : List (Fin R × List (Nat × K))
  outCount : List (Fin R × Nat)
  outOrigin : List (Fin R × K)
  cache : List (Nat × Nat × K × K)
  lastRetx : List (H × List (Nat × K))
  held : List (Nat × Nat)
  capRef : Option (Nat × K × K)
  pongFence : Option (K × K × K)
  rxMax : Option Nat
  missing : List Nat
  epochId : Nat
  epochCap : Nat
  curRoundStats : List (Fin R × AlgSpeakerStats K)
  roundHist : List (List (Fin R × AlgSpeakerStats K))
  prevLevels : List (Fin R × K)
  levels : List (Fin R × K)
  switchFrame : Nat
  lastPlayed : List (Fin R × Option (PlayMemory K))
  pend : List (H × Option (K × K))
  fecPar : List (H × Nat)
  dstNacks : List (H × Nat)

/-- Outcome of one event handler before lane budget gating and timer scheduling. -/
structure AlgOutcome (H : Type) (R : Nat) (K : Type) where
  state : AlgState H R K
  ctrl : List (H × AlgMsg H R K)
  audio : List (H × AlgMsg H R K × Nat × Nat)
  plays : List (Nat × K)

/-! ## Core scalar-polymorphic algorithm implementation -/

section Core

variable {H : Type} {R : Nat} {K : Type} [WorldScalar K] [prior : Unisono.Spec.WorldPrior K]

/-- Natural ceiling without an extra slot at an integral boundary. -/
def ceilSlots (x : K) : Nat :=
  let n := AlgScalar.floorNat x
  if AlgScalar.lt (AlgScalar.ofNat n) x then n+1 else n

/-- Maximum index distance to a retained handover in the same send window.
A pause can release the capture buffer all at once. -/
def freshSpan (cfg : AlgConfig H R K) : Nat :=
  let drift := sExp (sMul (sQ 2 1) maxClockLogRateK)
  cfg.capBuffer + ceilSlots (sMul (sMul drift physRateBoundK)
    (sDiv cfg.rate (AlgScalar.ofNat cfg.capBlock)))

/-- Enough retry capacity for a full handover span plus the current
copy, after protecting the entire cache and paced repairs. Actual sends
also depend on the outstanding traffic to this destination. -/
def spareWindowFits (cfg : AlgConfig H R K) (p : DerivedParams K) : Bool :=
  decide (p.arqReserve + p.cacheCap + freshSpan cfg <
    min p.retxMsgs (p.retxFrames / cfg.capBlock))

/-- The sender and evaluator infer copy provision from the same public
budgets as the service comparison. No observation of future sends is used. -/
def DerivedParams.toEvalKnobs (p : DerivedParams K) (cfg : AlgConfig H R K) : EvalKnobs K where
  syncWin := p.knobs.syncWin
  syncTick := p.tick
  syncUpdatePeriod := p.knobs.syncUpdatePeriod
  devWin := 2 * p.knobs.devWinHalf + 1
  retxRttMult := p.knobs.retxRttMult
  jitterShare := p.knobs.jitterShare
  immediateCopy := spareWindowFits cfg p

/-- At most one previous transmission per block per enabled residue per group.
The current handover needs room for the original and at most one repair. -/
def freshReserve (span k parities : Nat) : Nat :=
  span + parities * (span / k + 1) + 2

/-- Each parity index consumes one slot per intersected group. Both wire budgets
must cover the reserve, and pacing permits at most one symbol per handover. -/
def parityLimit (span k slots : Nat) : Nat :=
  min k ((slots - (span + 2)) / (span / k + 1))

/-- Largest nonnegative distance inside the gate whose linear and
quadratic charges together fit the budget. Rationalize the root to
avoid cancellation. A zero budget disables movement. -/
def quadraticRadius (gate linear quadratic budget : K) : K :=
  if AlgScalar.lt s0 budget then
    let twice := sAdd budget budget
    let root := AlgScalar.sqrt (sAdd (sMul linear linear)
      (sMul (sAdd quadratic quadratic) twice))
    let den := sAdd linear root
    if AlgScalar.lt s0 den then sMin gate (sDiv twice den) else gate
  else s0

/-- A solitary announcement excludes concurrent offers but older
commands can still play the same frame. For that decision use the
midpoint of the no-peer and all-peer curvatures. This minimizes the
worst regret of the two pure actions for the timing proxy. -/
def admissionPrice (R : Nat) (sole : Bool) (w : EvalWeights K) : K :=
  let paired := staticPrice R w
  if sole then sDiv (sAdd w.tracking paired) (sAdd s1 s1) else paired

/-- The late shift and squared uncertainty share a single missed-stream
budget. With no miss price retain the finite synchronization horizon. -/
def admissionRadius (R : Nat) (sole : Bool) (rate maxLat risk : K) (w : EvalWeights K) : K :=
  if AlgScalar.lt s0 w.missed then
    quadraticRadius maxLat w.latency (sMul risk (admissionPrice R sole w)) (sMul w.missed rate)
  else maxLat

/-- Dimensionless cycle price is (position / roughness) / rate⁴.
For z its square root, y = d + 1/d solves y² = z*y + 4. Use
sqrt(z*y) = 1/d - d to evaluate the damping 1 - d² without
subtracting two almost equal numbers at audio sample rates. -/
def regulationGain (z : K) : K :=
  let y := sMul (sQ 1 2) (sAdd z (AlgScalar.sqrt (sAdd (sMul z z) (sQ 16 1))))
  let r := AlgScalar.sqrt (sMul z y)
  sDiv (sAdd r r) (sAdd y r)

/-- The speed-only limit is a projection onto the full speed interval.
If position is free, hold the preceding pace. -/
def playoutGain (cfg : AlgConfig H R K) (position roughness : K) : K :=
  if AlgScalar.lt s0 position then
    if AlgScalar.lt s0 roughness then
      regulationGain (sDiv (AlgScalar.sqrt (sDiv position roughness)) (sMul cfg.rate cfg.rate))
    else s1
  else s0

/-- Derive all protocol parameters purely from `AlgConfig`, `lookahead`, 6 objective weights `w`,
and explicit `knobs : TightKnobs K`. -/
def deriveParams (cfg : AlgConfig H R K) (lookahead : Nat) (w : EvalWeights K)
    (knobs : TightKnobs K) : DerivedParams K :=
  let blkRate := sDiv cfg.rate (AlgScalar.ofNat cfg.capBlock)
  let window : K := physRateBoundK
  let baseAudio := AlgScalar.floorNat (sMul blkRate window) + 1
  let spare := cfg.messages - min cfg.messages baseAudio
  let ctrlMsgs := min (max 4 knobs.ctrlMsgsCap) (spare / 4)
  let pingMsgs := ctrlMsgs
  let pongMsgs := ctrlMsgs
  let syncMsgs := ctrlMsgs
  let fbMsgs := ctrlMsgs
  let audioMsgs := cfg.messages - pingMsgs - pongMsgs - syncMsgs - fbMsgs
  let tick : K :=
    if 2 < pingMsgs then sDiv window (AlgScalar.ofNat (pingMsgs - 2))
    else knobs.syncUpdatePeriod
  let fecK := max 1 knobs.fecK
  let span := freshSpan cfg
  let fecParities := parityLimit span fecK (min audioMsgs (cfg.frames / cfg.capBlock))
  let baseFresh := freshReserve span fecK fecParities
  let freshMsgs := min audioMsgs baseFresh
  let retxMsgs := audioMsgs - freshMsgs
  let freshFrames := min cfg.frames (freshMsgs * cfg.capBlock)
  let retxFrames := cfg.frames - freshFrames
  -- The last paced repair still needs the entire preceding group.
  let cacheCap := max (fecK + (fecParities - 1)) (AlgScalar.floorNat (sMul knobs.maxLat blkRate) + 2)
  let grace := cacheCap - 1
  let maxRetxBursts := AlgScalar.floorNat (sDiv window knobs.retxPace) + 1
  -- Reserve up to one pacing interval of new audio for each other
  -- burst, limited by an equal split of the two wire budgets.
  let share := min retxMsgs (retxFrames / cfg.capBlock) / maxRetxBursts
  let arqPaced := min share (ceilSlots (sDiv knobs.retxPace cfg.blockDur))
  let arqReserve := (maxRetxBursts - 1) * arqPaced
  let posW := sAdd w.sync w.tracking
  -- Conditional curvature in one coordinate with peer positions fixed.
  let lqrGain := playoutGain cfg (staticPrice R w) w.roughness
  -- Keep the actuator and slope limits on their own half-radius budget.
  -- Sender admission uses syncBudget below, without changing those limits.
  let syncErrGate : K :=
    if AlgScalar.lt s0 posW && AlgScalar.lt s0 w.missed then
      sMin knobs.maxLat
        (sMul (sQ 1 2) (AlgScalar.sqrt (sDiv (sMul w.missed cfg.rate) posW)))
    else knobs.maxLat
  -- Marginal catch-up charge for lag d at speed u is d * (linear + quadratic * d) / u.
  let lag := quadraticRadius (sMul knobs.lqrGateFrac syncErrGate) w.latency
    (staticPrice R w) (sMul knobs.speedBound (sMul w.missed cfg.rate))
  let playout : Playout K := ⟨lqrGain, AlgScalar.floorNat (sMul cfg.rate lag)⟩
  -- Tight derived fence age and pong RTT cap (100% derived from `TightKnobs`, zero magic constants!):
  let fenceAge : K := sMin knobs.syncWin
    (sAdd (sMul (sQ 2 1) knobs.syncUpdatePeriod) (sMul (sQ 2 1) knobs.maxLat))
  let pongRttCap : K := sMin (sMul knobs.syncWin physRateBoundK)
    (sMul (sMul (sQ 2 1) knobs.maxLat) physRateBoundK)
  -- Exact sync-slope cap derived from `syncErrGate` and worst-case slope lever arm across
  -- `GoodEdgeEst` `(3/2)*syncWin`, `syncInfoFor` `fenceAge`, and
  -- `tightSyncAgeCap = exp(2κ) * (maxLead + maxOutDur + fenceAge + pongRttCap) + fenceAge`:
  -- guarantees `|s| * totalSlopeArm ≤ syncErrGate / 4` deterministically for ALL `c.sync ∈ (0, ∞)`!
  let maxLead := (List.finRange R).foldl (fun acc r => sMax acc (cfg.speakerLead r)) s0
  let maxOutDur := (List.finRange R).foldl (fun acc r => sMax acc (cfg.outBlockDur r)) s0
  let syncAgeCap := sAdd
    (sAdd (sMul (sQ 3 2) knobs.syncWin) (sMul (sQ 2 1) fenceAge))
    (sMul (sExp (sMul (sQ 2 1) maxClockLogRateK))
      (sAdd (sAdd maxLead maxOutDur) (sAdd fenceAge pongRttCap)))
  let syncSlopeCap := sMin maxRelSkewK (sDiv syncErrGate (sMul (sQ 8 1) syncAgeCap))
  { lookahead := max 1 lookahead
    weights := w, knobs
    pingMsgs, pongMsgs, syncMsgs, fbMsgs
    freshMsgs, retxMsgs, freshFrames, retxFrames
    tick, devWin := 2 * knobs.devWinHalf + 1
    fecK, fecParities, arqPaced, arqReserve, cacheCap, grace, playout, syncErrGate
    syncBudget := admissionRadius R true cfg.rate knobs.maxLat knobs.syncRisk w
    pairedBudget := admissionRadius R false cfg.rate knobs.maxLat knobs.syncRisk w
    fenceAge, pongRttCap, syncSlopeCap }

omit prior in
/-- The six lane budgets sum identically to `(cfg.messages, cfg.frames)`. -/
theorem deriveParams_lanes (cfg : AlgConfig H R K) (lookahead : Nat) (w : EvalWeights K)
    (knobs : TightKnobs K) :
    let p := deriveParams cfg lookahead w knobs
    p.pingMsgs + p.pongMsgs + p.syncMsgs + p.fbMsgs + p.freshMsgs + p.retxMsgs = cfg.messages
      ∧ p.freshFrames + p.retxFrames = cfg.frames := by
  dsimp only [deriveParams]
  omega

/-- Clamp relative clock slope to physical limit `[-maxRelSkewK, +maxRelSkewK]`. -/
def clampSkewK (s : K) : K :=
  sMax (sNeg maxRelSkewK) (sMin maxRelSkewK s)

/-- Symmetric clamp `[-cap, +cap]` (used with `p.syncSlopeCap ≤ maxRelSkewK`). -/
def clampSymK (cap s : K) : K :=
  sMax (sNeg cap) (sMin cap s)

/-- Flat `O(|map|)` lookup on a bounded association list (zero closure chains!). -/
def assocGet {α β : Type} [DecidableEq α] (m : List (α × β)) (k : α) (default : β) : β :=
  match m.find? fun e => decide (e.1 = k) with
  | some (_, v) => v
  | none => default

/-- Flat `O(|map|)` in-place key replacement on a bounded association list. -/
def assocSet {α β : Type} [DecidableEq α] : List (α × β) → α → β → List (α × β)
  | [], k, v => [(k, v)]
  | (k', v') :: rest, k, v =>
      if k' = k then (k, v) :: rest else (k', v') :: assocSet rest k v

/-- Push element onto a bounded FIFO list of maximum length `cap`. -/
def pushBounded {α : Type} (cap : Nat) (x : α) (xs : List α) : List α :=
  let ys := xs ++ [x]
  ys.drop (ys.length - cap)

/-- `O(n log n)` merge sort over `AlgScalar.le` (pure Lean Core, real-time friendly). -/
def mergeSortedK : List K → List K → List K
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
      if AlgScalar.le x y then x :: mergeSortedK xs (y :: ys)
      else y :: mergeSortedK (x :: xs) ys

def mergeSortK (fuel : Nat) (xs : List K) : List K :=
  match fuel with
  | 0 => xs
  | fuel' + 1 =>
      if xs.length ≤ 1 then xs
      else
        let mid := xs.length / 2
        mergeSortedK (mergeSortK fuel' (xs.take mid)) (mergeSortK fuel' (xs.drop mid))

/-- Median of a list of scalars (`0` if empty). -/
def medianK (xs : List K) : K :=
  let s := mergeSortK xs.length xs
  if s.isEmpty then s0 else s.getD (s.length / 2) s0

/-- Sort natural numbers ascending and deduplicate. -/
def insertNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else if x == y then y :: ys else y :: insertNat x ys

def sortDedupNat (xs : List Nat) : List Nat :=
  xs.foldl (fun acc x => insertNat x acc) []

/-- Coalesce an interval `[lo, hi)` into a list of held intervals, keeping contiguous streaming
ranges merged into a single `[lo, hi)` span for `O(1)` lookup while respecting bounded cap. -/
def coalesceInterval (lo hi : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [(lo, hi)]
  | (a, b) :: rest =>
      if hi < a then (lo, hi) :: (a, b) :: rest
      else if b < lo then (a, b) :: coalesceInterval lo hi rest
      else coalesceInterval (min lo a) (max hi b) rest

/-- Capture and systematic FEC observations are unions of whole capture blocks.
Only the last frame of each block triggers insertion. Never fill the span
between two disjoint blocks. Evict only after all coalescing is complete. -/
def mergeHeldBlocks (cb : Nat) (held : List (Nat × Nat)) (frames : List Nat) :=
  frames.foldl (fun acc q =>
    if (q+1) % cb == 0 then coalesceInterval (q+1-cb) (q+1) acc else acc) held

def addHeldFrames (cb cap : Nat) (held : List (Nat × Nat)) (frames : List Nat) :=
  match frames with
  | [] => held
  | f :: fs =>
      let merged := mergeHeldBlocks cb held (f :: fs)
      merged.drop (merged.length - cap)

/-- Check if frame index `n` is covered by any held interval `[lo, hi)`. -/
def frameHeld (held : List (Nat × Nat)) (n : Nat) : Bool :=
  held.any fun iv => decide (iv.1 ≤ n ∧ n < iv.2)

/-- Check all frame indices from base through base + d, inclusive. -/
def candPlayableLoop (held : List (Nat × Nat)) (base : Nat) : Nat → Bool
  | 0 => frameHeld held base
  | d + 1 => frameHeld held (base + d + 1) && candPlayableLoop held base d

/-- Integers strictly within the lookahead distance of x. At an exact
integer, both endpoints of the open interval are excluded. -/
def candWindow (lookahead base : Nat) (fractional : Bool) (held : List (Nat × Nat)) : Bool :=
  let lo := base - (lookahead - 1)
  let right := if fractional then lookahead else lookahead - 1
  candPlayableLoop held lo (base - lo + right)

def candPlayableK (lookahead : Nat) (held : List (Nat × Nat)) (x : K) : Bool :=
  if AlgScalar.lt x s0 then false
  else
    let base := AlgScalar.floorNat x
    candWindow lookahead base (AlgScalar.lt (AlgScalar.ofNat base) x) held

/-! ### Component 1: `O(1)` two-half-window one-way-minimum + slope sync -/

def HalfSyncWin.empty : HalfSyncWin K :=
  ⟨false, s0, s0, s0, s0, s0, s0⟩

def PeerSyncState.empty : PeerSyncState K :=
  ⟨HalfSyncWin.empty, HalfSyncWin.empty, HalfSyncWin.empty⟩

/-- Update the two-completed-half-window one-way-minimum state with one valid 4-timestamp pong
exchange `(t1, t2, t3, t4)` and compute the continuous `(offNow, slope, now, minRtt)` estimate.
Using completed half-windows `(prev2, prev1)` eliminates 1-probe rotation noise while bounding
probe age deterministically by `(3/2) * syncWin` and probe RTT by `2 * maxLat`. -/
def updatePeerSync (kn : TightKnobs K) (slopeCap now t1 t2 t3 t4 : K)
    (ps : PeerSyncState K) : PeerSyncState K × Option (AlgEdgeEst K) :=
  let replyLag := sSub t3 t2
  let fwd := sSub t2 t1
  let bwd := sSub t4 t3
  let rtt := sAdd fwd bwd
  let maxRtt := sMul (sQ 2 1) kn.maxLat
  if AlgScalar.lt replyLag s0 || AlgScalar.lt kn.maxReplyLag replyLag
      || AlgScalar.lt t4 t1 || AlgScalar.lt now t4
      || AlgScalar.lt (sMul (sQ 1 4) kn.syncWin) (sSub now t1)
      || AlgScalar.lt rtt s0 || AlgScalar.lt maxRtt rtt then
    (ps, none)
  else
    let halfDur := sMul (sQ 1 2) kn.syncWin
    let freshW : HalfSyncWin K :=
      { hasObs := true, winStart := now
        minF := fwd, tMinF := t1, minB := bwd, tMinB := t4, minRtt := rtt }
    let rotate := !ps.cur.hasObs || AlgScalar.le (sAdd ps.cur.winStart halfDur) now
    let (p2, p1, c1) :=
      if rotate then (ps.prev1, ps.cur, freshW)
      else
        let c := ps.cur
        let (nf, ntf) := if AlgScalar.lt fwd c.minF then (fwd, t1) else (c.minF, c.tMinF)
        let (nb, ntb) := if AlgScalar.lt bwd c.minB then (bwd, t4) else (c.minB, c.tMinB)
        let nr := sMin c.minRtt rtt
        (ps.prev2, ps.prev1, { c with minF := nf, tMinF := ntf, minB := nb, tMinB := ntb, minRtt := nr })
    let ageCap := sMul (sQ 3 2) kn.syncWin
    let p1Fresh := p1.hasObs
      && AlgScalar.le p1.tMinF now && AlgScalar.le (sSub now p1.tMinF) ageCap
      && AlgScalar.le p1.tMinB now && AlgScalar.le (sSub now p1.tMinB) ageCap
    let useP12 := p1Fresh && p2.hasObs
    let c1Fresh := c1.hasObs
      && AlgScalar.le c1.tMinF now && AlgScalar.le (sSub now c1.tMinF) ageCap
      && AlgScalar.le c1.tMinB now && AlgScalar.le (sSub now c1.tMinB) ageCap
    let active := if useP12 then p1 else if c1Fresh then c1 else freshW
    let older := if useP12 then p2 else if p1Fresh then p1 else HalfSyncWin.empty
    let offCur := sMul (sQ 1 2) (sSub active.minF active.minB)
    let tCur := sMul (sQ 1 2) (sAdd active.tMinF active.tMinB)
    let slope :=
      if older.hasObs then
        let offPrev := sMul (sQ 1 2) (sSub older.minF older.minB)
        let tPrev := sMul (sQ 1 2) (sAdd older.tMinF older.tMinB)
        let dt := sSub tCur tPrev
        let minSpan := sMul (sQ 1 4) kn.syncWin
        if AlgScalar.le minSpan dt then
          clampSymK slopeCap (sDiv (sSub offCur offPrev) dt)
        else s0
      else s0
    let offNow := sAdd offCur (sMul slope (sSub now tCur))
    let rttEst := sMax kn.rttFloor active.minRtt
    (⟨p2, p1, c1⟩, some ⟨offNow, slope, now, rttEst⟩)

/-- Look up an active sender-to-peer edge estimate. -/
def lookupEdge [DecidableEq H] (edges : List (H × AlgEdgeEst K)) (dst : H) :
    Option (AlgEdgeEst K) :=
  (edges.find? fun e => decide (e.1 = dst)).map Prod.snd

/-- Insert or replace an edge estimate for `dst`. -/
def setEdgeEst [DecidableEq H] (edges : List (H × AlgEdgeEst K)) (dst : H) (e : AlgEdgeEst K) :
    List (H × AlgEdgeEst K) :=
  (dst, e) :: edges.filter fun x => decide (x.1 ≠ dst)

/-- Evaluate receiver's estimated clock offset from sender at receiver host reading `t`. -/
def offsetFromSender [DecidableEq H] (cfg : AlgConfig H R K) (h : H)
    (st : AlgState H R K) (t : K) : K :=
  if h = cfg.sender then s0
  else match st.sync with
    | none => s0
    | some info =>
        let s := clampSkewK info.slope
        let dt := sSub (sSub t info.off) info.refTime
        sAdd info.off (sDiv (sMul s dt) (sAdd s1 s))

/-- Check whether host `h` has a valid, fresh sync estimate at reading `now` (always `true` at
`cfg.sender`; on remotes requires `info.ready` and receiver-clock age `now - syncRxTime ≤ syncWin`,
100% host-time gauge invariant, muting cleanly when unavailable!). -/
def syncIsFresh [DecidableEq H] (cfg : AlgConfig H R K) (kn : TightKnobs K) (h : H)
    (st : AlgState H R K) (now : K) : Bool :=
  if h = cfg.sender then true
  else match st.sync with
    | none => false
    | some info =>
        info.ready
          && AlgScalar.le st.syncRxTime now
          && AlgScalar.le (sSub now st.syncRxTime) kn.syncWin

/-- Continuous sync acceptance: accepts initial ready sync immediately, and thereafter updates
continuously every `kn.syncUpdatePeriod` (or on epoch rotation), recording receiver-clock receipt
time `now` for gauge-invariant freshness checking. -/
def applySync (kn : TightKnobs K) (now : K) (st : AlgState H R K) (info : AlgSyncInfo R K) :
    AlgState H R K :=
  let hasPlayed := st.lastPlayed.any fun e => e.2.isSome
  let accept := match st.sync with
    | none => info.ready
    | some prev =>
        !prev.ready
          || (info.ready && (!hasPlayed
              || decide (prev.epochId < info.epochId)
              || AlgScalar.le (sAdd prev.refTime kn.syncUpdatePeriod) info.refTime))
  let rotated := st.epochId < info.epochId
  let updLv := !info.levels.isEmpty && (st.levels.isEmpty || st.switchFrame < info.switchFrame)
  let nextPrevLevels := if updLv then info.prevLevels else st.prevLevels
  let nextLevels := if updLv then info.levels else st.levels
  let nextSwitchFrame := if updLv then info.switchFrame else st.switchFrame
  let nextStats := if rotated then [] else st.curRoundStats
  let nextEpoch := if rotated then info.epochId else st.epochId
  { st with
    sync := if accept then some info else st.sync
    syncRxTime := if accept then now else st.syncRxTime
    epochId := nextEpoch
    prevLevels := nextPrevLevels
    levels := nextLevels
    switchFrame := nextSwitchFrame
    curRoundStats := nextStats }

/-! ### Component 2: Host-cross-checked median device origin filter -/

/-- Host-clock cross-checked device timestamp: clamps gross outliers and persistent driver bias
excursions tightly to `now + refOff ± tol`. -/
def safeDevReport (tol refOff now reported : K) : K :=
  let anchor := sAdd now refOff
  sMax (sSub anchor tol) (sMin (sAdd anchor tol) reported)

/-- Physical lower-side window span for capture timestamp outlier clamping: covers the full
capture buffer plus the median filter window so OS pauses never clip accurate hardware DMA
timestamps on kept capture blocks. -/
def capClampSpan (cfg : AlgConfig H R K) (devWin : Nat) : K :=
  sAdd cfg.capBufDur (sMul (AlgScalar.ofNat devWin) cfg.blockDur)

/-- Radius of the capture reference search in blocks. The guard on frame
distance allows two extra frames and a partially covered boundary block. -/
def captureSearchRadius (cfg : AlgConfig H R K) (kn : TightKnobs K) : Nat :=
  ceilSlots (sDiv (sAdd (sAdd kn.maxLat kn.lqrClampDur) cfg.capBufDur) cfg.blockDur) + 3

/-- The capture buffer extends the work window beyond the last possible
report. The bias coefficient is chosen at the original frame time. -/
def capturePauseSpans (cfg : AlgConfig H R K) (kn : TightKnobs K) : K × K × K :=
  let n := 2 * captureSearchRadius cfg kn + 2 * kn.devWinHalf
  let slow := sExp maxClockLogRateK
  let span (m : Nat) := sMul (sMul slow (AlgScalar.ofNat m)) cfg.blockDur
  (sMul slow (capClampSpan cfg (2 * kn.devWinHalf + 1)), span n, span (n + cfg.capBuffer))

/-- On playback the queue may accrue work until the end of the block.
The report's regime is already fixed at the start of the block. -/
def playbackPauseSpans (cfg : AlgConfig H R K) (kn : TightKnobs K) (r : Fin R) : K × K × K :=
  let n := 2 * kn.devWinHalf
  let span (m : Nat) := sMul (sExp maxClockLogRateK)
    (sAdd (sMul (AlgScalar.ofNat m) (cfg.outBlockDur r)) (cfg.speakerLead r))
  (span (n+1), span n, span (n+1))

/-- The reference search expands the set of possible reports, while
each median only extrapolates across its own window. -/
def captureTimestampTerms (cfg : AlgConfig H R K) (kn : TightKnobs K) : TimestampTerms K :=
  let spans := capturePauseSpans cfg kn
  let n := 2 * kn.devWinHalf
  timestampTerms (2 * captureSearchRadius cfg kn + n + 1) n cfg.blockDur spans.2.1 spans

/-- Playback can extrapolate through the current block. The request
lead affects the queue window but does not extend the bias interval. -/
def playbackTimestampTerms (cfg : AlgConfig H R K) (kn : TightKnobs K) (r : Fin R) :
    TimestampTerms K :=
  let n := 2 * kn.devWinHalf
  let width := sMul (sMul (sExp maxClockLogRateK) (AlgScalar.ofNat n)) (cfg.outBlockDur r)
  timestampTerms (n+1) (n+1) (cfg.outBlockDur r) width (playbackPauseSpans cfg kn r)

/-- Capture-side hardware timestamp outlier clamp (`[now - 2 * capClampSpan - tol, now + tol]`). -/
def safeCapReport (cfg : AlgConfig H R K) (kn : TightKnobs K) (now reported : K) : K :=
  let sp := capClampSpan cfg (2 * kn.devWinHalf + 1)
  safeDevReport (sAdd sp kn.devClampTol) (sNeg sp) now reported

/-- Physical lower-side window span for playback timestamp outlier clamping: covers `speakerLead`
plus the median filter window so OS pauses never clip accurate hardware DMA timestamps on any
non-xrun playback block. -/
def outClampSpan (cfg : AlgConfig H R K) (devWin : Nat) (r : Fin R) : K :=
  sAdd (cfg.speakerLead r) (sMul (AlgScalar.ofNat devWin) (cfg.outBlockDur r))

/-- Worst-case playback error, including the possible drift from the
oldest sample in the median through the current block. -/
def playbackClampCap (cfg : AlgConfig H R K) (kn : TightKnobs K) (r : Fin R) : K :=
  let n := 2 * kn.devWinHalf + 1
  let two := sQ 2 1
  let slip := sSub (sExp (sMul two maxClockLogRateK)) s1
  sAdd (sMul two (sAdd (outClampSpan cfg n r) kn.devClampTol))
    (sMul (sMul slip (AlgScalar.ofNat n)) (cfg.outBlockDur r))

def captureReadSq (cfg : AlgConfig H R K) (kn : TightKnobs K) : K :=
  (captureTimestampTerms cfg kn).fullWindowSq (sMul (sQ 2 1) cfg.capBufDur)
    (captureOutlierRisk kn.devWinHalf (captureSearchRadius cfg kn))

def playbackReadSq (cfg : AlgConfig H R K) (kn : TightKnobs K) (r : Fin R) : K :=
  (playbackTimestampTerms cfg kn r).fullWindowSq (playbackClampCap cfg kn r)
    (outlierMajority kn.devWinHalf)

/-- Convert capture blocks to accrued frames. The reference can move by
the permitted latency, controller clamp, capture buffer and two samples. -/
def captureFrameSq (cfg : AlgConfig H R K) (kn : TightKnobs K) : K :=
  let two := sQ 2 1
  let stretch := sExp (sMul two maxClockLogRateK)
  let rounding := sDiv two cfg.rate
  let span := sAdd (sAdd (sAdd kn.maxLat kn.lqrClampDur) cfg.capBufDur) rounding
  let slip := sMul (sMul stretch span)
    (sMul (sAdd s1 (AlgScalar.sqrt two)) (AlgScalar.sqrt oscillatorEnvelopeSq))
  squared (sAdd (sAdd (AlgScalar.sqrt (sMul stretch (captureReadSq cfg kn))) slip) rounding)

/-- A frame can use block b if its first covering pair starts in b
or at the last sample of b-1. A single interval of L+1 starts covers
both cases. Its frame count is at most (L+1)(1+u)+1. -/
def playbackCoverage (cfg : AlgConfig H R K) (kn : TightKnobs K) (r : Fin R) : K :=
  let extra := sDiv (sAdd (sQ 2 1) kn.speedBound) (AlgScalar.ofNat (cfg.outBlock r))
  sMul (sExp maxClockLogRateK) (sAdd (sAdd s1 kn.speedBound) extra)

/-- Long-run playback timestamp contribution on accrued capture frames. -/
def playbackFrameSq (cfg : AlgConfig H R K) (kn : TightKnobs K) (r : Fin R) : K :=
  sMul (playbackCoverage cfg kn r) (sMul (sExp maxClockLogRateK) (playbackReadSq cfg kn r))

/-- Per-speaker device contribution, including the capture reference.
Combining RMS errors needs no independence between the two timestamps. -/
def timestampFrameSq (cfg : AlgConfig H R K) (kn : TightKnobs K) (r : Fin R) : K :=
  squared (sAdd (AlgScalar.sqrt (captureFrameSq cfg kn))
    (AlgScalar.sqrt (playbackFrameSq cfg kn r)))

/-- A probe has nonnegative reply lag and must finish by a quarter-window.
The sender also checks the RTT separately against twice the latency limit. -/
def probeRttLimit (kn : TightKnobs K) : K :=
  sMin (sMul (sQ 2 1) kn.maxLat) (sMul (sQ 1 4) kn.syncWin)

/-- Sender-clock age at the output sample, using the accepted pong fence. -/
def outputSyncAge (cfg : AlgConfig H R K) (p : DerivedParams K) (r : Fin R) : K :=
  let dt := sAdd (sAdd (sAdd (cfg.speakerLead r) (cfg.outBlockDur r)) p.fenceAge) p.pongRttCap
  sAdd (sMul (sExp (sMul (sQ 2 1) maxClockLogRateK)) dt) p.fenceAge

/-- Coefficients of the error in the host-to-sender correction. The
network and slope terms are seconds. Multiply the drift arm by the
relative rate envelope and the read factor by the playback error. -/
structure ClockTerms (K : Type) where
  network : K
  slope : K
  driftArm : K
  readFactor : K

/-- The sender checks half the RTT plus the absolute movement since the
probe update. This movement is included in the network allowance once.
The slope also moves the estimate inside the window and at the output. -/
def clockTerms [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K) (r : Fin R) :
    ClockTerms K :=
  if cfg.host r = cfg.sender then ⟨s0, s0, s0, s0⟩ else
    let s := p.syncSlopeCap
    let den := sSub s1 s
    let half := sDiv (sMax p.knobs.rttFloor (probeRttLimit p.knobs)) (sQ 2 1)
    let radius := sMin p.syncBudget (sAdd half (sMul s p.fenceAge))
    let arm := sAdd (sMul (sQ 3 2) p.knobs.syncWin) (outputSyncAge cfg p r)
    ⟨sDiv radius den, sDiv (sMul s arm) den, sDiv (sAdd arm p.fenceAge) den, sDiv s den⟩

/-- Use the tighter of the physical relative rate and the population
second-moment estimate, including both oscillators. -/
def pairRateRms : K :=
  sMin (sSub (sExp (sMul (sQ 2 1) maxClockLogRateK)) s1)
    (AlgScalar.sqrt (sMul (sMul (sQ 4 1) (sExp (sMul (sQ 4 1) maxClockLogRateK)))
      oscillatorEnvelopeSq))

/-- Add drift and both timestamp errors to the RMS allowance for the
fixed part of the clock correction. -/
def timingFrameRms [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K) (r : Fin R)
    (device fixed : K) : K :=
  let t := clockTerms cfg p r
  let drift := sMul t.driftArm pairRateRms
  let capture := sMul device (AlgScalar.sqrt (captureFrameSq cfg p.knobs))
  let playback := sMul (sAdd t.readFactor device) (AlgScalar.sqrt (playbackFrameSq cfg p.knobs r))
  sAdd (sAdd fixed drift) (sAdd capture playback)

/-- Squared RMS allowance using the full admission limit. Zero isolates
the clock, one prices all three terms in the play-time inequality. -/
def timingFrameSq [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K) (r : Fin R)
    (device : K) : K :=
  let t := clockTerms cfg p r
  squared (timingFrameRms cfg p r device (sAdd t.network t.slope))

/-- Playback-side hardware timestamp outlier clamp
(`[now + physRateBoundK² * lead - 2 * outClampSpan - tol, now + physRateBoundK² * lead + tol]`). -/
def safeOutReport (cfg : AlgConfig H R K) (kn : TightKnobs K) (r : Fin R) (now reported : K) : K :=
  let sp := outClampSpan cfg (2 * kn.devWinHalf + 1) r
  let hiLead := sMul (sMul physRateBoundK physRateBoundK) (cfg.speakerLead r)
  safeDevReport (sAdd sp kn.devClampTol) (sSub hiLead sp) now reported

/-- Update bounded device residual ring and return the median origin estimate. -/
def updateDevOrigin (devWin : Nat) (D : K) (b : Nat) (safeRep : K)
    (ring : List (Nat × K)) : List (Nat × K) × K :=
  let resid := sSub safeRep (sMul (AlgScalar.ofNat b) D)
  let ring1 := pushBounded devWin (b, resid) ring
  (ring1, medianK (ring1.map Prod.snd))

/-! ### Component 3: Coupled sender delay selection from the delivery forecast -/

def AlgSpeakerStats.empty (latGrid : Nat) : AlgSpeakerStats K :=
  ⟨List.replicate (max 1 latGrid + 1) 0, 0, 0, false, s0, s0, 0, (List.replicate (max 1 latGrid + 2) 0, none)⟩

/-- Quadratic latency grid point `G(j) = maxLat * (j / latGrid)²`. -/
def gridPoint (latGrid : Nat) (maxLat : K) (j : Nat) : K :=
  let frac := sDiv (AlgScalar.ofNat j) (AlgScalar.ofNat (max 1 latGrid))
  sMul maxLat (sMul frac frac)

/-- Smallest grid bucket `j ≤ latGrid` with `d ≤ G(j)`, or `latGrid + 1` if `d > maxLat`. -/
def gridBucket (latGrid : Nat) (maxLat d : K) : Nat :=
  let gN := max 1 latGrid
  if AlgScalar.le d s0 then 0
  else if AlgScalar.lt maxLat d then gN + 1
  else
    let frac := AlgScalar.sqrt (sDiv d maxLat)
    let raw := AlgScalar.floorNat (sMul frac (AlgScalar.ofNat gN))
    let idx := if AlgScalar.le d (gridPoint gN maxLat raw) then raw else raw + 1
    min gN idx

/-- Keep a histogram of recovered delays and accumulate capped consecutive
differences. Clipping and temporal dependence can bias the estimate. -/
def recordDelay (kn : TightKnobs K) (s : AlgSpeakerStats K) (d : K) : AlgSpeakerStats K :=
  let gN := max 1 kn.latGrid
  let b := gridBucket gN kn.maxLat d
  let diff := AlgScalar.abs (sSub d s.prevDelay)
  let (jitSum1, jitCnt1) :=
    if s.hasPrev && AlgScalar.lt diff kn.jitCap then
      (sAdd s.jitSum diff, s.jitCnt + 1)
    else (s.jitSum, s.jitCnt)
  if b ≤ gN then
    { counts := s.counts.set b (s.counts.getD b 0 + 1)
      unrecovered := s.unrecovered
      total := s.total + 1
      hasPrev := true, prevDelay := d, jitSum := jitSum1, jitCnt := jitCnt1, neighbors := s.neighbors }
  else
    { s with
      unrecovered := s.unrecovered + 1, total := s.total + 1
      hasPrev := true, prevDelay := d, jitSum := jitSum1, jitCnt := jitCnt1 }

/-- Count a shared miss only across two adjacent source blocks. A
reordered neighbor is still a pair. Any intervening receipt can cost us
a pair, but cannot turn non-neighbors into evidence for a shared gap. -/
def observePair (state : List Nat × Option (Nat × Nat)) (id bucket : Nat) :
    List Nat × Option (Nat × Nat) :=
  let counts := state.1
  let updated := match state.2 with
    | some (prev, before) =>
        if id + 1 == prev || prev + 1 == id then
          let j := min before bucket
          counts.set j (counts.getD j 0 + 1)
        else counts
    | none => counts
  (updated, some (id, bucket))

def recordArrival (kn : TightKnobs K) (s : AlgSpeakerStats K) (id : Nat) (d : K) :
    AlgSpeakerStats K :=
  let b := gridBucket (max 1 kn.latGrid) kn.maxLat d
  { recordDelay kn s d with neighbors := observePair s.neighbors id b }

/-- Unrecovered blocks contribute to both counts without moving the delay history. -/
def recordLosses (s : AlgSpeakerStats K) (n : Nat) : AlgSpeakerStats K :=
  { s with unrecovered := s.unrecovered + n, total := s.total + n }

def recordLost (s : AlgSpeakerStats K) : AlgSpeakerStats K := recordLosses s 1

/-- Merge two `AlgSpeakerStats` across rounds in the sliding ERM window. -/
def mergeStats (latGrid : Nat) (a b : AlgSpeakerStats K) : AlgSpeakerStats K :=
  let gN := max 1 latGrid
  let counts := (List.range (gN + 1)).map fun i => a.counts.getD i 0 + b.counts.getD i 0
  let (hasPrev, prevD) :=
    if b.hasPrev then (true, b.prevDelay) else (a.hasPrev, a.prevDelay)
  -- Only the raw receipt stream observes pairs. Never join report boundaries.
  let pairs := (List.range (gN + 2)).map fun i =>
    a.neighbors.1.getD i 0 + b.neighbors.1.getD i 0
  { counts, neighbors := (pairs, none)
    unrecovered := a.unrecovered + b.unrecovered, total := a.total + b.total
    hasPrev, prevDelay := prevD
    jitSum := sAdd a.jitSum b.jitSum, jitCnt := a.jitCnt + b.jitCnt }

/-- Sum a list of round statistics for one speaker. -/
def sumWindowStats (latGrid : Nat) (xs : List (AlgSpeakerStats K)) : AlgSpeakerStats K :=
  xs.foldl (mergeStats latGrid) (AlgSpeakerStats.empty latGrid)

/-- Before feedback, use the hardware lead, lookahead and nominal
one-way transit. Retransmission time enters the late-delivery forecast
only on the probability mass that needs another attempt. -/
def startupDelay (dep : EvalDep K) (kn : TightKnobs K) (isLocal : Bool) (rtt : K) : K :=
  let hardware := sAdd dep.speakerLead (sDiv
    (AlgScalar.ofNat (dep.capBlock + dep.outBlock + dep.lookahead)) dep.rate)
  sAdd (sAdd hardware kn.delayPad) (if isLocal then s0 else sMul (sQ 1 2) rtt)

/-- Mean intensity on a remote forward path. For each family use its own
lognormal mean, median × exp(logSd² / 2). Count both endpoint hosts,
the directed link and the shared channel once each. -/
def pathRenewalRate : K :=
  let host := swRateHostK (sDiv prior.hostSwitchRate.logSd (sQ 2 1))
  let link := swRateLinkK (sDiv prior.linkSwitchRate.logSd (sQ 2 1))
  let channel := swRateChannelK (sDiv prior.channelSwitchRate.logSd (sQ 2 1))
  sAdd (sAdd host host) (sAdd link channel)

/-- Discount future rounds by path survival at the mean rate. This
prices the first buffer without using any sampled rates or switch times. -/
def renewalShare (roundDur : K) : K :=
  sSub s1 (sExp (sNeg (sMul pathRenewalRate roundDur)))

/-- Odds of a change before a uniform time in a round, at a
constant intensity with integrated hazard x. The exact value lies
between x/2 and x. These bounds protect the subtraction at small x. -/
def renewalOdds (x : K) : K :=
  let half := sMul (sQ 1 2) x
  let a := sSub s1 (sExp (sNeg x))
  if AlgScalar.lt s0 a then sMin x (sMax half (sSub (sDiv x a) s1))
  else half

/-- Weight the previous observations by survival at the mean path
intensity. Multiplying n/(n+k) by (1-exp(-x))/x amounts to adding
(n+k) times the renewal odds to the model count. Round down to give
the reports the benefit of the fractional block. The path estimate
is a proxy because a switch retains some of the link properties. -/
def forecastBlocks [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K)
    (r : Fin R) (n : Nat) : Nat :=
  let k := max 1 p.knobs.priorBlocks
  if cfg.host r = cfg.sender || n == 0 then k else
    let x := sMul pathRenewalRate p.knobs.ermRoundDur
    k + AlgScalar.floorNat (sMul (AlgScalar.ofNat (n+k)) (renewalOdds x))

/-- Model contribution to the delay survival estimate. Before feedback, the
hardware/RTT estimate sets a delay floor while the prior prices longer stalls.
Afterwards the model contributes the effective count alongside n reports. -/
def forecastContribution (prior total : Nat) (startup level model : K) : K :=
  if total == 0 then
    sMax (if AlgScalar.lt level startup then s1 else s0) model
  else
    let k := max 1 prior
    sMul (sDiv (AlgScalar.ofNat k) (AlgScalar.ofNat (total + k))) model

/-- At zero network score, add the contributions from the packet, link
and both host interfaces. The logarithmic derivative of that sum is the
scale-weighted mean of the four slopes. -/
def jitterSignal : K × K :=
  let packet := prior.packetJitter
  let link := prior.linkJitter
  let host := prior.hostJitter
  let interfaces := sAdd host.median host.median
  let total := sAdd (sAdd packet.median link.median) interfaces
  let change := sAdd (sAdd (sMul packet.median packet.slope) (sMul link.median link.slope))
    (sMul interfaces host.slope)
  (total, sDiv change total)

/-- A flat population response contains no first-order information about
the network score. A negative response reverses the inference. -/
def informative (slope : K) : Bool := AlgScalar.lt s0 slope || AlgScalar.lt slope s0

def scoreFromLog (ratio slope : K) : K :=
  if informative slope then sDiv ratio slope else s0

/-- Use only informative observations. When neither is informative both
scores are zero, the prior center. -/
def combineScores (rttSlope jitSlope weight rtt jitter : K) : K :=
  if informative rttSlope then
    if informative jitSlope then
      let w := sMax s0 (sMin s1 weight)
      sMax rtt (sAdd (sMul w rtt) (sMul (sSub s1 w) jitter))
    else rtt
  else jitter

/-- Signed log distance to the interval from nominal propagation to
one paced repair (or nominal propagation if pacing is faster). Waiting
can inflate an exchange. The argument `median` is the propagation floor's
conditional median at zero network and route scores. A faster reply
lowers the estimate even before there are jitter samples. -/
def coldImpairment (rtt median pace slope : K) : K :=
  let anchor := sMax median (sMin rtt (sMax median pace))
  scoreFromLog (sLog (sDiv rtt anchor)) slope

/-- With an empty delivery window, use the provisioned copy in the
hardware forecast. Once observations are available they already reflect
which copies actually arrived. Keep a single original and delayed repair
as the conservative prior for the unobserved part of the mixture. -/
def forecastWithReports (k : EvalKnobs K) (total : Nat) : EvalKnobs K :=
  if total == 0 then k else { k with immediateCopy := false }

/-- Forecast contribution for each deadline. Construct the link
estimate once per speaker, before accumulating the empirical counts. -/
def projectedDelivery [DecidableEq H] (span : Option K) (cfg : AlgConfig H R K) (p : DerivedParams K)
    (edges : List (H × AlgEdgeEst K)) (r : Fin R) (st : AlgSpeakerStats K) :
    Nat → K :=
  let kn := p.knobs
  let gN := max 1 kn.latGrid
  let isLocal := decide (cfg.host r = cfg.sender)
  let evalDep : EvalDep K :=
    { rate := cfg.rate, capBlock := cfg.capBlock, outBlock := cfg.outBlock r
      capBuffer := cfg.capBuffer, speakerLead := cfg.speakerLead r, lookahead := p.lookahead }
  let evalKn := forecastWithReports (p.toEvalKnobs cfg) st.total
  let rttMed0 := prior.rtt.median
  let rttSlope := prior.rtt.slope
  let jitMed0 := jitterSignal.1
  let jitSlope := jitterSignal.2
  let rttObs := match lookupEdge edges (cfg.host r) with
    | some e => sMax kn.rttFloor e.minRtt
    | none => rttMed0
  let wnRtt := scoreFromLog (sLog (sDiv rttObs rttMed0)) rttSlope
  let wnRaw :=
    if st.jitCnt > 0 then
      let jitObs := sMax kn.rttFloor (sDiv st.jitSum (AlgScalar.ofNat st.jitCnt))
      let wnJit := scoreFromLog (sLog (sDiv jitObs jitMed0)) jitSlope
      combineScores rttSlope jitSlope kn.bayesRttWeight wnRtt wnJit
    else coldImpairment rttObs rttMed0 kn.retxPace rttSlope
  let wnHat := sMax kn.bayesMinZ (sMin kn.bayesMaxZ
    (sAdd (sMul kn.bayesShrink wnRaw) kn.bayesMargin))
  -- The observed RTT sets transit and the recovery interval directly.
  -- It need not identify the hidden disturbance or outage regime.
  let rcPred :=
    { medianLinkForecast wnHat wnHat s0 s0 wnHat s0 with baseRtt := rttObs }
  let eSyncPred := if isLocal then s0 else syncRmsUpper evalKn rcPred
  let startup := startupDelay evalDep kn isLocal rttObs
  let mass := forecastBlocks cfg p r st.total
  fun j =>
    let L := gridPoint gN kn.maxLat j
    let pPred := if isLocal then s0 else
      let f := forecastJitterShare evalKn
      deliveryAt span evalDep evalKn rcPred L eSyncPred (sSub s1 f) f
    forecastContribution mass st.total startup L pPred

def deliveryPrediction [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K)
    (edges : List (H × AlgEdgeEst K)) (r : Fin R) (st : AlgSpeakerStats K) : Nat → K :=
  projectedDelivery none cfg p edges r st

/-- Each deadline mixes the same two sources. Keep the prior weight
fixed across the grid so the risk remains decreasing. -/
def speakerDeliveryForecast [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K)
    (edges : List (H × AlgEdgeEst K)) (r : Fin R) (st : AlgSpeakerStats K) :
    List K :=
  let kn := p.knobs
  let gN := max 1 kn.latGrid
  let predict := deliveryPrediction cfg p edges r st
  let mass := forecastBlocks cfg p r st.total
  let (_, probsRev) := (List.range (gN + 1)).foldl (fun (acc : Nat × List K) j =>
    let cumLe := acc.1 + st.counts.getD j 0
    let pEmp := sDiv (AlgScalar.ofNat (st.total - min st.total cumLe))
      (AlgScalar.ofNat (st.total + max 1 mass))
    (cumLe, sAdd pEmp (predict j) :: acc.2)) (0, [])
  probsRev.reverse

/-- A pair can contribute to synchronization cost only if both ends play.
Consider one receiver alone when the sender has a full table of distinct
remote estimates and *every* path fails even the RTT part of the paired
test. Require a unique shortest RTT. An incomplete table or tie keeps the
paired rule. Previously delivered schedules may still overlap this offer. -/
def soleOffer [DecidableEq H] (R : Nat) (p : DerivedParams K)
    (edges : List (H × AlgEdgeEst K)) (dst : H) : Bool :=
  edges.length == R && (lookupEdge edges dst).elim false fun e =>
    AlgScalar.lt p.pairedBudget (sMul (sQ 1 2) e.minRtt) &&
      edges.all fun a => decide (a.1 = dst) || AlgScalar.lt e.minRtt a.2.minRtt

/-- The outer envelope always applies, including during a transition. -/
def offerBudget (p : DerivedParams K) (sole : Bool) : K :=
  if sole then p.syncBudget else sMin p.syncBudget p.pairedBudget

/-- With no delivery observations, a remote whose measured RTT alone
exceeds the admission budget cannot be made ready by adding playback delay.
A missing RTT is different: the first probe can still admit the receiver.
Keep using real delivery feedback whenever any remains in the window. -/
def coldSyncBlocked [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K)
    (edges : List (H × AlgEdgeEst K)) (r : Fin R) (st : AlgSpeakerStats K) : Bool :=
  st.total == 0 && decide (cfg.host r ≠ cfg.sender) &&
    (lookupEdge edges (cfg.host r)).elim false fun e =>
      AlgScalar.lt (offerBudget p (soleOffer R p edges (cfg.host r))) (sMul (sQ 1 2) e.minRtt)

/-- Upper scale for one missed block and one interruption, per second.
The search charges interruptions separately at starts of missing runs. -/
def forecastMissPrice (cfg : AlgConfig H R K) (p : DerivedParams K) : K :=
  sAdd (sMul p.weights.missed cfg.rate)
    (sMul p.weights.discontinuities (sDiv cfg.rate (AlgScalar.ofNat cfg.capBlock)))

/-- Fraction of the upper scale due to an interruption. -/
def breakPriceShare (cfg : AlgConfig H R K) (p : DerivedParams K) : K :=
  let price := forecastMissPrice cfg p
  let stop := sMul p.weights.discontinuities (sDiv cfg.rate (AlgScalar.ofNat cfg.capBlock))
  if AlgScalar.lt s0 price then sMax s0 (sMin s1 (sDiv stop price)) else s0

/-- The sender predicts a certain miss for an unadmitted remote with no
reports. Keep this risk separate from the price used to rank deadlines. -/
def speakerMissRisk [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K)
    (edges : List (H × AlgEdgeEst K)) (r : Fin R) (st : AlgSpeakerStats K) : List K :=
  if coldSyncBlocked cfg p edges r st then List.replicate (max 1 p.knobs.latGrid + 1) s1
  else speakerDeliveryForecast cfg p edges r st

/-- Net value of one block of coverage, in units of the upper scale.
Only latency and late tracking earn credit. Keeping early tracking in
the score preserves monotonicity as the deadline increases. -/
def missPriceShare (cfg : AlgConfig H R K) (p : DerivedParams K) (tgtLat L : K) : K :=
  let price := forecastMissPrice cfg p
  let late := sMax s0 (sSub L tgtLat)
  let credit := sAdd (sMul (sMax s0 p.weights.latency) (sMax s0 L))
    (sMul (sMax s0 p.weights.tracking) (sMul late late))
  if AlgScalar.lt s0 price then
    sMax s0 (sSub (sSub s1 (breakPriceShare cfg p)) (sDiv credit price))
  else s1

/-- Worst feasible entry rate with marginal miss fraction q and no
ordering information. Every entry needs both a miss and a preceding play.
Continuing silence also caps the price by the value of the available
blocks. The slot comparison charges departures from whole-block runs. -/
def runBreakShare (b d q : K) : K :=
  sMin (sMul q d) (sMul (sSub s1 q) (sMin b d))

def runMissFactor (b d q : K) : K :=
  sAdd (sMul q b) (runBreakShare b d q)

/-- Interruption contribution of the selected deadline, in cost per second. -/
def forecastBreaks (cfg : AlgConfig H R K) (p : DerivedParams K) (tgt L q : K) : K :=
  sMul (forecastMissPrice cfg p)
    (runBreakShare (missPriceShare cfg p tgt L) (breakPriceShare cfg p) q)

/-- For each deadline, subtract observed late neighboring pairs
from all late reports. Unresolved and isolated reports are charged as
possible starts. The suffix maximum is the least decreasing upper
estimate, preserving the order required by the deadline search. -/
def entryCounts (g n : Nat) (counts pairs : List Nat) : List Nat :=
  (List.range (max 1 g + 1)).map fun j =>
    n - (counts.take (j+1)).sum - (pairs.drop (j+1)).sum

def entryCeiling (row : List Nat) (j : Nat) : Nat :=
  (row.drop j).foldr max 0

def linkedBlocks (n : Nat) (counts row : List Nat) (j : Nat) : Nat :=
  n - (counts.take (j+1)).sum - entryCeiling row j

/-- Only observations can certify neighboring misses. Keep the
model's entire contribution available for possible new interruptions. -/
def linkedShare [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K)
    (r : Fin R) (st : AlgSpeakerStats K) : Nat → K :=
  let row := entryCounts p.knobs.latGrid st.total st.counts st.neighbors.1
  let d := st.total + max 1 (forecastBlocks cfg p r st.total)
  fun j => sDiv (AlgScalar.ofNat (linkedBlocks st.total st.counts row j)) (AlgScalar.ofNat d)

/-- Forecast for the service comparison at a committed deadline.
Keep the empirical pairs and discount model queue delays predicted
to outlast one more block. The deadline search itself credits only
recorded pairs. Isolated drops and cold admission stay at full price. -/
def linkedPrediction [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K)
    (edges : List (H × AlgEdgeEst K)) (r : Fin R) (st : AlgSpeakerStats K) : Nat → K :=
  let seen := linkedShare cfg p r st
  if coldSyncBlocked cfg p edges r st then seen else
    let marginal := deliveryPrediction cfg p edges r st
    let starts := projectedDelivery (some cfg.blockDur) cfg p edges r st
    fun j => sAdd (seen j) (sMax s0 (sSub (marginal j) (starts j)))

/-- Entry mass needs both a newly missing block and an earlier available one. -/
def entryMass (q a : K) : K :=
  sMin (sMax s0 (sSub q a)) (sSub s1 q)

/-- Price the marginal missed block and a new entry into silence
separately. The latter is also bounded by the available mass. -/
def entryShare (b d q a : K) : K :=
  sMin (sMul (sMax s0 (sSub q a)) d) (sMul (sSub s1 q) (sMin b d))

def entryFactor (b d q a : K) : K :=
  sAdd (sMul q b) (entryShare b d q a)

def issuedBreaks (cfg : AlgConfig H R K) (p : DerivedParams K) (tgt L q a : K) : K :=
  sMul (forecastMissPrice cfg p)
    (entryShare (missPriceShare cfg p tgt L) (breakPriceShare cfg p) q a)

def priceEntries (cfg : AlgConfig H R K) (p : DerivedParams K) (tgt : K)
    (a : Nat → K) (row : List K) : List K :=
  let g := max 1 p.knobs.latGrid
  let d := breakPriceShare cfg p
  row.mapIdx fun j q => entryFactor (missPriceShare cfg p tgt (gridPoint g p.knobs.maxLat j)) d q (a j)

/-- With no pair information every miss could start a new interruption. -/
def priceMisses (cfg : AlgConfig H R K) (p : DerivedParams K) (tgt : K) (row : List K) : List K :=
  let g := max 1 p.knobs.latGrid
  let d := breakPriceShare cfg p
  row.mapIdx fun j q => runMissFactor (missPriceShare cfg p tgt (gridPoint g p.knobs.maxLat j)) d q

/-- The deadline search charges timing once, then credits the unplayed
part in proportion to its predicted probability, also after feedback. -/
def speakerMissFactor [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K)
    (edges : List (H × AlgEdgeEst K)) (tgtLat : K) (r : Fin R) (st : AlgSpeakerStats K) :
    List K :=
  priceEntries cfg p tgtLat (linkedShare cfg p r st) (speakerMissRisk cfg p edges r st)

/-- Search the image of each speaker's grid under a supplied index map.
The delivery table and the timing costs must use the same mapped index.
The shared sync anchor always ranges over the entire grid. -/
def chooseIndexedLevels (cfg : AlgConfig H R K) (p : DerivedParams K)
    (probTab : Fin R → List K) (tgtLat : K) (index : Fin R → Nat → Nat) : Fin R → K :=
  let kn := p.knobs
  let w := p.weights
  let gN := max 1 kn.latGrid
  let missPen := forecastMissPrice cfg p
  let spkCost (r : Fin R) (Lm : K) (j : Nat) : K :=
    let j := index r j
    let L := gridPoint gN kn.maxLat j
    let dSync := sSub L Lm
    let dTrk := sSub L tgtLat
    let pMiss := (probTab r).getD j s1
    sAdd (sAdd (sMul w.sync (sMul dSync dSync))
      (sAdd (sMul w.latency L) (sMul w.tracking (sMul dTrk dTrk))))
      (sMul missPen pMiss)
  let bestForAnchor (r : Fin R) (Lm : K) : Nat × K :=
    (List.range (gN + 1)).foldl (fun best j =>
      let v := spkCost r Lm j
      if AlgScalar.lt v best.2 then (j, v) else best) (0, spkCost r Lm 0)
  if AlgScalar.le w.sync s0 then
    fun r => gridPoint gN kn.maxLat (index r (bestForAnchor r s0).1)
  else
    let anchorScore (m : Nat) : K :=
      let Lm := gridPoint gN kn.maxLat m
      (List.finRange R).foldl (fun acc r => sAdd acc (bestForAnchor r Lm).2) s0
    let bestM := (List.range (gN + 1)).foldl (fun best m =>
      let v := anchorScore m
      if AlgScalar.lt v best.2 then (m, v) else best) (0, anchorScore 0)
    let LmStar := gridPoint gN kn.maxLat bestM.1
    fun r => gridPoint gN kn.maxLat (index r (bestForAnchor r LmStar).1)

/-- The identity map exposes every grid point to the sender and the
unrestricted hindsight benchmark. -/
def chooseTableLevels (cfg : AlgConfig H R K) (p : DerivedParams K)
    (probTab : Fin R → List K) (tgtLat : K) : Fin R → K :=
  chooseIndexedLevels cfg p probTab tgtLat (fun _ j => j)

/-- Search the forecast table with a common sync anchor. The local
score charges sync, latency, tracking, missed frames and discontinuities.
Playback accounts for roughness separately. -/
def chooseBayesErm [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K)
    (edges : List (H × AlgEdgeEst K)) (tgtLat : K)
    (winStats : Fin R → AlgSpeakerStats K) : Fin R → K :=
  chooseTableLevels cfg p (fun r => speakerMissFactor cfg p edges tgtLat r (winStats r)) tgtLat

/-- Conservative lower grid index `jLo ≤ gN` with `G(jLo) ≤ L` (whenever `0 ≤ L`). -/
def gridFloorIdx (latGrid : Nat) (maxLat L : K) : Nat :=
  let gN := max 1 latGrid
  let j := min gN (gridBucket gN maxLat L)
  if AlgScalar.le (gridPoint gN maxLat j) L then j else j - 1

/-- Score synchronization, latency, tracking, missed samples and interruptions for `lv`
at the best grid anchor, as in `chooseBayesErm`. Roughness affects the
receiver gain and the realized cost. It has no term in this stationary score. -/
def evalBayesErmScore [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K)
    (probTab : Fin R → List K) (tgtLat : K) (lv : Fin R → K) : K :=
  let kn := p.knobs
  let w := p.weights
  let gN := max 1 kn.latGrid
  let missPen := forecastMissPrice cfg p
  let evalAt (Lm : K) : K :=
    (List.finRange R).foldl (fun acc r =>
      let L := lv r
      let jLo := gridFloorIdx gN kn.maxLat L
      let dSync := sSub L Lm
      let dTrk := sSub L tgtLat
      let pMiss := (probTab r).getD jLo s1
      let c := sAdd (sAdd (sMul w.sync (sMul dSync dSync))
        (sAdd (sMul w.latency L) (sMul w.tracking (sMul dTrk dTrk))))
        (sMul missPen pMiss)
      sAdd acc c) s0
  if AlgScalar.le w.sync s0 then evalAt s0
  else
    (List.range (gN + 1)).foldl (fun best m =>
      sMin best (evalAt (gridPoint gN kn.maxLat m))) (evalAt (gridPoint gN kn.maxLat 0))

/-- Conservative grid deadline for the previous continuous command. -/
def previousGrid (p : DerivedParams K) (prev : List (Fin R × K)) (r : Fin R) : K :=
  let gN := max 1 p.knobs.latGrid
  let top := p.knobs.maxLat
  gridPoint gN top (gridFloorIdx gN top (sMax s0 (sMin (assocGet prev r s0) top)))

/-- Price an upward step in the same units as the predicted score improvement.
Each second of added playout delay can require a second of buffering. Charge
the nominal frame cost over one decision round, starting from the actual
previous command including any fractional descent. -/
def bufferCost (cfg : AlgConfig H R K) (p : DerivedParams K)
    (prev : List (Fin R × K)) (next : Fin R → K) : K :=
  let rise := (List.finRange R).foldl (fun acc r =>
    sAdd acc (sMax s0 (sSub (next r) (assocGet prev r s0)))) s0
  sMul (sMul p.weights.missed cfg.rate) (sDiv rise p.knobs.ermRoundDur)

/-- Price a second of retained delay by weighting reference intervals
by their length. For a target-sized excess X the tracking cost is
proportional to X², so the cost per second uses E[X²] / E[X]. For a
lognormal target this is the prior evaluated at 3σ/2. Only the public
prior enters this calculation. -/
def carryReference (horizon : K) : K :=
  sMin horizon (targetLatencyK (sMul (sQ 3 2) targetLogSpreadK))

/-- Carrying price per unit of excess delay over one decision round.
This also sets the break-even point for an abrupt change. -/
def roundCarry (p : DerivedParams K) : K :=
  let w := p.weights
  sMul (sAdd w.latency (sMul w.tracking (carryReference p.knobs.maxLat))) p.knobs.ermRoundDur

/-- Filling and later discarding one second of buffered audio each
cost one second of missed frames. -/
def replacePrice (cfg : AlgConfig H R K) (p : DerivedParams K) : K :=
  sMul (sQ 2 1) (sMul p.weights.missed cfg.rate)

/-- When a downward jump cannot pay for itself in one round, amortize
the fill over the same break-even horizon. -/
def initialShare (cfg : AlgConfig H R K) (p : DerivedParams K) : K :=
  let price := replacePrice cfg p
  if AlgScalar.lt s0 price then sMin s1 (sMax s0 (sDiv (roundCarry p) price)) else s1

/-- The range already used by the smooth branch of hysteresis.
A delay increase past this range can interrupt playback. -/
def smoothRoom (p : DerivedParams K) : K :=
  sMul (sQ 1 2) (sMul p.knobs.lqrGateFrac p.syncErrGate)

/-- Reserve a full round of possible speed correction inside the
smooth range. If that can exhaust the range there is no discount. -/
def discountRoom (p : DerivedParams K) : K :=
  sMax s0 (sSub (smoothRoom p) (sMul p.knobs.speedBound p.knobs.ermRoundDur))

/-- Charge the full one-round filling cost on the part of each rise
outside the remaining range. Amortize only the rest. This decision
price makes no assumption about continuity at the receiver. -/
def transitionPrice (cfg : AlgConfig H R K) (p : DerivedParams K)
    (prev : List (Fin R × K)) (next : Fin R → K) : K :=
  let full := bufferCost cfg p prev next
  let beyond := bufferCost cfg p prev (fun r => sSub (next r) (discountRoom p))
  sAdd beyond (sMul (initialShare cfg p) (sSub full beyond))

/-- Permit an abrupt reduction when the reference cost of carrying excess delay for
one round covers both discarding that audio and filling the buffer again. -/
def allowDownwardJump (cfg : AlgConfig H R K) (p : DerivedParams K) : Bool :=
  AlgScalar.le (replacePrice cfg p) (roundCarry p)

/-- Per-decision descent budget shared by the timing gate and speed regulator. -/
def drainStep (p : DerivedParams K) : K :=
  sMin (smoothRoom p)
    (sMul (sMul (sQ 1 2) p.knobs.speedBound) p.knobs.ermRoundDur)

/-- After i more decisions the command can still be at least this far
above its former level, even if every decision drains at full speed. -/
def retainedRise (p : DerivedParams K) (rise : K) (i : Nat) : K :=
  sMax s0 (sSub rise (sMul (AlgScalar.ofNat i) (sMax s0 (drainStep p))))

/-- Beyond the reported window, integrate the price of the remaining
rise from the first omitted decision until it drains. The integral
underestimates the discrete sum. Limit the additional charge to the
price of one round of missed frames, even when descent is impossible. -/
def carryTail (limit linear quadratic step z : K) : K :=
  let area := sMul (sMul z z)
    (sAdd (sMul (sQ 1 2) linear) (sMul (sQ 1 3) (sMul quadratic z)))
  if AlgScalar.lt s0 step then sMin limit (sDiv area step)
  else if AlgScalar.lt s0 area then limit else s0

/-- After the last explicitly priced decision, reserve for the part
of the rise outside the same discount range as the refill charge.
A smooth increase inside that range pays only the explicit window. -/
def beyondWindow (cfg : AlgConfig H R K) (p : DerivedParams K) (rise : K) : K :=
  carryTail (sMax s0 (sMul p.weights.missed cfg.rate))
    (sMax s0 p.weights.latency) (sMax s0 p.weights.tracking) (sMax s0 (drainStep p))
    (retainedRise p (sSub rise (discountRoom p)) (max 1 p.knobs.ermWindow + 1))

/-- Mean renewal intensity for a delivery decision. Both a change of
the forward path and a new target can invalidate a delay forecast. -/
def decisionRenewalRate : K := sAdd pathRenewalRate (swRateTargetK (sDiv prior.targetSwitchRate.logSd (sQ 2 1)))

/-- Normalize a one-time reserve into a round price. At the public
mean intensity the successive survival weights are 1, q, q², ...
where q = exp(-rate × round duration). Their sum is 1/(1-q). -/
def retentionShare (p : DerivedParams K) : K :=
  sMax s0 (sSub s1 (sExp (sNeg (sMul decisionRenewalRate p.knobs.ermRoundDur))))

/-- Cost for one speaker if all of the new delay becomes unnecessary.
Price the first history window at each decision and use the capped
integral only beyond it. The current round is already in the score. -/
def drainBill (cfg : AlgConfig H R K) (p : DerivedParams K) (rise : K) : K :=
  let cost := (List.range (max 1 p.knobs.ermWindow)).foldl (fun acc i =>
    let x := retainedRise p rise (i+1)
    sAdd acc (sMul x (sAdd (sMax s0 p.weights.latency)
      (sMul (sMax s0 p.weights.tracking) x)))) s0
  sAdd cost (beyondWindow cfg p rise)

/-- Price the midpoint between immediate absorption by later demand
and draining the entire surplus. This centers the error in the price
difference for any two rises subject to the same future demand. -/
def retentionCenter (full : K) : K := sDiv full (sAdd s1 s1)

def drainEnabled (cfg : AlgConfig H R K) (p : DerivedParams K)
    (prev : List (Fin R × K)) (next : Fin R → K) : Bool :=
  !(allowDownwardJump cfg p || !AlgScalar.lt s0 (bufferCost cfg p prev next))

def retentionReserve (cfg : AlgConfig H R K) (p : DerivedParams K)
    (prev : List (Fin R × K)) (next : Fin R → K) : K :=
  if drainEnabled cfg p prev next then
    retentionCenter ((List.finRange R).foldl (fun total r =>
      sAdd total (drainBill cfg p (sSub (next r) (assocGet prev r s0)))) s0)
  else s0

/-- Amortize the cost of retained delay over the same rounds in
which the current forecast would earn its delivery gain. Payment for
the immediate buffer increase is separate. -/
def retentionPrice (cfg : AlgConfig H R K) (p : DerivedParams K)
    (prev : List (Fin R × K)) (next : Fin R → K) : K :=
  sMul (retentionShare p) (retentionReserve cfg p prev next)

/-- Twice the receiver timing tolerance. An increase beyond this
width separates the old and new timing intervals. -/
def gateSpan (p : DerivedParams K) : K :=
  let width := sMul p.knobs.lqrGateFrac p.syncErrGate
  sAdd width width

/-- Upper limit on a rise between adjacent plays in one callback.
Each endpoint has one timing gate. The slowest permitted advance and
the fastest affine receiver clock give the remaining one-slot slack. -/
def bridgeLimit (cfg : AlgConfig H R K) (p : DerivedParams K) : K :=
  let gate := sMul p.knobs.lqrGateFrac p.syncErrGate
  let drift := sDiv maxRelSkewK (sSub s1 maxRelSkewK)
  sAdd (sAdd gate gate) (sDiv (sAdd drift p.knobs.speedBound) cfg.rate)

/-- Price one interruption per speaker on a rise across disjoint timing
gates. A gap already in progress or new callback information can absorb
the change. This is a risk bound for comparing ongoing commands. -/
def bridgePrice (cfg : AlgConfig H R K) (p : DerivedParams K)
    (prev : List (Fin R × K)) (next : Fin R → K) : K :=
  let limit := bridgeLimit cfg p
  let charge := sMax s0 (sDiv p.weights.discontinuities p.knobs.ermRoundDur)
  (List.finRange R).foldl (fun a r =>
    sAdd a (if AlgScalar.lt limit (sSub (next r) (assocGet prev r s0)) then charge else s0)) s0

/-- When descent is rate limited, cap the speed charge at a full
round's price for the proposed increases. A pure descent then pays
zero and can progress even when one grid interval exceeds a smooth
step. Abrupt descent retains the speed charge. -/
def jumpPriceAt (cfg : AlgConfig H R K) (p : DerivedParams K)
    (prev : List (Fin R × K)) (next : Fin R → K) (fill : K) : K :=
  let speed := sMul (AlgScalar.ofNat (max 1 R))
    (sMul p.weights.missed (sMul cfg.rate p.knobs.speedBound))
  let guard := if allowDownwardJump cfg p then speed else sMin speed (bufferCost cfg p prev next)
  sAdd (sMax guard fill) (retentionPrice cfg p prev next)

/-- The interval from no additional stop to one stop per exposed speaker
has this minimax center. It is a reserve for comparing commands. The
receiver still pays for actual interruptions, including unrelated ones. -/
def bridgeReserve (cfg : AlgConfig H R K) (p : DerivedParams K)
    (prev : List (Fin R × K)) (next : Fin R → K) : K :=
  sMul (sQ 1 2) (bridgePrice cfg p prev next)

/-- Keep the motion cost separate for comparisons which already vary
the interruption cost over its entire interval. -/
def motionPrice (cfg : AlgConfig H R K) (p : DerivedParams K)
    (prev : List (Fin R × K)) (next : Fin R → K) : K :=
  jumpPriceAt cfg p prev next (transitionPrice cfg p prev next)

def jumpThreshold (cfg : AlgConfig H R K) (p : DerivedParams K)
    (prev : List (Fin R × K)) (next : Fin R → K) : K :=
  sAdd (motionPrice cfg p prev next) (bridgeReserve cfg p prev next)

/-- Charge at most the positive improvement forgone by holding the old
grid levels. Above the threshold the first stage proposes the forecast
optimum. The cap search can still replace it after pricing the jump. -/
def holdCharge (threshold improvement : K) : K :=
  if AlgScalar.lt threshold improvement then s0 else sMax s0 improvement

/-- Initial hysteresis proposal, before pricing intermediate deadlines. -/
def chooseLevelsHystBase [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K)
    (edges : List (H × AlgEdgeEst K)) (tgtLat : K)
    (winStats : Fin R → AlgSpeakerStats K) (prevLevels : List (Fin R × K)) : Fin R → K :=
  let Lnew := chooseBayesErm cfg p edges tgtLat winStats
  if prevLevels.isEmpty then Lnew
  else
    let kn := p.knobs
    let gN := max 1 kn.latGrid
    let Lold := previousGrid p prevLevels
    let maxDelta := (List.finRange R).foldl (fun acc r =>
      sMax acc (AlgScalar.abs (sSub (Lnew r) (Lold r)))) s0
    let smoothGate := smoothRoom p
    if AlgScalar.le maxDelta smoothGate then Lnew
    else
      let probTab : Fin R → List K := fun r =>
        speakerMissFactor cfg p edges tgtLat r (winStats r)
      let scoreOld := evalBayesErmScore cfg p probTab tgtLat Lold
      let scoreNew := evalBayesErmScore cfg p probTab tgtLat Lnew
      let jumpThresh := jumpThreshold cfg p prevLevels Lnew
      if AlgScalar.lt jumpThresh (sSub scoreOld scoreNew) then Lnew
      else
        let maxStep := sMin smoothGate (sMul (sMul (sQ 1 2) kn.speedBound) kn.ermRoundDur)
        let Lstep : Fin R → K := fun r =>
          let d := sSub (Lnew r) (Lold r)
          if AlgScalar.lt maxStep (AlgScalar.abs d) then
            if AlgScalar.le s0 d then
              gridPoint gN kn.maxLat (gridFloorIdx gN kn.maxLat (sAdd (Lold r) maxStep))
            else
              gridPoint gN kn.maxLat (min gN (gridBucket gN kn.maxLat (sSub (Lold r) maxStep)))
          else Lnew r
        let scoreStep := evalBayesErmScore cfg p probTab tgtLat Lstep
        if AlgScalar.le scoreStep scoreOld then Lstep else Lold

/-- Cap proposed increases at a common grid deadline. Speakers already
above the cap can still decrease to the proposal. An increase never
starts below the speaker's previous conservative grid point. -/
def cappedLevels (p : DerivedParams K) (prev : List (Fin R × K))
    (best : Fin R → K) (j : Nat) (r : Fin R) : K :=
  let limit := gridPoint (max 1 p.knobs.latGrid) p.knobs.maxLat j
  sMin (best r) (sMax (previousGrid p prev r) limit)

/-- Keep the first minimizer, with no additional grid or tolerance. -/
def cheapestCap (g : Nat) (cost : Nat → K) : Nat × K :=
  (List.range (g+1)).foldl (fun incumbent j =>
    let v := cost j
    if AlgScalar.lt v incumbent.2 then (j,v) else incumbent) (0, cost 0)

/-- The first command fills an empty buffer. Limit amortization by
the time needed to traverse the full delay range at the speed limit.
Use the carrying price when it gives a shorter horizon. The speed
limit alone gives no assurance that a receiver will catch up. -/
def startupShare (cfg : AlgConfig H R K) (p : DerivedParams K) : K :=
  let reach := sMul p.knobs.speedBound p.knobs.ermRoundDur
  sMax (initialShare cfg p) (sMin s1 (sDiv reach p.knobs.maxLat))

/-- Only the hosts serving a speaker participate in the initial delay
decision. The sender already has its own clock. -/
def speakerEdgesKnown [DecidableEq H] (cfg : AlgConfig H R K) (edges : List (H × AlgEdgeEst K)) :
    Bool :=
  (List.finRange R).all fun r =>
    decide (cfg.host r = cfg.sender) || (lookupEdge edges (cfg.host r)).isSome

/-- Treat probe variation within a capture interval as tolerable
only to the extent that the sender can discount a later rise. When
the smooth range is exhausted, retain the round-trip propagation
floor evaluated at zero network, route and residual scores. -/
def probeReference (cfg : AlgConfig H R K) (p : DerivedParams K) : K :=
  sMax (baseRttK s0 s0 s0) (sMin cfg.blockDur (discountRoom p))

/-- A missing remote reply gives no evidence for reducing the
buffer. Otherwise discount the renewal charge only for round trips
longer than the reference interval. -/
def probeRenewalAt [DecidableEq H] (cfg : AlgConfig H R K) (roundDur reference : K)
    (edges : List (H × AlgEdgeEst K)) : K :=
  let slowest := edges.foldl (fun t e => sMax t e.2.minRtt) reference
  bif speakerEdgesKnown cfg edges then sMul (renewalShare roundDur) (sDiv reference slowest) else s0

def probeRenewal [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K)
    (edges : List (H × AlgEdgeEst K)) : K :=
  probeRenewalAt cfg p.knobs.ermRoundDur (probeReference cfg p) edges

/-- The ordinary startup share remains a path-independent lower bound. -/
def openingShare (cfg : AlgConfig H R K) (p : DerivedParams K) (renewal : K) : K :=
  sMax (startupShare cfg p) (sMin s1 renewal)

/-- Nominal initial fill charge per second. This decision proxy
does not assume a bound on actual startup mutes. -/
def initialPrice (cfg : AlgConfig H R K) (p : DerivedParams K) (renewal : K)
    (prev : List (Fin R × K)) (lv : Fin R → K) : K :=
  if prev.isEmpty then sMul (openingShare cfg p renewal) (sMax s0 (bufferCost cfg p prev lv)) else s0

/-- The speed threshold deters changes during playback. There is no
ongoing playback at the first decision. -/
def capPrice (cfg : AlgConfig H R K) (p : DerivedParams K) (renewal : K)
    (prev : List (Fin R × K)) (lv : Fin R → K) : K :=
  if prev.isEmpty then initialPrice cfg p renewal prev lv else sMax s0 (jumpThreshold cfg p prev lv)

/-- The forecast sums over speakers. A silent group misses every
sample and has no interruptions between playing and silence. -/
def groupSilence (cfg : AlgConfig H R K) (p : DerivedParams K) : K :=
  sMul (AlgScalar.ofNat R) (sMul p.weights.missed cfg.rate)

/-- Spread a one-time fill over the same horizon as the retained
rise. Neither the speed guard nor the carry charge is discounted. -/
def recoveryMotion (cfg : AlgConfig H R K) (p : DerivedParams K)
    (prev : List (Fin R × K)) (lv : Fin R → K) : K :=
  let fill := sMul (retentionShare p) (transitionPrice cfg p prev lv)
  sMax s0 (jumpPriceAt cfg p prev lv fill)

/-- A discounted refill has the same two timing gates as an ordinary
one. Its interruption reserve cannot fund the audio needed to refill. -/
def recoveryFee (cfg : AlgConfig H R K) (p : DerivedParams K)
    (prev : List (Fin R × K)) (lv : Fin R → K) : K :=
  sAdd (recoveryMotion cfg p prev lv) (bridgeReserve cfg p prev lv)

/-- During playback the first round must be fully funded. Top up
a smaller discounted motion price to the immediate transition price.
The bridge reserve is additional and never pays for the fill. A stalled
group can still compare a discounted rise with silence. -/
def fundedFee (cfg : AlgConfig H R K) (p : DerivedParams K) (prev : List (Fin R × K))
    (stalled : Bool) (lv : Fin R → K) : K :=
  let motion := recoveryMotion cfg p prev lv
  let paid := if stalled then motion else sMax (transitionPrice cfg p prev lv) motion
  sAdd paid (bridgeReserve cfg p prev lv)

/-- A profitable funded proposal opens the cap search in a working
group even if it also passes the ordinary jump test. Making a rise
cheaper must not revoke the discount on a shorter feasible cap. -/
def recoveryPlan (cfg : AlgConfig H R K) (p : DerivedParams K)
    (prev : List (Fin R × K)) (best : Fin R → K) (score : (Fin R → K) → K) : Bool × Bool :=
  if prev.isEmpty then (false, false) else
    let old := score (previousGrid p prev)
    let gain := sSub old (score best)
    let stalled := AlgScalar.le (groupSilence cfg p) old
    let eligible := if stalled then AlgScalar.le gain (jumpThreshold cfg p prev best)
      else !allowDownwardJump cfg p && AlgScalar.lt (fundedFee cfg p prev false best) gain
    (eligible && AlgScalar.lt s0 gain, stalled)

def recoveryOffer (cfg : AlgConfig H R K) (p : DerivedParams K)
    (prev : List (Fin R × K)) (best : Fin R → K) (score : (Fin R → K) → K) : Bool :=
  (recoveryPlan cfg p prev best score).1

/-- A missed block can include an interruption penalty that continued
silence does not incur. Require the priced cap to beat silence itself,
even when the old forecast is worse. A tie pays the ordinary price. -/
def capFee (cfg : AlgConfig H R K) (p : DerivedParams K) (renewal : K)
    (prev : List (Fin R × K)) (recover : Bool × Bool) (forecast : K) (lv : Fin R → K) : K :=
  let fee := fundedFee cfg p prev recover.2 lv
  if recover.1 && AlgScalar.lt (sAdd forecast fee) (groupSilence cfg p)
  then fee else capPrice cfg p renewal prev lv

def offerPrice (cfg : AlgConfig H R K) (p : DerivedParams K) (renewal : K)
    (prev : List (Fin R × K)) (best : Fin R → K) (score : (Fin R → K) → K) (lv : Fin R → K) : K :=
  capFee cfg p renewal prev (recoveryPlan cfg p prev best score) (score lv) lv

/-- Pass the recovery decision explicitly to the grid scan. Capturing a
partially applied score alone would repeat both endpoint forecasts at
every grid point in the compiled sender. -/
def pricedCap (cfg : AlgConfig H R K) (p : DerivedParams K) (renewal : K) (prev : List (Fin R × K))
    (best : Fin R → K) (score : (Fin R → K) → K) (recover : Bool × Bool) (j : Nat) : K :=
  let lv := cappedLevels p prev best j
  let forecast := score lv
  sAdd forecast (capFee cfg p renewal prev recover forecast lv)

/-- The full cost function for comparisons with the actual sender. -/
def capCost (cfg : AlgConfig H R K) (p : DerivedParams K) (renewal : K) (prev : List (Fin R × K))
    (best : Fin R → K) (score : (Fin R → K) → K) : Nat → K :=
  pricedCap cfg p renewal prev best score (recoveryPlan cfg p prev best score)

/-- A jump that passed the original strict test still has to pay its
threshold when compared with intermediate deadlines. A hold or a tie
reserves the gain instead and pays no jump price. -/
def acceptedPrice (threshold gain : K) : K :=
  if AlgScalar.lt threshold gain then sMax s0 threshold else s0

/-- Price the incumbent on the same forecast window as the alternatives.
The startup and ongoing charges are mutually exclusive. -/
def proposalPrice (cfg : AlgConfig H R K) (p : DerivedParams K) (renewal : K)
    (prev : List (Fin R × K)) (best base : Fin R → K) (score : (Fin R → K) → K) : K :=
  if prev.isEmpty then initialPrice cfg p renewal prev base else
    acceptedPrice (jumpThreshold cfg p prev best) (sSub (score (previousGrid p prev)) (score best))

/-- Search all caps when startup, a forecast deficit or a paid jump
could leave room for an improvement. Return the winning command and
its saving after charging for both proposals. -/
def refineLevels (cfg : AlgConfig H R K) (p : DerivedParams K) (renewal : K) (prev : List (Fin R × K))
    (best base : Fin R → K) (score : (Fin R → K) → K) : (Fin R → K) × K :=
  let incumbent := sAdd (score base) (proposalPrice cfg p renewal prev best base score)
  if prev.isEmpty || AlgScalar.lt (score best) incumbent then
    let recover := recoveryPlan cfg p prev best score
    let offer := cheapestCap (max 1 p.knobs.latGrid) (pricedCap cfg p renewal prev best score recover)
    if AlgScalar.lt offer.2 incumbent then
      (cappedLevels p prev best offer.1, sSub incumbent offer.2)
    else (base, s0)
  else (base, s0)

def chooseLevelsHystRaw [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K)
    (edges : List (H × AlgEdgeEst K)) (tgtLat : K)
    (winStats : Fin R → AlgSpeakerStats K) (prevLevels : List (Fin R × K)) : Fin R → K :=
  let best := chooseBayesErm cfg p edges tgtLat winStats
  let base := chooseLevelsHystBase cfg p edges tgtLat winStats prevLevels
  let prob := fun r => speakerMissFactor cfg p edges tgtLat r (winStats r)
  (refineLevels cfg p (probeRenewal cfg p edges) prevLevels best base (evalBayesErmScore cfg p prob tgtLat)).1

/-- Limit each speaker's descent from its own last continuous command.
A large buffer at a peer must never force this speaker to fill. -/
def drainFloor (p : DerivedParams K) (prev : List (Fin R × K)) (r : Fin R) : K :=
  let old := sMin (assocGet prev r s0) p.knobs.maxLat
  sMax s0 (sMin p.knobs.maxLat (sSub old (drainStep p)))

/-- Lower deadline used to price a continuous command on the delivery grid. -/
def gridSnap (p : DerivedParams K) (x : K) : K :=
  let g := max 1 p.knobs.latGrid
  gridPoint g p.knobs.maxLat (gridFloorIdx g p.knobs.maxLat x)

/-- Limit descent after the empirical risk comparison, without rounding
a fractional command back up to the previous grid point. -/
def chooseLevelsHyst [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K)
    (edges : List (H × AlgEdgeEst K)) (tgtLat : K)
    (winStats : Fin R → AlgSpeakerStats K) (prevLevels : List (Fin R × K)) : Fin R → K :=
  let Lraw := chooseLevelsHystRaw cfg p edges tgtLat winStats prevLevels
  if prevLevels.isEmpty || allowDownwardJump cfg p then Lraw
  else
    fun r => sMax (Lraw r) (drainFloor p prevLevels r)

/-- Memoize the input rows and map the result of a single anchor search. -/
def chooseBayesErmList [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K)
    (probList : List (List K)) (tgtLat : K) : List K :=
  (List.finRange R).map (chooseTableLevels cfg p (fun r => probList.getD r.val []) tgtLat)

/-- Memoized list-taking implementation of `evalBayesErmScore`, provably identical to
`evalBayesErmScore` on `fun r => lvList.getD r.val s0`. -/
def evalBayesErmScoreList [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K)
    (probList : List (List K)) (tgtLat : K) (lvList : List K) : K :=
  let kn := p.knobs
  let w := p.weights
  let gN := max 1 kn.latGrid
  let missPen := forecastMissPrice cfg p
  let spkPre : List (K × K × K) := (List.finRange R).map fun r =>
    let L := lvList.getD r.val s0
    let jLo := gridFloorIdx gN kn.maxLat L
    let dTrk := sSub L tgtLat
    let pMiss := (probList.getD r.val []).getD jLo s1
    (L, sAdd (sMul w.latency L) (sMul w.tracking (sMul dTrk dTrk)), sMul missPen pMiss)
  let evalAt (Lm : K) : K :=
    spkPre.foldl (fun acc pair =>
      let dSync := sSub pair.1 Lm
      sAdd acc (sAdd (sAdd (sMul w.sync (sMul dSync dSync)) pair.2.1) pair.2.2)) s0
  if AlgScalar.le w.sync s0 then evalAt s0
  else
    (List.range (gN + 1)).foldl (fun best m =>
      sMin best (evalAt (gridPoint gN kn.maxLat m))) (evalAt (gridPoint gN kn.maxLat 0))

def chooseLevelsHystBaseList [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K)
    (probList : List (List K)) (tgtLat : K)
    (prevLevels : List (Fin R × K)) (LnewList : List K) : List K :=
  if prevLevels.isEmpty then LnewList
  else
    let kn := p.knobs
    let gN := max 1 kn.latGrid
    let LoldList := (List.finRange R).map (previousGrid p prevLevels)
    let maxDelta := (List.finRange R).foldl (fun acc r =>
      sMax acc (AlgScalar.abs (sSub (LnewList.getD r.val s0) (LoldList.getD r.val s0)))) s0
    let smoothGate := smoothRoom p
    if AlgScalar.le maxDelta smoothGate then LnewList
    else
      let scoreOld := evalBayesErmScoreList cfg p probList tgtLat LoldList
      let scoreNew := evalBayesErmScoreList cfg p probList tgtLat LnewList
      let jumpThresh := jumpThreshold cfg p prevLevels (fun r => LnewList.getD r.val s0)
      if AlgScalar.lt jumpThresh (sSub scoreOld scoreNew) then LnewList
      else
        let maxStep := sMin smoothGate (sMul (sMul (sQ 1 2) kn.speedBound) kn.ermRoundDur)
        let LstepList : List K := (List.finRange R).map fun r =>
          let lnew := LnewList.getD r.val s0
          let lold := LoldList.getD r.val s0
          let d := sSub lnew lold
          if AlgScalar.lt maxStep (AlgScalar.abs d) then
            if AlgScalar.le s0 d then
              gridPoint gN kn.maxLat (gridFloorIdx gN kn.maxLat (sAdd lold maxStep))
            else
              gridPoint gN kn.maxLat (min gN (gridBucket gN kn.maxLat (sSub lold maxStep)))
          else lnew
        let scoreStep := evalBayesErmScoreList cfg p probList tgtLat LstepList
        if AlgScalar.le scoreStep scoreOld then LstepList else LoldList

/-- Materialize each vector once per candidate. The score closure uses
the previously computed table for every cap and every anchor. -/
def refineLevelsList [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K) (renewal : K)
    (probList : List (List K)) (tgtLat : K) (prev : List (Fin R × K))
    (best base : List K) : List K × K :=
  let trial := refineLevels cfg p renewal prev (fun r => best.getD r.val s0) (fun r => base.getD r.val s0)
    (fun lv => evalBayesErmScoreList cfg p probList tgtLat ((List.finRange R).map lv))
  ((List.finRange R).map trial.1, trial.2)

def chooseLevelsHystRawList [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K)
    (edges : List (H × AlgEdgeEst K)) (tgtLat : K)
    (winStats : Fin R → AlgSpeakerStats K) (prevLevels : List (Fin R × K)) : List K :=
  let rows := (List.finRange R).map fun r => speakerMissFactor cfg p edges tgtLat r (winStats r)
  let best := chooseBayesErmList cfg p rows tgtLat
  let base := chooseLevelsHystBaseList cfg p rows tgtLat prevLevels best
  (refineLevelsList cfg p (probeRenewal cfg p edges) rows tgtLat prevLevels best base).1

/-- Memoized list-returning implementation of `chooseLevelsHyst`: computes `probList`, `LnewList`,
`LoldList`, and `LstepList` once per call, provably identical to `chooseLevelsHyst`. -/
def chooseLevelsHystList [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K)
    (edges : List (H × AlgEdgeEst K)) (tgtLat : K)
    (winStats : Fin R → AlgSpeakerStats K) (prevLevels : List (Fin R × K)) : List K :=
  let LrawList := chooseLevelsHystRawList cfg p edges tgtLat winStats prevLevels
  if prevLevels.isEmpty || allowDownwardJump cfg p then LrawList
  else
    (List.finRange R).map fun r => sMax (LrawList.getD r.val s0) (drainFloor p prevLevels r)

theorem finRange_map_getD {R : Nat} {α : Type} (f : Fin R → α) (d : α) (r : Fin R) :
    ((List.finRange R).map f).getD r.val d = f r := by
  have hlen : r.val < ((List.finRange R).map f).length := by simp
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some,
    List.getElem_map, List.getElem_finRange]
  rfl

omit prior in
theorem chooseBayesErmList_eq [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K)
    (rows : Fin R → List K) (tgt : K) :
    chooseBayesErmList cfg p ((List.finRange R).map rows) tgt =
      (List.finRange R).map (chooseTableLevels cfg p rows tgt) := by
  unfold chooseBayesErmList
  simp only [finRange_map_getD]

theorem chooseBayesErmList_getD_eq [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K)
    (edges : List (H × AlgEdgeEst K)) (tgtLat : K)
    (winStats : Fin R → AlgSpeakerStats K) (r : Fin R) :
    (chooseBayesErmList cfg p
      ((List.finRange R).map fun r' => speakerMissFactor cfg p edges tgtLat r' (winStats r'))
      tgtLat).getD r.val s0
      = chooseBayesErm cfg p edges tgtLat winStats r := by
  rw [chooseBayesErmList_eq, finRange_map_getD]
  rfl

omit prior in
theorem evalBayesErmScoreList_eq [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K)
    (probTab : Fin R → List K) (tgtLat : K) (lv : Fin R → K) :
    evalBayesErmScoreList cfg p ((List.finRange R).map probTab) tgtLat
        ((List.finRange R).map lv)
      = evalBayesErmScore cfg p probTab tgtLat lv := by
  unfold evalBayesErmScoreList evalBayesErmScore
  have hEval : ∀ Lm : K,
      ((List.finRange R).map fun r =>
          let L := ((List.finRange R).map lv).getD r.val s0
          let jLo := gridFloorIdx (max 1 p.knobs.latGrid) p.knobs.maxLat L
          let dTrk := sSub L tgtLat
          let pMiss := (((List.finRange R).map probTab).getD r.val []).getD jLo s1
          (L, sAdd (sMul p.weights.latency L) (sMul p.weights.tracking (sMul dTrk dTrk)),
            sMul (forecastMissPrice cfg p) pMiss)).foldl
        (fun acc pair =>
          let dSync := sSub pair.1 Lm
          sAdd acc (sAdd (sAdd (sMul p.weights.sync (sMul dSync dSync)) pair.2.1) pair.2.2)) s0
      = (List.finRange R).foldl (fun acc r =>
          let L := lv r
          let jLo := gridFloorIdx (max 1 p.knobs.latGrid) p.knobs.maxLat L
          let dSync := sSub L Lm
          let dTrk := sSub L tgtLat
          let pMiss := (probTab r).getD jLo s1
          let c := sAdd (sAdd (sMul p.weights.sync (sMul dSync dSync))
            (sAdd (sMul p.weights.latency L) (sMul p.weights.tracking (sMul dTrk dTrk))))
            (sMul (forecastMissPrice cfg p) pMiss)
          sAdd acc c) s0 := by
    intro Lm
    rw [List.foldl_map]
    congr 1; funext acc r
    simp only [finRange_map_getD]
  simp only [hEval]

/-- The evaluator uses the very same minimizing cap and forecast credit
as the function form, including exact ties. -/
theorem refineLevelsList_eq [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K) (renewal : K)
    (probTab : Fin R → List K) (tgt : K) (prev : List (Fin R × K)) (best base : Fin R → K) :
    let rs := List.finRange R
    let x := refineLevels cfg p renewal prev best base (evalBayesErmScore cfg p probTab tgt)
    refineLevelsList cfg p renewal (rs.map probTab) tgt prev (rs.map best) (rs.map base) =
      (rs.map x.1, x.2) := by
  dsimp only [refineLevelsList]
  simp only [finRange_map_getD, evalBayesErmScoreList_eq]

theorem chooseLevelsHystRawList_getD_eq [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K)
    (edges : List (H × AlgEdgeEst K)) (tgtLat : K)
    (winStats : Fin R → AlgSpeakerStats K) (prevLevels : List (Fin R × K)) (r : Fin R) :
    (chooseLevelsHystRawList cfg p edges tgtLat winStats prevLevels).getD r.val s0
      = chooseLevelsHystRaw cfg p edges tgtLat winStats prevLevels r := by
  unfold chooseLevelsHystRawList chooseLevelsHystRaw
  have hNewList :
      chooseBayesErmList cfg p
        ((List.finRange R).map fun q => speakerMissFactor cfg p edges tgtLat q (winStats q))
        tgtLat
      = (List.finRange R).map (chooseBayesErm cfg p edges tgtLat winStats) := by
    exact chooseBayesErmList_eq cfg p _ tgtLat
  have hbase :
      chooseLevelsHystBaseList cfg p
        ((List.finRange R).map fun r => speakerMissFactor cfg p edges tgtLat r (winStats r))
        tgtLat prevLevels ((List.finRange R).map (chooseBayesErm cfg p edges tgtLat winStats))
      = (List.finRange R).map (chooseLevelsHystBase cfg p edges tgtLat winStats prevLevels) := by
    unfold chooseLevelsHystBaseList chooseLevelsHystBase
    dsimp only
    simp only [finRange_map_getD, evalBayesErmScoreList_eq]
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · split <;> rfl
  dsimp only
  simp only [hNewList, hbase, refineLevelsList_eq, finRange_map_getD]

theorem chooseLevelsHystList_getD_eq [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K)
    (edges : List (H × AlgEdgeEst K)) (tgtLat : K)
    (winStats : Fin R → AlgSpeakerStats K) (prevLevels : List (Fin R × K)) (r : Fin R) :
    (chooseLevelsHystList cfg p edges tgtLat winStats prevLevels).getD r.val s0
      = chooseLevelsHyst cfg p edges tgtLat winStats prevLevels r := by
  unfold chooseLevelsHystList chooseLevelsHyst
  dsimp only
  split
  · exact chooseLevelsHystRawList_getD_eq cfg p edges tgtLat winStats prevLevels r
  · rw [finRange_map_getD]
    rw [chooseLevelsHystRawList_getD_eq]

/-! ### Component 4: Speed-bounded LQR playout regulator with synced-clock hard deadline -/

/-- After a gap, the target itself is useful as a second attempt only
if it exceeds the speed-limited position. Otherwise back off by at most
the priced lag. Both attempts must pass the same playout guard. -/
def resumeFallback (lag : Nat) (lo hi target : K) : K :=
  let earlier := sSub target (AlgScalar.ofNat lag)
  sMax lo (sMax s0 (if AlgScalar.lt hi target then target else earlier))

/-- Project the Riccati change onto the allowed change in pace and
then onto the speed interval. The extra limit uses the fraction g of
the entire speed range per sample, including across target revisions.
At zero roughness price g = 1 and this extra limit is inactive. -/
def regulatedPace (u g v error : K) : K :=
  let ge := sDiv (sMul g g) (sSub (sQ 2 1) g)
  let change := sSub (sMul ge error) (sMul g v)
  let radius := sMul g (sAdd u u)
  let limited := sMax (sNeg radius) (sMin radius change)
  sMax (sNeg u) (sMin u (sAdd v limited))

/-- Longest prefix strictly cheaper to mute than to interrupt, limited to
the slots *after* k in this hardware callback. The final price comparison
below also checks the strict inequality after scalar rounding. -/
def restartHorizon (m d : K) (block k : Nat) : Nat :=
  let left := block - (k % block + 1)
  if AlgScalar.lt s0 m then
    min left (ceilSlots (sMin (AlgScalar.ofNat block) (sDiv d m)) - 1)
  else left

/-- Possible first absent frame. Check absence separately, so correctness
does not require sorted, disjoint or maximally coalesced intervals. -/
def heldEdge (held : List (Nat × Nat)) (base : Nat) : Nat :=
  match held.find? (fun iv => decide (iv.1 ≤ base ∧ base < iv.2)) with
  | some iv => iv.2
  | none => base

/-- A missing frame is a barrier while the callback owns the cache.
Even at minimum speed the run would hit that barrier before earning
the cost of one break. Exact contact with the open window is safe. -/
def shortEntry (u m d : K) (lookahead block k : Nat) (held : List (Nat × Nat)) (x : K) : Bool :=
  let n := restartHorizon m d block k
  let edge := heldEdge held (AlgScalar.floorNat x)
  let y := sAdd x (sMul (AlgScalar.ofNat n) (sSub s1 u))
  decide (0 < lookahead ∧ 0 < n) &&
    AlgScalar.lt (sMul (AlgScalar.ofNat n) m) d &&
    !frameHeld held edge && AlgScalar.le x (AlgScalar.ofNat edge) &&
    AlgScalar.lt (AlgScalar.ofNat edge) (sAdd y (AlgScalar.ofNat lookahead))

/-- When a run started on this cache has already failed, compare the
cost of waiting for refresh with the regret on a one-sample restart.
A run carried across the callback boundary can still recover once. -/
def waitForRefresh (m d : K) (block k : Nat) (last : Option (PlayMemory K)) : Bool :=
  last.any fun q =>
    decide (k - k % block ≤ q.2.2.2) &&
    AlgScalar.le (sMul (AlgScalar.ofNat (block - k % block + 1)) m) d

/-- Apply the service decision to each restart candidate independently.
Continuing an existing run does not incur another interruption. -/
def entryGuard (u m d : K) (lookahead block : Nat) (held : List (Nat × Nat))
    (guard : K → Bool) (k : Nat) (last : Option (PlayMemory K)) (x : K) : Bool :=
  guard x && (last.any (fun q => k == q.1 + 1) || !AlgScalar.lt m d ||
    (!waitForRefresh m d block k last && !shortEntry u m d lookahead block k held x))

/-- A continuous step follows the speed-bounded regulator. After a gap
try the target clipped to the interval from the minimum monotone restart
to the speed ceiling across the gap, then try the alternate position. -/
def playSampleStep (u : K) (ctrl : Playout K) (guard : K → Bool) (target : K)
    (last : Option (PlayMemory K)) (k : Nat) : Option (PlayMemory K) × Option K :=
  match last with
  | some (kLast, xLast, v, first) =>
      if k == kLast + 1 then
        let pred := sAdd xLast s1
        let cand := sAdd pred (regulatedPace u ctrl.gain v (sSub target pred))
        if guard cand then (some (k, cand, sSub cand pred, first), some cand)
        else (last, none)
      else
        let gapF := AlgScalar.ofNat (k - kLast)
        let minMono := sAdd xLast (sAdd s1 u)
        let lockHi := sAdd xLast (sMul gapF (sAdd s1 u))
        let lockCand := sMax minMono (sMin lockHi target)
        if guard lockCand then (some (k, lockCand, s0, k), some lockCand)
        else
          let fresh := resumeFallback ctrl.lagFrames minMono lockHi target
          if guard fresh then (some (k, fresh, s0, k), some fresh)
          else (last, none)
  | none =>
      if AlgScalar.lt target s0 then (none, none)
      else if guard target then (some (k, target, s0, k), some target)
      else (none, none)

/-! ### Component 5: Event handlers & deterministic 6-lane budget gating -/

def AlgState.init (_latGrid : Nat) : AlgState H R K where
  log := []
  ticking := false
  peerSync := []
  edges := []
  sync := none
  syncRxTime := s0
  capRing := []
  capCount := 0
  capOrigin := s0
  hasCapOrigin := false
  lastTarget := s0
  outRing := []
  outCount := []
  outOrigin := []
  cache := []
  lastRetx := []
  held := []
  capRef := none
  pongFence := none
  rxMax := none
  missing := []
  epochId := 0
  epochCap := 0
  curRoundStats := []
  roundHist := []
  prevLevels := []
  levels := []
  switchFrame := 0
  lastPlayed := []
  pend := []
  fecPar := []
  dstNacks := []

/-- Minimum frame spacing between consecutive coordinated level switches (derived purely from
`maxLat`, `lqrClampDur`, `capBufDur`, `rate`, and `capBlock`; zero magic constants). -/
def levelSwitchCooldown (cfg : AlgConfig H R K) (kn : TightKnobs K) : Nat :=
  AlgScalar.floorNat (sMul (sAdd (sAdd kn.maxLat kn.lqrClampDur) cfg.capBufDur) cfg.rate)
    + 2 * cfg.capBlock + 1

/-- The offset interval uses half the observed round trip plus
extrapolation since the probe. Both the sender and the paired price
comparison use this same radius. -/
@[inline] def edgeRadius (p : DerivedParams K) (e : AlgEdgeEst K) (now : K) : K :=
  let move := sMul (clampSymK p.syncSlopeCap e.slope) (sSub now e.refTime)
  sAdd (sMul (sQ 1 2) e.minRtt) (AlgScalar.abs move)

/-- Build `AlgSyncInfo` for remote destination `dst` at current sender reading `now`. -/
def syncInfoFor [DecidableEq H] (p : DerivedParams K) (st : AlgState H R K)
    (dst : H) (now : K) : AlgSyncInfo R K :=
  let prevLvls := if st.prevLevels.isEmpty then []
    else (List.finRange R).map fun r => (r, assocGet st.prevLevels r s0)
  let lvls := if st.levels.isEmpty then []
    else (List.finRange R).map fun r => (r, assocGet st.levels r s0)
  match lookupEdge st.edges dst with
  | some e =>
      let age := sSub now e.refTime
      let sl := clampSymK p.syncSlopeCap e.slope
      let movement := sMul sl age
      let radius := edgeRadius p e now
      let budget := offerBudget p (soleOffer R p st.edges dst)
      let fresh := AlgScalar.le age p.fenceAge && AlgScalar.le radius budget
      let offNow := sAdd e.off movement
      ⟨offNow, sl, now, prevLvls, lvls, st.switchFrame, st.epochId, fresh && !st.levels.isEmpty⟩
  | none =>
      ⟨s0, s0, now, prevLvls, lvls, st.switchFrame, st.epochId, false⟩

/-- Send distinct repairs of the preceding group in its earliest available
slots. Using the residue as the symbol index prevents repeats when feedback
changes the quota mid-group. -/
def pacedParitySlot (k effPar b : Nat) : Option Nat :=
  if 1 ≤ b / k ∧ b % k < effPar then some (b % k) else none

/-- One pass over the sorted, deduplicated negative acknowledgement.
Count missing symbols in each coding group separately. -/
def groupDemandStep (k : Nat) (a : Nat × Nat × Nat) (b : Nat) : Nat × Nat × Nat :=
  let g := b / k
  let run := if g == a.1 then a.2.1 + 1 else 1
  (g,run,max a.2.2 run)

def groupDemand (k : Nat) (missing : List Nat) : Nat :=
  (missing.foldl (groupDemandStep k) (0,0,0)).2.2

/-- Repeated reports can activate the response, but only simultaneous
gaps within a group justify additional repair symbols. -/
def feedbackParity (p : DerivedParams K) (nacks : Nat) (missing : List Nat) : Nat :=
  let demand := groupDemand p.fecK missing
  min p.fecParities (if max 1 p.knobs.fecHighNacks ≤ nacks then demand else min 1 demand)

/-- Decay after a quiet round. Frequent feedback preserves the measured
quota, so repeating the same gap cannot inflate it at a round boundary. -/
def nextRoundParity (p : DerivedParams K) (nacks current blocks : Nat) : Nat :=
  if nacks == 0 then current - 1
  else if nacks * max 1 p.knobs.fecLowNackInv ≤ blocks then min p.fecParities 1
  else current

/-- Helper: compute hysteresis-stabilized Empirical-Bayes + ERM levels as a flat list
(memoized per speaker, provably identical to `(List.finRange R).map fun r => (r, chooseLevelsHyst ... r)`). -/
def computeLevelList [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K)
    (edges : List (H × AlgEdgeEst K)) (tgtLat : K)
    (rounds : List (List (Fin R × AlgSpeakerStats K)))
    (prevLevels : List (Fin R × K)) : List (Fin R × K) :=
  let emptyS := AlgSpeakerStats.empty p.knobs.latGrid
  let winList : List (AlgSpeakerStats K) := (List.finRange R).map fun r =>
    sumWindowStats p.knobs.latGrid (rounds.map fun rnd => assocGet rnd r emptyS)
  let res := chooseLevelsHystList cfg p edges tgtLat
    (fun r => winList.getD r.val emptyS) prevLevels
  (List.finRange R).map fun r => (r, res.getD r.val s0)

theorem computeLevelList_eq_chooseLevelsHyst [DecidableEq H] (cfg : AlgConfig H R K)
    (p : DerivedParams K) (edges : List (H × AlgEdgeEst K)) (tgtLat : K)
    (rounds : List (List (Fin R × AlgSpeakerStats K)))
    (prevLevels : List (Fin R × K)) :
    computeLevelList cfg p edges tgtLat rounds prevLevels
      = (List.finRange R).map fun r =>
          (r, chooseLevelsHyst cfg p edges tgtLat
            (fun r' => sumWindowStats p.knobs.latGrid
              (rounds.map fun rnd => assocGet rnd r' (AlgSpeakerStats.empty p.knobs.latGrid)))
            prevLevels r) := by
  unfold computeLevelList
  dsimp only
  congr 1; funext r
  congr 1
  rw [chooseLevelsHystList_getD_eq]
  congr 1; funext r'
  exact finRange_map_getD _ _ r'

/-- Revisit the initial delay only when its price allows for a
discounted refill. Reserve one round of possible speed correction.
Use the open feedback history at the first handover outside cooldown
and leave space for the next regular decision. -/
def firstReview (cfg : AlgConfig H R K) (p : DerivedParams K)
    (st : AlgState H R K) : Bool :=
  let cool := levelSwitchCooldown cfg p.knobs
  let b := st.capCount
  AlgScalar.lt s0 (discountRoom p) && st.epochCap == 0 && !st.curRoundStats.isEmpty &&
    decide ((b - 1) * cfg.capBlock < cool ∧ cool ≤ b * cfg.capBlock) &&
    AlgScalar.le (sMul (AlgScalar.ofNat (b + b)) cfg.blockDur) p.knobs.ermRoundDur

/-- Give slow links time to answer before committing the common delay.
A missing response cannot defer the decision past the first handover at
the smaller of the reply allowance and the maximum playout delay. -/
def handoverDecision [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K)
    (st : AlgState H R K) (target : K) : Bool :=
  let known := speakerEdgesKnown cfg st.edges
  if st.levels.isEmpty then
    known || AlgScalar.le (sMin p.knobs.maxReplyLag p.knobs.maxLat)
      (sMul (AlgScalar.ofNat st.capCount) cfg.blockDur)
  else
    known && (firstReview cfg p st || AlgScalar.lt (gridPoint p.knobs.latGrid p.knobs.maxLat 1)
      (AlgScalar.abs (sSub target st.lastTarget)))

/-- Keep pre-capture replies as clock evidence. The first handover can price
the initial schedule with the block's target before sending its audio.
Committing on a reply any earlier would start the cooldown with the
initial state's placeholder target. Once the schedule exists, a single
review of the delivery reports replaces per-peer revisions. Clock
estimates and immediate synchronization replies still update. -/
def probeDecision [DecidableEq H] (cfg : AlgConfig H R K)
    (capCount : Nat) (levels : List (Fin R × K)) (edges : List (H × AlgEdgeEst K))
    (wasKnown : Bool) : Bool :=
  !wasKnown && (decide (0 < capCount) && (levels.isEmpty && speakerEdgesKnown cfg edges))

/-- Coordinated frame-boundary level update at the sender: sets `prevLevels := st.levels`,
`levels := newLevels`, and `switchFrame := st.capCount * cfg.capBlock` (respecting
`levelSwitchCooldown` so no active frame ever spans two level switches). -/
def updateSenderLevels [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K)
    (st : AlgState H R K) (edges : List (H × AlgEdgeEst K)) (tgtLat : K)
    (rounds : List (List (Fin R × AlgSpeakerStats K))) :
    List (Fin R × K) × List (Fin R × K) × Nat :=
  let swCool := levelSwitchCooldown cfg p.knobs
  let nextFrame := st.capCount * cfg.capBlock
  if st.levels.isEmpty then
    let lv := computeLevelList cfg p edges tgtLat rounds st.levels
    (lv, lv, 0)
  else if st.switchFrame + swCool ≤ nextFrame then
    let lv := computeLevelList cfg p edges tgtLat rounds st.levels
    (st.levels, lv, nextFrame)
  else
    (st.prevLevels, st.levels, st.switchFrame)

/-- Count the slots the outbound gate still has for this destination.
At the left endpoint the previous send has left the sliding window. -/
def repairSlots (cfg : AlgConfig H R K) (p : DerivedParams K) (now : K)
    (log : List (K × Nat)) : Nat :=
  let recent := log.filter fun x => AlgScalar.lt (sSub now physRateBoundK) x.1
  let used := recent.foldl (fun n x => n + x.2) 0
  min (p.retxMsgs - recent.length) ((p.retxFrames - used) / cfg.capBlock)

/-- Use retry capacity for a second systematic packet only if a full
cache burst and the reserve for later paced bursts would still fit.
The packets share the physical path and have distinct ordinals. -/
def spareCopy [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K)
    (st : AlgState H R K) (dst : H) (now : K) : Bool :=
  decide (p.arqReserve + p.cacheCap < repairSlots cfg p now (assocGet st.log (.audioRetx, dst) []))

/-- Capture handover handler (`stepHanded`). -/
def stepHanded [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K) (h : H)
    (st : AlgState H R K) (now : K) (frames : List (Nat × K)) (reported : K) :
    AlgOutcome H R K :=
  let kn := p.knobs
  let b := st.capCount
  let first := (frames.head?.map Prod.fst).getD (b * cfg.capBlock)
  let tgtLat := (frames.head?.map Prod.snd).getD st.lastTarget
  let safeRep0 := safeCapReport cfg kn now reported
  let safeRep := sSub safeRep0
    (sDiv (sSub (AlgScalar.ofNat first) (AlgScalar.ofNat (b * cfg.capBlock))) cfg.rate)
  let (ring1, orig1) := updateDevOrigin p.devWin cfg.blockDur b safeRep st.capRing
  let rawCapRead := sAdd orig1 (sDiv (AlgScalar.ofNat first) cfg.rate)
  let capRead := sMax (sSub now (sMul (AlgScalar.ofNat 2) cfg.capBufDur)) (sMin now rawCapRead)
  let lost := frames.isEmpty
  let cache1 := if lost then st.cache
    else pushBounded p.cacheCap (b, first, capRead, tgtLat) st.cache
  let considerLevels := handoverDecision cfg p st tgtLat
  let (prevLevels1, levels1, switchFrame1) := if h = cfg.sender && considerLevels then
      updateSenderLevels cfg p st st.edges tgtLat (st.curRoundStats :: st.roundHist)
    else (st.prevLevels, st.levels, st.switchFrame)
  let stTmp := { st with prevLevels := prevLevels1, levels := levels1
                         switchFrame := switchFrame1, lastTarget := tgtLat }
  let k := p.fecK
  let audio := cfg.remotes.flatMap fun dst =>
    if lost then []
    else
      let info := syncInfoFor p stTmp dst now
      let sys := (dst, AlgMsg.audio b first capRead tgtLat true info, b / k, b % k)
      let effPar := min p.fecParities (assocGet st.fecPar dst 0)
      let par := match pacedParitySlot k effPar b with
        | some j =>
            let prevG := b / k - 1
            let ok := (List.range k).all fun m =>
              st.cache.any fun e => e.1 == prevG * k + m
            if ok then [(dst, AlgMsg.audio b first capRead tgtLat true info, prevG, k + j)]
            else []
        | none => []
      let copy := if spareCopy cfg p st dst now then
          [(dst, AlgMsg.audio b first capRead tgtLat false info, b / k, b % k)]
        else []
      sys :: (par ++ copy)
  let emptyS := AlgSpeakerStats.empty kn.latGrid
  let stats1 := (cfg.speakersOn h).foldl (fun acc r =>
    let rawD := sAdd (sAdd (sAdd (sSub now capRead) (cfg.speakerLead r)) (cfg.outBlockDur r))
      (sAdd (sDiv (AlgScalar.ofNat p.lookahead) cfg.rate) kn.delayPad)
    let cur := assocGet acc r emptyS
    assocSet acc r (if lost then recordLost cur else recordArrival kn cur b rawD))
    st.curRoundStats
  ⟨{ stTmp with
      capRing := ring1, capCount := b + 1, capOrigin := orig1, hasCapOrigin := true
      cache := cache1, held := addHeldFrames cfg.capBlock p.cacheCap st.held (frames.map Prod.fst)
      capRef := if lost then st.capRef else some (first, capRead, tgtLat)
      curRoundStats := stats1 }, [], audio, []⟩

/-- Estimated playback delay using the current capture reference.
The rate reciprocal and synchronized output time are shared across candidates. -/
@[inline] abbrev positionDelay (syncedOut ref stamp invRate x : K) : K :=
  sSub syncedOut (sAdd stamp (sMul (sSub x ref) invRate))

/-- Check synchronization before the block and enforce both latency
checks on every candidate sample, including restarts. -/
def stepAsked [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K) (h : H)
    (st : AlgState H R K) (now : K) (r : Fin R) (outputs : List Nat) (reported : K) :
    AlgOutcome H R K :=
  let kn := p.knobs
  let b := assocGet st.outCount r 0
  let first := outputs.head?.getD 0
  let outD := cfg.outBlockDur r
  let safeRep0 := safeOutReport cfg kn r now reported
  let safeRep := sSub safeRep0
    (sDiv (sSub (AlgScalar.ofNat first) (AlgScalar.ofNat (b * cfg.outBlock r))) cfg.rate)
  let (ring1, orig1) := updateDevOrigin p.devWin outD b safeRep (assocGet st.outRing r [])
  let fresh := syncIsFresh cfg kn h st now
  let fenceOk :=
    if h = cfg.sender then true
    else match st.pongFence, st.capRef, st.sync with
      | some (_, t3, t4), some (_, refRead, _), some info =>
          AlgScalar.le t4 now
            && AlgScalar.le (sSub now t4) p.fenceAge
            && AlgScalar.le (sSub t3 refRead) (sAdd kn.maxLat kn.syncWin)
            && AlgScalar.le (sSub t3 info.refTime) p.fenceAge
            && AlgScalar.le (sSub info.refTime t3) p.fenceAge
      | _, _, _ => false
  let initLast := assocGet st.lastPlayed r none
  let (last1, playsRev) :=
    if !fresh || !fenceOk then (initLast, [])
    else match st.capRef with
      | none => (initLast, [])
      | some (ref, refRead, _) =>
          let lvlOld := sMax s0 (sMin (assocGet st.prevLevels r s0) kn.maxLat)
          let lvlNew := sMax s0 (sMin (assocGet st.levels r s0) kn.maxLat)
          let swF := AlgScalar.ofNat st.switchFrame
          let swCoolF := AlgScalar.ofNat (levelSwitchCooldown cfg kn)
          let refF := AlgScalar.ofNat ref
          let invRate := sDiv s1 cfg.rate
          let maxLatGuard := sAdd kn.maxLat kn.lqrClampDur
          -- Hoist linear `syncedOut(k) = syncBase + syncSlope * (k / rate)` outside sample loop
          let (syncBase, syncSlope) :=
            if h = cfg.sender then (orig1, s1)
            else match st.sync with
              | none => (orig1, s1)
              | some info =>
                  let s := clampSkewK info.slope
                  let inv1s := sDiv s1 (sAdd s1 s)
                  let base := sAdd info.refTime
                    (sMul inv1s (sSub (sSub orig1 info.off) info.refTime))
                  (base, inv1s)
          outputs.foldl (fun (acc : Option (PlayMemory K) × List (Nat × K)) k =>
            let syncedOut := sAdd syncBase (sMul syncSlope (sMul (AlgScalar.ofNat k) invRate))
            let guard (x : K) : Bool :=
              candPlayableK p.lookahead st.held x &&
              let latX := positionDelay syncedOut refF refRead invRate x
              let lvlX := if AlgScalar.lt x swF then lvlOld else lvlNew
              AlgScalar.le s0 latX && AlgScalar.le latX maxLatGuard
                && AlgScalar.le (AlgScalar.abs (sSub latX lvlX))
                  (sMul kn.lqrGateFrac p.syncErrGate)
                && AlgScalar.le (AlgScalar.abs (sSub refF x))
                  (sMul (sAdd maxLatGuard cfg.capBufDur) cfg.rate)
                && AlgScalar.le swF (sAdd x swCoolF)
            let tgtOld := sAdd refF (sMul (sSub (sSub syncedOut refRead) lvlOld) cfg.rate)
            let target := if AlgScalar.lt tgtOld swF then tgtOld
              else sAdd refF (sMul (sSub (sSub syncedOut refRead) lvlNew) cfg.rate)
            let (nextLast, played?) :=
              playSampleStep kn.speedBound p.playout
                (entryGuard kn.speedBound p.weights.missed p.weights.discontinuities
                  p.lookahead (cfg.outBlock r) st.held guard k acc.1) target acc.1 k
            match played? with
            | some x => (nextLast, (k, x) :: acc.2)
            | none => (nextLast, acc.2)) (initLast, [])
  ⟨{ st with
      outRing := assocSet st.outRing r ring1
      outCount := assocSet st.outCount r (b + 1)
      outOrigin := assocSet st.outOrigin r orig1
      lastPlayed := assocSet st.lastPlayed r last1 },
    [], [], playsRev.reverse⟩

/-- Fast `O(n)` block extraction from contiguous frame lists. -/
def extractBroughtBlocks (capBlock : Nat) (frames : List Nat) : List Nat :=
  let (rev, _) := frames.foldl (fun (acc : List Nat × Option Nat) n =>
    let b := n / capBlock
    match acc.2 with
    | some prev => if prev == b then acc else (b :: acc.1, some b)
    | none => (b :: acc.1, some b)) ([], none)
  sortDedupNat rev

/-- The only new block IDs to enumerate after an outage are still within grace. -/
def liveBlockRange (grace start top : Nat) : List Nat :=
  let cut := max start (top + 1 - grace)
  List.range' cut (top + 1 - cut)

/-- Return whether new holes opened, the loss count and the outstanding requests.
The stored requests are sorted and below `start`. Newly received block IDs are
deduplicated by `extractBroughtBlocks`, including any carried by parity. Account
for the expired prefix by subtraction, even when the outage spans many rounds. -/
def receiveGaps (grace start top : Nat) (previous brought : List Nat) : Bool × Nat × List Nat :=
  let cut := max start (top + 1 - grace)
  let delivered := (brought.filter fun b => decide (start ≤ b ∧ b < cut)).length
  let skipped := cut - start - delivered
  let pending := previous.filter fun b => !(brought.contains b)
  let expired := (pending.filter fun b => decide (b + grace ≤ top)).length
  let kept := pending.filter fun b => decide (top < b + grace)
  let gap := (liveBlockRange grace start top).filter fun b => !(brought.contains b)
  (decide (0 < skipped) || !gap.isEmpty, expired + skipped, kept ++ gap)

/-- Audio arrival handler. The gap scan is bounded by grace even after a long outage. -/
def receiveAudio [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K) (h : H)
    (st : AlgState H R K) (now : K) (seq first : Nat) (capRead tgtLat : K) (brought : List Nat) :
    AlgState H R K × List (H × AlgMsg H R K) :=
  let kn := p.knobs
  let broughtBlocks := extractBroughtBlocks cfg.capBlock brought
  let start := (st.rxMax.map (· + 1)).getD 0
  let maxBrought := broughtBlocks.foldl max seq
  let top := max maxBrought (st.rxMax.getD maxBrought)
  let newlyArrived := broughtBlocks.filter fun s =>
    start ≤ s || st.missing.contains s
  let gaps := receiveGaps p.grace start top st.missing broughtBlocks
  let spks := cfg.speakersOn h
  let expired := gaps.2.1
  let fresh := syncIsFresh cfg kn h st now
  let emptyS := AlgSpeakerStats.empty kn.latGrid
  let stats1 := if fresh then
      let sArr := newlyArrived.foldl (fun acc s =>
        let capReadS := sSub capRead
          (sMul (sSub (AlgScalar.ofNat seq) (AlgScalar.ofNat s)) cfg.blockDur)
        let netD := sSub (sSub now (offsetFromSender cfg h st now)) capReadS
        spks.foldl (fun acc2 r =>
          let rawD := sAdd (sAdd (sAdd netD (cfg.speakerLead r)) (cfg.outBlockDur r))
            (sAdd (sDiv (AlgScalar.ofNat p.lookahead) cfg.rate) kn.delayPad)
          assocSet acc2 r (recordArrival kn (assocGet acc2 r emptyS) s rawD)) acc)
        st.curRoundStats
      if 0 < expired then
        spks.foldl (fun acc r =>
          assocSet acc r (recordLosses (assocGet acc r emptyS) expired)) sArr
      else sArr
    else st.curRoundStats
  let fenced := match st.pongFence with
    | none => false
    | some (_, t3, t4) =>
        AlgScalar.le (sSub now t4) kn.syncWin
          && AlgScalar.le (sSub t3 capRead) (sAdd kn.maxLat kn.syncWin)
  let updRef := st.rxMax.all (· ≤ seq) && fenced
  let missing1 := gaps.2.2
  let st1 :=
    { st with
      rxMax := some top
      missing := missing1
      curRoundStats := stats1
      capRef := if updRef then some (first, capRead, tgtLat) else st.capRef }
  let nack := if gaps.1 && !missing1.isEmpty then
      [(cfg.sender, AlgMsg.feedback st.epochId missing1
        (spks.map fun r => (r, assocGet stats1 r emptyS)))]
    else []
  (st1, nack)

/-- Spend spare slots on the current backlog. Once the reserve is
reached, serve at most a paced share at a time. The cache and both
remaining wire budgets cap even a single burst. -/
def repairQuota (p : DerivedParams K) (free : Nat) : Nat :=
  min p.cacheCap (min free (max p.arqPaced (free - p.arqReserve)))

/-- Feedback & ARQ retransmission handler at the sender (`receiveFeedback`). -/
def receiveFeedback [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K) (origin : H)
    (st : AlgState H R K) (now : K) (fbEpoch : Nat) (missing : List Nat)
    (stats : List (Fin R × AlgSpeakerStats K)) :
    AlgState H R K × List (H × AlgMsg H R K × Nat × Nat) :=
  let kn := p.knobs
  let emptyS := AlgSpeakerStats.empty kn.latGrid
  let nextStats := if fbEpoch == st.epochId then
      stats.foldl (fun acc x =>
        if (assocGet acc x.1 emptyS).total ≤ x.2.total then assocSet acc x.1 x.2
        else acc) st.curRoundStats
    else st.curRoundStats
  let qAll := sortDedupNat missing
  let newNacks := assocGet st.dstNacks origin 0 + qAll.length
  let nextNacks := if qAll.isEmpty then st.dstNacks else assocSet st.dstNacks origin newNacks
  let nextFec := if qAll.isEmpty then st.fecPar
    else
      let targetPar := feedbackParity p newNacks qAll
      assocSet st.fecPar origin (max (assocGet st.fecPar origin 0) targetPar)
  let st1 := { st with curRoundStats := nextStats, dstNacks := nextNacks, fecPar := nextFec }
  let info := syncInfoFor p st1 origin now
  let k := p.fecK
  let onCooldown (hist : List (Nat × K)) (s : Nat) : Bool :=
    hist.any fun e => e.1 == s && AlgScalar.lt (sSub now e.2) kn.retxCooldown
  let retxLog := assocGet st.log (.audioRetx, origin) []
  -- Only requested bursts start the feedback pacing interval.
  let initRetx := assocGet st.lastRetx origin []
  let paced := initRetx.all fun x => AlgScalar.le kn.retxPace (sSub now x.2)
  let (retxList, retxHist) := if paced then
      let limit := repairQuota p (repairSlots cfg p now retxLog)
      qAll.foldl (fun (acc : List (H × AlgMsg H R K × Nat × Nat) × List (Nat × K)) s =>
        if acc.1.length < limit && !onCooldown acc.2 s then
          match st.cache.find? fun e =>
              e.1 == s && AlgScalar.le (sSub now e.2.2.1) kn.maxLat with
          | some e =>
              (acc.1 ++ [(origin, AlgMsg.audio e.1 e.2.1 e.2.2.1 e.2.2.2 false info,
                e.1 / k, e.1 % k)], pushBounded p.cacheCap (s, now) acc.2)
          | none => acc
        else acc) ([], initRetx)
    else ([], initRetx)
  ({ st1 with lastRetx := assocSet st1.lastRetx origin retxHist }, retxList)

/-- Received-message handler (`stepReceived`). -/
def stepReceived [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K) (h : H)
    (st : AlgState H R K) (now : K) (origin : H) (contents : AlgMsg H R K) (brought : List Nat)
    (stamp : K) : AlgOutcome H R K :=
  let st0 := { st with held := addHeldFrames cfg.capBlock p.cacheCap st.held brought }
  match contents with
  | .ping t1 =>
      let accept := (assocGet st0.pend origin none).all fun x => AlgScalar.lt x.1 t1
      let st1 := if accept then
          { st0 with pend := assocSet st0.pend origin (some (t1, stamp)) }
        else st0
      ⟨st1, [], [], []⟩
  | .pong t1 t2 t3 =>
      let ps0 := assocGet st0.peerSync origin PeerSyncState.empty
      let (ps1, est?) := updatePeerSync p.knobs p.syncSlopeCap now t1 t2 t3 stamp ps0
      let st1 := { st0 with peerSync := assocSet st0.peerSync origin ps1 }
      if h = cfg.sender then
        match est? with
        | some e =>
            let wasKnown := (lookupEdge st1.edges origin).isSome
            let edges1 := setEdgeEst st1.edges origin e
            let (prevLevels1, levels1, switchFrame1) :=
              if probeDecision cfg st1.capCount st1.levels edges1 wasKnown then
                updateSenderLevels cfg p st1 edges1 st1.lastTarget
                  (st1.curRoundStats :: st1.roundHist)
              else (st1.prevLevels, st1.levels, st1.switchFrame)
            let st2 := { st1 with edges := edges1, prevLevels := prevLevels1
                                  levels := levels1, switchFrame := switchFrame1 }
            let syncs := if !wasKnown then
                cfg.remotes.map fun d => (d, AlgMsg.sync (syncInfoFor p st2 d now))
              else [(origin, AlgMsg.sync (syncInfoFor p st2 origin now))]
            ⟨st2, syncs, [], []⟩
        | none => ⟨st1, [], [], []⟩
      else
        let st2 :=
          if origin = cfg.sender
              && AlgScalar.le (sSub now t1) p.pongRttCap then
            { st1 with pongFence := some (t1, t3, now) }
          else st1
        ⟨st2, [], [], []⟩
  | .sync info =>
      ⟨if h = cfg.sender then st0 else applySync p.knobs now st0 info, [], [], []⟩
  | .audio seq first capRead tgtLat _ info =>
      if h = cfg.sender || origin ≠ cfg.sender then ⟨st0, [], [], []⟩
      else
        let stSync := applySync p.knobs now st0 info
        let (st1, nack) := receiveAudio cfg p h stSync now seq first capRead tgtLat brought
        ⟨st1, nack, [], []⟩
  | .feedback fbEpoch missing stats =>
      if h = cfg.sender then
        let (st1, retx) := receiveFeedback cfg p origin st0 now fbEpoch missing stats
        ⟨st1, [], retx, []⟩
      else ⟨st0, [], [], []⟩

/-- Periodic timer handler (`stepTimer`): drives pings, pongs, continuous sync updates, and
sliding-window Empirical-Bayes + ERM level updates every `knobs.ermRoundDur`. -/
def stepTimer [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K) (h : H)
    (st : AlgState H R K) (now : K) : AlgOutcome H R K :=
  let kn := p.knobs
  let pings := (cfg.peers h).map fun d => (d, AlgMsg.ping now)
  let pongs := (cfg.peers h).filterMap fun d =>
    (assocGet st.pend d none).map fun x => (d, AlgMsg.pong x.1 x.2 now)
  if h = cfg.sender then
    let roundBlocks := st.capCount - st.epochCap
    let roundDone := decide (0 < roundBlocks)
      && AlgScalar.le kn.ermRoundDur (sMul (AlgScalar.ofNat roundBlocks) cfg.blockDur)
    let nextHist := if roundDone then
        pushBounded (max 1 kn.ermWindow) st.curRoundStats st.roundHist
      else st.roundHist
    let (nextPrevLevels, nextLevels, nextSwitchFrame) := if roundDone then
        updateSenderLevels cfg p st st.edges st.lastTarget nextHist
      else (st.prevLevels, st.levels, st.switchFrame)
    let nextFec := if roundDone then
        cfg.remotes.map fun d =>
          let nacks := assocGet st.dstNacks d 0
          let curPar := assocGet st.fecPar d 0
          let par1 := nextRoundParity p nacks curPar roundBlocks
          (d, par1)
      else st.fecPar
    let st1 :=
      { st with
        epochId := if roundDone then st.epochId + 1 else st.epochId
        epochCap := if roundDone then st.capCount else st.epochCap
        roundHist := nextHist
        curRoundStats := if roundDone then [] else st.curRoundStats
        prevLevels := nextPrevLevels
        levels := nextLevels
        switchFrame := nextSwitchFrame
        fecPar := nextFec
        dstNacks := if roundDone then [] else st.dstNacks }
    let syncs := cfg.remotes.map fun d => (d, AlgMsg.sync (syncInfoFor p st1 d now))
    ⟨st1, pings ++ syncs ++ pongs, [], []⟩
  else
    let spks := cfg.speakersOn h
    let emptyS := AlgSpeakerStats.empty kn.latGrid
    let hasStats := spks.any fun r => 0 < (assocGet st.curRoundStats r emptyS).total
    let fb := if !hasStats && st.missing.isEmpty then []
      else [(cfg.sender, AlgMsg.feedback st.epochId st.missing
        (spks.map fun r => (r, assocGet st.curRoundStats r emptyS)))]
    ⟨st, pings ++ fb ++ pongs, [], []⟩

/-- Lane assignment for outbound messages. -/
def laneOfMsg : AlgMsg H R K → Option (Nat × Nat) → AlgLane
  | .ping _, _ => .ping
  | .pong _ _ _, _ => .pong
  | .sync _, _ => .sync
  | .feedback _ _ _, _ => .feedback
  | .audio _ _ _ _ true _, _ => .audioFresh
  | .audio _ _ _ _ false _, _ => .audioRetx

def laneBudget (p : DerivedParams K) : AlgLane → Nat × Nat
  | .ping => (p.pingMsgs, 0)
  | .pong => (p.pongMsgs, 0)
  | .sync => (p.syncMsgs, 0)
  | .feedback => (p.fbMsgs, 0)
  | .audioFresh => (p.freshMsgs, p.freshFrames)
  | .audioRetx => (p.retxMsgs, p.retxFrames)

/-- Deterministic per-lane sliding-window budget gate over `physRateBoundK` (flat bounded map). -/
def gateOutbound [DecidableEq H] (p : DerivedParams K) (capBlock : Nat) (now : K)
    (log : List ((AlgLane × H) × List (K × Nat)))
    (cands : List (H × AlgMsg H R K × Option (Nat × Nat))) :
    List ((AlgLane × H) × List (K × Nat)) × List (H × AlgMsg H R K × Option (Nat × Nat)) :=
  let (logEnd, sentRev) := cands.foldl (fun (acc : List ((AlgLane × H) × List (K × Nat)) ×
      List (H × AlgMsg H R K × Option (Nat × Nat))) c =>
    let (dst, msg, sym?) := c
    let ln := laneOfMsg msg sym?
    let (mCap, fCap) := laneBudget p ln
    let fCost := if sym?.isSome then capBlock else 0
    let recent := (assocGet acc.1 (ln, dst) []).filter fun x =>
      AlgScalar.lt (sSub now physRateBoundK) x.1
    let usedF := recent.foldl (fun s x => s + x.2) 0
    if recent.length + 1 ≤ mCap && usedF + fCost ≤ fCap then
      (assocSet acc.1 (ln, dst) (recent ++ [(now, fCost)]), c :: acc.2)
    else acc) (log, [])
  (logEnd, sentRev.reverse)

/-- Arm the first probe within one nominal sample of host activation. Only
timers rearm the loop, always with the full budget-derived spacing. -/
def initialTick (cfg : AlgConfig H R K) (p : DerivedParams K) : K :=
  sMin p.tick (sDiv s1 cfg.rate)

/-- Absolute local reading for a relative timer delay. -/
def nextTickReading (tick now : K) : K :=
  sAdd now tick

/-- **One complete host step (`stepHost`):** enforces sender-only audio symbols, gates every
outbound message through `gateOutbound`, and schedules clock-aligned timers. -/
def stepHost [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K) (h : H)
    (st : AlgState H R K) (e : AlgEvent H R K) :
    AlgState H R K × AlgAction H R K :=
  let o : AlgOutcome H R K :=
    match e.obs with
    | .handed frames reported => stepHanded cfg p h st e.reading frames reported
    | .asked r outputs reported => stepAsked cfg p h st e.reading r outputs reported
    | .received origin contents brought stamp =>
        stepReceived cfg p h st e.reading origin contents brought stamp
    | .timer => stepTimer cfg p h st e.reading
  let audio := if h = cfg.sender then o.audio else []
  let cands := audio.map (fun a => (a.1, a.2.1, some a.2.2))
    ++ o.ctrl.map fun c => (c.1, c.2, none)
  let (log1, gated) := gateOutbound p cfg.capBlock e.reading o.state.log cands
  let isTimer := match e.obs with | .timer => true | _ => false
  let needTick := isTimer || !o.state.ticking
  let delay := if isTimer then p.tick else initialTick cfg p
  ({ o.state with log := log1, ticking := true },
    ⟨gated, if needTick then [nextTickReading delay e.reading] else [], o.plays⟩)

/-- Run a host over its causal observation history `view : List (AlgEvent H R K)`. -/
def runHostStep [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K) (h : H)
    (view : List (AlgEvent H R K)) : AlgState H R K × AlgAction H R K :=
  view.foldl (fun acc e => stepHost cfg p h acc.1 e)
    (AlgState.init p.knobs.latGrid, ⟨[], [], []⟩)

end Core

end Unisono.Solutions.Adaptive.UnifiedAlgKernel
