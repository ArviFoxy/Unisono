/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.CodedTransport
public import Unisono.Spec.Models.StreamingWorld
public import Unisono.Solutions.Optimal.PolynomialBufferOpt
public import Unisono.Solutions.Optimal.LqrPlayout
public import Unisono.Solutions.Optimal.ExactLaplacian
public import Unisono.Solutions.Adaptive.PiecewiseGrid

/-!
# The adaptive streaming algorithm

A computable streaming algorithm over any ordered field `K` (`stepHost`, `runHost`), its coded
solution over `ℝ` (`adaptiveCodedSolution`, `adaptiveCodedSolutionOfTold`), kernel-checked runs
over `ℚ` (`stepHost_rat_smoke`, `cumulative_levels_rat_check`, `fec_arq_batch_rat_check`), and
its structural and algebraic properties.

* **Parameters (`deriveProtocolParams`):** derived solely from the told model (`ToldConfig`),
  lookahead, weights, speed bound `u`, and one timescale `adaptTime`. LQR gains come from
  `deriveLqrGains` (`deriveLqrGains_real_eq`). Per-link budgets split cleanly into six dedicated
  lanes (`ping`, `pong`, `report`, `timerFeedback`, `audioFresh`, `audioRetx`) so probes, timer
  feedback, and fresh coded audio never starve each other (`gateSends`,
  `deriveProtocolParams_lanes`). `freshMsgs` reserves the exact systematic + FEC budget for one
  window plus one full capture buffer, leaving all remaining audio capacity for `.audioRetx`;
  `retxCooldown := min (rateBound / 4) (2 * tick)` scales automatically with the message budget.
  `maxLat = max (8 * targetLatency) 10` is decoupled from `adaptTime`.
* **Clocks:** hosts ping peers on a clock-aligned grid (`nextTimer`). A host does not answer a ping
  when it handles it: it keeps, for each peer, the ping with the greatest reading of the peer, and
  at every timer event it sends each peer a pong for the ping that it keeps. So a burst of old
  pings, released after a stall of a link, cannot use up the budget of the pong lane, and the
  newest ping is answered at the next timer event. `peerEdge` uses recent-window
  one-way minimum selection (`oneWayMinEst`), preserving 1-RTT instant bootstrap
  (`oneWayMinEst_singleton`) while decoupling forward and reverse jitter (4-exponential minimum per
  direction instead of 8-exponential joint RTT), eliminating directional bias under asymmetric
  jitter, and rejecting pauses and storms. A host reports its estimate of a link to another host
  with its own clock reading; the sender moves that reading to its own clock with its own
  estimate of the reporter's offset, and keeps the newest estimate of each pair.
  `blueSolve` weights links by exact told split precision
  `(2 * pairShape + 1) * measuredEdgeWeight` and solves the grounded Laplacian via
  `ExactLaplacian.exactGraphBlue`.
* **Devices:** pause-gated median of report residuals (`gateTol`, `deviceOrigin`, `deviceOrigin?`),
  holding the last valid origin on empty pause-gate windows.
* **Transport:** systematic `(fecK + fecParities, fecK)` MDS-FEC (`fecK = 4`,
  `fecParities ∈ {0, 1, 2}` from audio headroom), dedicated fresh vs retransmission audio lanes,
  timer-only sender-paced urgency-ordered batch ARQ (`3 * tick / 4` burst pacing on `.audioRetx`,
  per-block `retxCooldown`, deterministic room `arqBatchCap`, `effGrace = cacheCap - 1`), and full
  crediting of direct, FEC-decoded, and ARQ-recovered blocks.
* **Levels (cumulative minimisation):** `SpeakerStats` separates three-segment piecewise-grid
  (`latencyGrid = piecewiseGrid`, `gridSteps = 120`) recovered counts (with conservative
  `+ estDelayPad` padding) from `unrecovered` blocks without `maxLat` censoring
  (`empMissRate_unrecovered_invariant`). The statistics do not depend on the levels, and are
  never discarded: receivers report cumulative counts, of which the sender keeps the newest.
  The sender chooses levels at the end of each round, where round `e` ends once the blocks
  captured since it began last `(e + 1) * adaptTime` at the nominal rate: the exact minimiser
  over the grid of the cost of holding the levels for all
  blocks captured so far plus the weight of the recorded blocks late at them (`chooseCumLevels`,
  `chooseEpochLevels_eq_coupledGridOpt`).
* **Playout:** targets the frame captured `level` seconds earlier in the sender's clock via
  `LqrPlayout.playStep` whenever the clock is ready, surrounding frames are held, and age holds.
-/

@[expose] public section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Solutions.Optimal.V2
open Unisono.Solutions.Optimal.ExactLaplacian

/-! ## Piecewise latency grid and non-censoring cumulative delay statistics -/

/-- Number of intervals on the 3-segment piecewise grid (`120`, matching `PiecewiseGrid`). -/
def gridSteps : ℕ := piecewiseGridSteps

/-- **Three-segment piecewise latency grid (`latencyGrid`):** matches `PiecewiseGrid.piecewiseGrid`
with `5 ms` steps on `[0, 200 ms]`, `25 ms` on `[200 ms, 1.2 s]`, and `220 ms` on `[1.2 s, 10 s]`
at `maxLat = 10 s` (hitting `50 ms` target latency exactly at `j = 10`). -/
def latencyGrid {K : Type} [Field K] [LinearOrder K] (maxLat : K) (j : Fin (gridSteps + 1)) : K :=
  piecewiseGrid maxLat j

/-- Largest grid index `j` with `latencyGrid maxLat j ≤ x` (`0` if `x < 0`). -/
def floorGridIdx {K : Type} [Field K] [LinearOrder K] (maxLat x : K) : Fin (gridSteps + 1) :=
  (List.finRange (gridSteps + 1)).foldl
    (fun acc j => if latencyGrid maxLat j ≤ x then j else acc) 0

/-- Append `x` and keep the newest `cap` entries. -/
def pushBounded {α : Type} (cap : ℕ) (x : α) (l : List α) : List α :=
  (l ++ [x]).drop (l.length + 1 - cap)

/-- Insert `n : ℕ` into an ascending list of natural numbers. -/
def insertSortedNat (n : ℕ) : List ℕ → List ℕ
  | [] => [n]
  | a :: l => if n ≤ a then n :: a :: l else a :: insertSortedNat n l

/-- Sort a list of natural numbers in ascending (earliest-first) order. -/
def sortNat : List ℕ → List ℕ
  | [] => []
  | a :: l => insertSortedNat a (sortNat l)

/-- Smallest grid index `j` with `d ≤ latencyGrid maxLat j`, or `none` if `maxLat < d`. -/
def bucketIdx {K : Type} [Field K] [LinearOrder K] (maxLat d : K) : Option (Fin (gridSteps + 1)) :=
  (List.finRange (gridSteps + 1)).find? fun j => decide (d ≤ latencyGrid maxLat j)

/-- Strict suffix sums of a list of natural numbers: entry `j` equals `∑_{k > j} l[k]`. -/
def suffixStrictSums (l : List ℕ) : List ℕ :=
  (l.foldr (fun c (acc : ℕ × List ℕ) => (acc.1 + c, acc.1 :: acc.2)) (0, [])).2

/-- Per-epoch speaker delay statistics without `maxLat` censoring: recovered blocks with
`d_eff ≤ maxLat` are bucketed into `counts`, while timed-out / unrecovered blocks and blocks with
`d_eff > maxLat` increment `unrecovered`. Both `unrecovered` and strictly-higher buckets count as
late at every grid point `j`, so outages shift all grid costs by the same constant. -/
structure SpeakerStats where
  /-- Bucket counts of recovered blocks with `d_eff ≤ maxLat` (length `gridSteps + 1`). -/
  counts : List ℕ
  /-- Count of unrecovered / timed-out blocks and recovered blocks with `d_eff > maxLat`. -/
  unrecovered : ℕ
  /-- Total blocks recorded in this epoch (`unrecovered + counts.sum`). -/
  total : ℕ
  deriving DecidableEq

/-- Empty delay statistics for a fresh epoch. -/
def SpeakerStats.empty : SpeakerStats :=
  ⟨List.replicate (gridSteps + 1) 0, 0, 0⟩

/-- Bucket count at grid index `j : Fin (gridSteps + 1)`. -/
def SpeakerStats.countAt (s : SpeakerStats) (j : Fin (gridSteps + 1)) : ℕ :=
  s.counts.getD j.val 0

/-- Count of recovered blocks in buckets strictly above grid index `j`. -/
def SpeakerStats.recoveredAbove (s : SpeakerStats) (j : Fin (gridSteps + 1)) : ℕ :=
  ∑ k : Fin (gridSteps + 1), if j < k then s.countAt k else 0

/-- Total late blocks at grid index `j`: **both** `unrecovered` and all recovered blocks strictly
above `latencyGrid maxLat j`. -/
def SpeakerStats.lateCount (s : SpeakerStats) (j : Fin (gridSteps + 1)) : ℕ :=
  s.unrecovered + s.recoveredAbove j

/-- Empirical miss rate at grid index `j`: `lateCount j / total` (or `0` when `total = 0`). -/
def SpeakerStats.empMissRate {K : Type} [Field K] (s : SpeakerStats)
    (j : Fin (gridSteps + 1)) : K :=
  if s.total = 0 then 0 else (s.lateCount j : K) / (s.total : K)

/-- Record a recovered block with effective playout-deadline delay `d`. Blocks with `d ≤ maxLat`
enter their covering grid bucket; blocks with `maxLat < d` count as `unrecovered`. -/
def SpeakerStats.recordRecovered {K : Type} [Field K] [LinearOrder K] (maxLat : K)
    (s : SpeakerStats) (d : K) : SpeakerStats :=
  match bucketIdx maxLat d with
  | some j =>
      { s with
        counts := s.counts.set j.val (s.counts.getD j.val 0 + 1)
        total := s.total + 1 }
  | none =>
      { s with
        unrecovered := s.unrecovered + 1
        total := s.total + 1 }

/-- Record an unrecovered / timed-out block (never censored onto `maxLat`). -/
def SpeakerStats.recordUnrecovered (s : SpeakerStats) : SpeakerStats :=
  { s with unrecovered := s.unrecovered + 1, total := s.total + 1 }

/-! ## Messages, events and actions -/

/-- A host's estimate of the clock of a peer: offset `off` of the peer's clock from the host's at
reading `refTime`, relative slope `slope` (`0` in 1-RTT bootstrap mode), and least measured
round-trip time `minRtt`. -/
structure EdgeEst (K : Type) where
  /-- The offset of the peer's clock from the host's at `refTime`. -/
  off : K
  /-- The change of the offset per second of the host's clock. -/
  slope : K
  /-- The clock reading at which `off` holds. -/
  refTime : K
  /-- The least measured round-trip time behind the estimate. -/
  minRtt : K
  deriving DecidableEq

/-- An edge estimate carried to reading `now`: `off + slope * (now - refTime)`. -/
def EdgeEst.offsetAt {K : Type} [Field K] (e : EdgeEst K) (now : K) : K :=
  e.off + e.slope * (now - e.refTime)

/-- The estimate of the reverse edge: negated offset and slope, same `refTime` and `minRtt`. -/
def EdgeEst.reverse {K : Type} [Neg K] (e : EdgeEst K) : EdgeEst K :=
  ⟨-e.off, -e.slope, e.refTime, e.minRtt⟩

/-- What the sender tells a host: BLUE clock offset `off` and `slope` at sender reading `refTime`,
per-speaker buffer `levels`, current epoch identifier `epochId`, and whether the sender has
measured its link to the host (`ready`). -/
structure SyncInfo (R : ℕ) (K : Type) where
  /-- The offset of the host's clock from the sender's at `refTime`. -/
  off : K
  /-- The change of the offset per second. -/
  slope : K
  /-- The sender's reading at which `off` holds. -/
  refTime : K
  /-- The buffer levels of the host's speakers. -/
  levels : List (Fin R × K)
  /-- Monotone epoch identifier for forgetting Epoch ERM rotation. -/
  epochId : ℕ
  /-- Whether the sender has measured its link to the host. -/
  ready : Bool
  deriving DecidableEq

/-- The messages of the algorithm. -/
inductive Msg (H : Type) (R : ℕ) (K : Type) where
  /-- A probe, carrying the prober's send reading `t1`. -/
  | ping (t1 : K)
  /-- Reply to a probe: send reading `t1`, kernel arrival `t2`, and reply send reading `t3`. -/
  | pong (t1 t2 t3 : K)
  /-- A host's estimate of its link to `peer`, relayed to the sender with preserved `refTime`. -/
  | edgeReport (peer : H) (est : EdgeEst K)
  /-- The sender's clock, epoch, and level information for the destination. -/
  | sync (info : SyncInfo R K)
  /-- A symbol of capture block `seq` (first frame `first`, filtered capture reading `capRead`,
  target latency `targetLat`, fresh systematic flag `fresh`, and `SyncInfo`). -/
  | audio (seq first : ℕ) (capRead targetLat : K) (fresh : Bool) (info : SyncInfo R K)
  /-- A host's report to the sender: active `epochId`, earliest `missing` blocks, and per-speaker
  within-epoch delay statistics snapshots. -/
  | feedback (epochId : ℕ) (missing : List ℕ) (stats : List (Fin R × SpeakerStats))
  deriving DecidableEq

/-- The six dedicated per-link budget lanes: pings, pongs, clock reports/syncs, timer feedback,
fresh coded audio symbols (systematic + MDS-FEC parity), and ARQ retransmissions. -/
inductive Lane where
  /-- Outgoing probe pings (timer-driven only). -/
  | ping
  /-- Replies to incoming pings (timer-driven only). -/
  | pong
  /-- Peer edge reports and sender sync broadcasts. -/
  | report
  /-- Periodic timer-driven ARQ and cumulative ERM feedback. -/
  | timerFeedback
  /-- Fresh systematic and MDS-FEC parity audio symbols emitted on capture handover. -/
  | audioFresh
  /-- On-demand ARQ retransmission audio symbols emitted on feedback. -/
  | audioRetx
  deriving DecidableEq

/-- The dedicated lane of a message. -/
def Msg.lane {H : Type} {R : ℕ} {K : Type} : Msg H R K → Lane
  | .ping _ => .ping
  | .pong _ _ _ => .pong
  | .edgeReport _ _ => .report
  | .sync _ => .report
  | .audio _ _ _ _ true _ => .audioFresh
  | .audio _ _ _ _ false _ => .audioRetx
  | .feedback _ _ _ => .timerFeedback

/-- Whether a message is feedback. -/
def Msg.isFeedback {H : Type} {R : ℕ} {K : Type} : Msg H R K → Bool
  | .feedback _ _ _ => true
  | _ => false

/-- What a host observes at an event, as in `Spec.Observation`, with brought frames as a list. -/
inductive Obs (H : Type) (R : ℕ) (K : Type) where
  /-- The capture device hands over a block. -/
  | handed (frames : List (ℕ × K)) (reported : K)
  /-- Speaker `r`'s device requests a block. -/
  | asked (r : Fin R) (outputs : List ℕ) (reported : K)
  /-- A message arrives with the frames it brings and the kernel's stamp. -/
  | received (origin : H) (contents : Msg H R K) (brought : List ℕ) (stamp : K)
  /-- A timer fires. -/
  | timer

/-- An event as a host sees it: clock reading and observation. -/
structure HostEvent (H : Type) (R : ℕ) (K : Type) where
  /-- The reading of the host's clock. -/
  reading : K
  /-- What the host observes. -/
  obs : Obs H R K

/-- What a host does at an event: sends (each with optional coded symbol `(group, index)`),
timers, and played positions. -/
structure HostAction (H : Type) (R : ℕ) (K : Type) where
  /-- The messages it sends. -/
  sends : List (H × Msg H R K × Option (ℕ × ℕ))
  /-- The readings at which timers fire. -/
  timers : List K
  /-- The positions it plays at output samples. -/
  plays : List (ℕ × K)

/-- The position played at output sample `k`, if any. -/
def playAt {K : Type} (plays : List (ℕ × K)) (k : ℕ) : Option K :=
  (plays.find? fun e => decide (e.1 = k)).map Prod.snd

/-! ## The told model and derived parameters -/

/-- What the algorithm is told about the system: frame rate, sender, speaker hosts and devices,
per-link message and frame budgets, device block sizes, the size of the capture buffer, speaker
leads, target latency, clock-rate bound, device-report outlier bound, and told symmetric split
precision shapes `pairShape`. -/
structure ToldConfig (H : Type) (R : ℕ) (K : Type) where
  /-- Frames per second. -/
  rate : K
  /-- The host of the capture device. -/
  sender : H
  /-- The host of each speaker. -/
  host : Fin R → H
  /-- The playback device of each speaker. -/
  device : Fin R → Fin R
  /-- Messages per second on each link. -/
  messages : ℕ
  /-- Frames per second on each link. -/
  frames : ℕ
  /-- The block size of the capture device (`none`) and of each playback device. -/
  devBlockSize : Option (Fin R) → ℕ
  /-- The number of blocks the buffer of the capture device holds. -/
  capBuffer : ℕ
  /-- How long before its output a speaker requests a block. -/
  speakerLead : Fin R → K
  /-- The target latency. -/
  targetLatency : K
  /-- An upper bound on the rate of every clock. -/
  rateBound : K
  /-- The bound on the fraction of outlying device reports. -/
  reportOutlierCap : K
  /-- Symmetric Beta split shape per host pair (`m.pairShape`). -/
  pairShape : H → H → K

namespace ToldConfig

variable {H : Type} {R : ℕ} {K : Type} (cfg : ToldConfig H R K)

/-- The hosts: the sender and the hosts of the speakers, without repetition. -/
def hosts [DecidableEq H] : List H := (cfg.sender :: (List.finRange R).map cfg.host).dedup

/-- The hosts other than the sender. -/
def remotes [DecidableEq H] : List H := cfg.hosts.filter fun d => decide (d ≠ cfg.sender)

/-- The hosts other than `h`. -/
def peers [DecidableEq H] (h : H) : List H := cfg.hosts.filter fun d => decide (d ≠ h)

/-- The speakers of host `h`. -/
def speakersOn [DecidableEq H] (h : H) : List (Fin R) :=
  (List.finRange R).filter fun r => decide (cfg.host r = h)

/-- The block size of the capture device, at least one. -/
def capBlock : ℕ := max 1 (cfg.devBlockSize none)

/-- The block size of speaker `r`'s device, at least one. -/
def outBlock (r : Fin R) : ℕ := max 1 (cfg.devBlockSize (some (cfg.device r)))

/-- The duration of a capture block. -/
def blockDur [Field K] : K := (cfg.capBlock : K) / cfg.rate

/-- The duration of a block of speaker `r`'s device. -/
def outBlockDur [Field K] (r : Fin R) : K := (cfg.outBlock r : K) / cfg.rate

end ToldConfig

/-- The six weights of the objective. -/
structure ObjectiveWeights (K : Type) where
  /-- Synchronization. -/
  sync : K
  /-- Latency. -/
  latency : K
  /-- Tracking of the target latency. -/
  tracking : K
  /-- Missed samples. -/
  missed : K
  /-- Discontinuities. -/
  discontinuities : K
  /-- Roughness of the playback speed. -/
  roughness : K

/-- **Derived LQR regulator gains** (`deriveLqrGains`): from the objective weights and frame rate,
computes `(gain, gainE)` for `playStep` using the cancellation-free Riccati identities. Over `ℝ`
with `Real.sqrt`, this equals `(optGain c rate, optGainE c rate)` (`deriveLqrGains_real_eq`). -/
def deriveLqrGains {K : Type} [Field K] [LinearOrder K] (sqrtK : K → K)
    (w : ObjectiveWeights K) (rate : K) : K × K :=
  let tw := w.sync + w.tracking
  let a2 := if 0 < w.roughness ∧ 0 < tw ∧ 0 < rate
    then sqrtK (tw / w.roughness) / (rate * rate)
    else if 0 < w.roughness ∧ 0 < rate
    then if 0 < w.latency then min 1 (w.latency / (w.roughness * rate * rate))
      else 1 / (rate * rate)
    else 1
  let y := (a2 + sqrtK (a2 * a2 + 16)) / 2
  let s := sqrtK (a2 * y)
  let d := (y - s) / 2
  (d * s, a2 * d)

/-- Protocol parameters derived solely from `ToldConfig`, `lookahead`, objective weights, speed
bound `u`, and one stationarity/epoch timescale `adaptTime` (`deriveProtocolParams`). -/
structure ProtocolParams (K : Type) where
  /-- The lookahead of the playable check. -/
  lookahead : ℕ+
  /-- The bound on the deviation of each step of position from one frame. -/
  speedBound : K
  /-- The regulator's gain on the distance to the target. -/
  gainE : K
  /-- The regulator's gain on the pace. -/
  gain : K
  /-- The objective weights per second of the epoch ERM level search. -/
  weights : ObjectiveWeights K
  /-- The epoch and clock-stationarity timescale. -/
  adaptTime : K
  /-- Largest buffer level `max (8 * targetLatency) 10`, decoupled from `adaptTime`. -/
  maxLat : K
  /-- Positive floor on measured RTT for inverse-RTT² Graph-BLUE edge weights. -/
  rttFloor : K
  /-- The ping lane's message budget per link per window. -/
  pingMsgs : ℕ
  /-- The pong lane's message budget per link per window. -/
  pongMsgs : ℕ
  /-- The report/sync lane's message budget per link per window. -/
  reportMsgs : ℕ
  /-- The timer-feedback lane's message budget per link per window. -/
  fbMsgs : ℕ
  /-- The fresh coded audio lane's message budget per link per window. -/
  freshMsgs : ℕ
  /-- The ARQ retransmission audio lane's message budget per link per window. -/
  retxMsgs : ℕ
  /-- The fresh coded audio lane's frame budget per link per window. -/
  freshFrames : ℕ
  /-- The ARQ retransmission audio lane's frame budget per link per window. -/
  retxFrames : ℕ
  /-- The period of the timer, which pings every peer. -/
  tick : K
  /-- The largest reply lag of a usable probe exchange. -/
  maxReplyLag : K
  /-- The probe exchanges kept per peer. -/
  probeCap : ℕ
  /-- The window of the device filters, in blocks; odd. -/
  devWin : ℕ
  /-- Systematic MDS-FEC group size `k`, always in `[2, 8]`. -/
  fecK : ℕ+
  /-- Number of distinct MDS-FEC parity symbols per group (`0`, `1`, or `2`), derived purely from
  audio-lane message and frame headroom. -/
  fecParities : ℕ
  /-- Minimum sender-clock gap before re-retransmitting the same block (`rateBound / 4`). -/
  retxCooldown : K
  /-- Maximum missing blocks retransmitted in one sender-paced ARQ batch (`≤ retxCap / bursts`). -/
  arqBatchCap : ℕ
  /-- Blocks a missing block may wait before counting as unrecovered (`= cacheCap - 1`). -/
  grace : ℕ
  /-- Blocks kept for retransmission and receive-state span. -/
  cacheCap : ℕ

/-- Total audio message budget across fresh and retransmission lanes. -/
def ProtocolParams.audioMsgs {K : Type} (p : ProtocolParams K) : ℕ := p.freshMsgs + p.retxMsgs

variable {H : Type} {R : ℕ} {K : Type}

/-- **Conservative empirical delay padding (`estDelayPad`):** `min (blockDur / 10) (1 / 1000)`
(`1 ms` at standard audio block sizes), added to recorded delays in cumulative ERM so small
clock/device estimation noise never under-estimates the true delay curve. -/
def estDelayPad [Field K] [LinearOrder K] (cfg : ToldConfig H R K) : K :=
  min (cfg.blockDur / 10) (1 / 1000)

/-- **The protocol parameters (`deriveProtocolParams`):**
- Splits per-link budgets parametrically across six dedicated lanes (`ping`, `pong`, `report`,
  `timerFeedback`, `audioFresh`, `audioRetx`) summing exactly to `(cfg.messages, cfg.frames)`.
- Sets `tick := window / (pingMsgs - 2)` when `2 < pingMsgs`, so timer-driven pings, reports, and
  feedback never exceed their dedicated lane budgets.
- Decouples `maxLat := max (8 * targetLatency) 10` from `adaptTime`.
- Sets `rttFloor := min (blockDur / 10) (1 / 10000)` > `0` for measured-RTT Graph-BLUE weights.
- Sets `fecK := 4` and `fecParities := 2` when `3/2` of systematic audio fits in both `audioMsgs`
  and `cfg.frames`, else `1` when `5/4` fits, else `0`.
- Sizes the fresh audio lane for the nominal block rate plus one full capture buffer
  (`cfg.capBuffer` blocks): after a pause of the sender's host the device hands over at most that
  many kept blocks at once, and each of them is sent.
- Sets `arqBatchCap` so sender-paced (`3 * tick / 4`) urgency-ordered batch ARQ always fits in
  `.audioRetx` deterministically, with `grace := cacheCap - 1` decoupled from `levels`. -/
def deriveProtocolParams [Field K] [LinearOrder K] (toNat : K → ℕ) (sqrtK : K → K)
    (cfg : ToldConfig H R K) (lookahead : ℕ+) (w : ObjectiveWeights K) (u adaptTime : K) :
    ProtocolParams K :=
  let blockRate := cfg.rate / (cfg.capBlock : K)
  let window := cfg.rateBound
  let baseAudio := toNat (blockRate * window) + 1
  let baseFrames := baseAudio * cfg.capBlock
  let spare := cfg.messages - min cfg.messages baseAudio
  let unit := max 4 (spare / 18)
  let pingMsgs := min (cfg.messages / 8) unit
  let pongMsgs := pingMsgs
  let fbMsgs := min (cfg.messages / 8) unit
  let reportMsgs := min (cfg.messages / 8) unit
  let audioMsgs := cfg.messages - pingMsgs - pongMsgs - fbMsgs - reportMsgs
  let tick : K := if 2 < pingMsgs
    then window / ((pingMsgs - 2 : ℕ) : K) else adaptTime
  let half := 1 / 2 - cfg.reportOutlierCap
  let fecK : ℕ := 4
  let fecParities : ℕ :=
    if 3 * baseAudio ≤ 2 * audioMsgs ∧ 3 * baseFrames ≤ 2 * cfg.frames then 2
    else if 5 * baseAudio ≤ 4 * audioMsgs ∧ 5 * baseFrames ≤ 4 * cfg.frames then 1
    else 0
  let baseFresh := (baseAudio + cfg.capBuffer)
    + fecParities * ((baseAudio + cfg.capBuffer) / fecK + 1) + (fecParities + 1)
  let freshMsgs := min audioMsgs baseFresh
  let retxMsgs := audioMsgs - freshMsgs
  let freshFrames := min cfg.frames (freshMsgs * cfg.capBlock)
  let retxFrames := cfg.frames - freshFrames
  let maxLat := max (8 * cfg.targetLatency) 10
  let rttFloor := min (cfg.blockDur / 10) (1 / 10000)
  let cacheCap := max fecK (toNat (maxLat * blockRate) + 2)
  let grace := cacheCap - 1
  let maxRetxBursts := (4 * (pingMsgs - 2)) / 3 + 1
  let arqBatchCap := max 1 (min retxMsgs (retxFrames / cfg.capBlock) / maxRetxBursts)
  let lqrGains := deriveLqrGains sqrtK w cfg.rate
  { lookahead, speedBound := u, gainE := lqrGains.2, gain := lqrGains.1
    weights := { w with
      missed := w.missed * cfg.rate
      discontinuities := w.discontinuities * blockRate }
    adaptTime, maxLat, rttFloor, pingMsgs, pongMsgs, reportMsgs, fbMsgs
    freshMsgs, retxMsgs, freshFrames, retxFrames, tick
    maxReplyLag := adaptTime / 8, probeCap := toNat (2 * adaptTime / tick) + 2
    devWin := 2 * (toNat (4 / (half * half)) + 1) + 1
    fecK := ⟨fecK, by omega⟩, fecParities, retxCooldown := min (cfg.rateBound / 4) (2 * tick)
    arqBatchCap, grace, cacheCap }

/-! ## Host state -/

/-- State of one host. Every host tracks lane budgets, probes, device filters, and playout; the
sender additionally holds the clock graph, retransmission cache, and forgetting Epoch ERM state. -/
structure HostState (H : Type) (R : ℕ) (K : Type) where
  /-- Readings and frame costs of recent sends, per lane and destination. -/
  log : Lane → H → List (K × ℕ)
  /-- Whether the host has handled at least one event (initializes `epochStart` and timers). -/
  ticking : Bool
  /-- Recent ping-pong observations with each peer. -/
  probes : H → List (EdgeObs K)
  /-- Clock graph: edge `(u, v, e)` estimates `C_v - C_u` at `e.refTime`. -/
  edges : List (H × H × EdgeEst K)
  /-- BLUE offset and slope of each host's clock from the sender's, at `blueRef`. -/
  blue : H → K × K
  /-- Sender reading at which `blue` holds. -/
  blueRef : K
  /-- Last accepted sync information from the sender. -/
  sync : Option (SyncInfo R K)
  /-- Whether the sender has measured this host's clock; once true it stays true. -/
  ready : Bool
  /-- Recent capture callbacks: `(block, eventReading, adjustedReport)`. -/
  capRing : List (ℕ × K × K)
  /-- Number of capture blocks handed over so far. -/
  capCount : ℕ
  /-- Last valid capture device origin, held on empty pause-gate windows. -/
  lastCapOrigin : Option K
  /-- Recent playback callbacks per speaker. -/
  outRing : Fin R → List (ℕ × K × K)
  /-- Number of blocks each speaker's device has requested. -/
  outCount : Fin R → ℕ
  /-- Last valid playback device origin per speaker. -/
  lastSpkOrigin : Fin R → Option K
  /-- Recent capture blocks: `(seq, first, capRead, targetLat)`. -/
  cache : List (ℕ × ℕ × K × K)
  /-- Last ARQ retransmission sender reading per destination and block `(seq, lastTime)`. -/
  lastRetx : H → List (ℕ × K)
  /-- Held frames, as sorted disjoint intervals. -/
  held : List (ℕ × ℕ)
  /-- Newest capture reference: `(first, capRead, targetLat)`. -/
  capRef : Option (ℕ × K × K)
  /-- Newest block sequence observed at a receiver. -/
  rxMax : Option ℕ
  /-- Recent blocks received or recovered. -/
  rxSeen : List ℕ
  /-- Missing blocks not yet expired (sorted ascending, earliest first). -/
  missing : List ℕ
  /-- Number of rounds of the level choice completed at the sender; round `e` holds
  `(e + 1) * adaptTime` of captured audio. -/
  epochId : ℕ
  /-- Sender clock reading when the current round started. No decision reads it. -/
  epochStart : K
  /-- Number of capture blocks handed over when the current round started. -/
  epochCap : ℕ
  /-- Cumulative delay statistics per speaker since the start, never discarded: a receiver's own
  counts for its speakers, and at the sender the newest counts reported for every speaker. -/
  epochStats : Fin R → SpeakerStats
  /-- Buffer level per speaker: the minimiser of the cumulative cost at the sender's last round
  end (`chooseCumLevels`). -/
  levels : Fin R → K
  /-- Last sample played by each speaker and its position. -/
  lastPlayed : Fin R → Option (ℕ × K)
  /-- Regulator position and step offset per speaker. -/
  lqr : Fin R → K × K
  /-- The largest position that the playback of each speaker has asked for, among the positions
  that pass the age check. A block whose first frame lies below it plus the lookahead has been
  needed already. -/
  needTop : Fin R → K
  /-- The ping of each peer with the greatest reading of the peer that the host has handled: the
  reading of the peer when it sent the ping and the stamp of its arrival. The host answers it at
  every timer event. -/
  pend : H → Option (K × K)

/-- Initial host state before any event. -/
def HostState.init [Zero K] (cfg : ToldConfig H R K) : HostState H R K :=
  { log := fun _ _ => [], ticking := false, probes := fun _ => [], edges := []
    blue := fun _ => (0, 0), blueRef := 0, sync := none, ready := false
    capRing := [], capCount := 0, lastCapOrigin := none
    outRing := fun _ => [], outCount := fun _ => 0, lastSpkOrigin := fun _ => none
    cache := [], lastRetx := fun _ => [], held := [], capRef := none
    rxMax := none, rxSeen := [], missing := []
    epochId := 0, epochStart := 0, epochCap := 0
    epochStats := fun _ => SpeakerStats.empty
    levels := fun _ => cfg.targetLatency, lastPlayed := fun _ => none, lqr := fun _ => (0, 0)
    needTop := fun _ => 0, pend := fun _ => none }

/-! ## Building blocks -/

/-- Add frame `n` to sorted disjoint intervals, merging neighbours. -/
def insertHeld (ranges : List (ℕ × ℕ)) (n : ℕ) : List (ℕ × ℕ) :=
  match ranges with
  | [] => [(n, n)]
  | (lo, hi) :: rest =>
      if n + 1 < lo then (n, n) :: (lo, hi) :: rest
      else if n + 1 = lo then (n, hi) :: rest
      else if n ≤ hi then (lo, hi) :: rest
      else if n = hi + 1 then
        match rest with
        | (lo2, hi2) :: rest2 =>
            if n + 1 = lo2 then (lo, hi2) :: rest2 else (lo, n) :: (lo2, hi2) :: rest2
        | [] => [(lo, n)]
      else (lo, hi) :: insertHeld rest n

/-- Add frames to the intervals and keep the newest `cap` intervals. -/
def addHeld (cap : ℕ) (ranges : List (ℕ × ℕ)) (frames : List ℕ) : List (ℕ × ℕ) :=
  let merged := frames.foldl insertHeld ranges
  merged.drop (merged.length - cap)

/-- Whether every frame of `[lo, hi]` lies in the intervals. -/
def heldAll (ranges : List (ℕ × ℕ)) (lo hi : ℕ) : Bool :=
  (List.range (hi + 1 - lo)).all fun d =>
    ranges.any fun iv => decide (iv.1 ≤ lo + d ∧ lo + d ≤ iv.2)

/-- **The playable check** (`candPlayable`): `0 ≤ x` and every frame `n` with
`|n - x| < lookahead` is held, the condition of `Spec.playable`. -/
def candPlayable [Field K] [LinearOrder K] (toNat : K → ℕ) (lookahead : ℕ+)
    (ranges : List (ℕ × ℕ)) (x : K) : Bool :=
  if x < 0 then false
  else
    let fl := toNat x
    let cl := if (fl : K) = x then fl else fl + 1
    heldAll ranges (fl + 1 - lookahead) (cl + lookahead - 1)

/-- **The age check** (`ageBounded`): position `x` lies within `maxLat + 1` seconds of frames
before, and the capture block and lookahead after, the frame `ref` of the capture reference. -/
def ageBounded [Field K] [LinearOrder K] (rate : K) (capBlock lookahead : ℕ) (maxLat : K)
    (capRef : Option (ℕ × K × K)) (x : K) : Bool :=
  match capRef with
  | none => false
  | some (ref, _, _) =>
      decide ((ref : K) ≤ x + (maxLat + 1) * rate ∧ x ≤ (ref : K) + capBlock + lookahead)

/-- One candidate through the per-lane budgets (`gateStep`). -/
def gateStep [DecidableEq H] [Sub K] [LinearOrder K] (budget : Lane → ℕ × ℕ)
    (cost : Option (ℕ × ℕ) → ℕ) (window now : K)
    (acc : (Lane → H → List (K × ℕ)) × List (H × Msg H R K × Option (ℕ × ℕ)))
    (c : H × Msg H R K × Option (ℕ × ℕ)) :
    (Lane → H → List (K × ℕ)) × List (H × Msg H R K × Option (ℕ × ℕ)) :=
  let l := c.2.1.lane
  let recent := (acc.1 l c.1).filter fun e => decide (now - e.1 ≤ window)
  if recent.length + 1 ≤ (budget l).1 ∧ (recent.map Prod.snd).sum + cost c.2.2 ≤ (budget l).2
  then (Function.update acc.1 l (Function.update (acc.1 l) c.1 (recent ++ [(now, cost c.2.2)])),
    acc.2 ++ [c])
  else (Function.update acc.1 l (Function.update (acc.1 l) c.1 recent), acc.2)

/-- **The per-lane budgets** (`gateSends`): processes candidates in order through `gateStep`. -/
def gateSends [DecidableEq H] [Sub K] [LinearOrder K] (budget : Lane → ℕ × ℕ)
    (cost : Option (ℕ × ℕ) → ℕ) (window now : K) (log : Lane → H → List (K × ℕ))
    (cands : List (H × Msg H R K × Option (ℕ × ℕ))) :
    (Lane → H → List (K × ℕ)) × List (H × Msg H R K × Option (ℕ × ℕ)) :=
  cands.foldl (gateStep budget cost window now) (log, [])

/-- Insert `a` before the first entry that is not below it. -/
def insertSorted [LinearOrder K] (a : K) : List K → List K
  | [] => [a]
  | b :: l => if a ≤ b then a :: b :: l else b :: insertSorted a l

/-- Insertion sort by `insertSorted` (matches `List.insertionSort` by `sortList_eq`). -/
def sortList [LinearOrder K] : List K → List K
  | [] => []
  | a :: l => insertSorted a (sortList l)

/-- `insertSorted` is Mathlib's `List.orderedInsert`. -/
theorem insertSorted_eq [LinearOrder K] (a : K) (l : List K) :
    insertSorted a l = l.orderedInsert (· ≤ ·) a := by
  induction l with
  | nil => rw [List.orderedInsert_nil]; rfl
  | cons b l ih => rw [List.orderedInsert_cons, insertSorted, ih]

/-- `sortList` is Mathlib's insertion sort. -/
theorem sortList_eq [LinearOrder K] (l : List K) : sortList l = l.insertionSort (· ≤ ·) := by
  induction l with
  | nil => rw [List.insertionSort_nil]; rfl
  | cons a l ih => rw [List.insertionSort_cons, sortList, ih, insertSorted_eq]

/-- Median of a list: middle entry of `sortList`. -/
def medianOf [LinearOrder K] [Zero K] (l : List K) : K := (sortList l).getD (l.length / 2) 0

/-- Valid probe exchanges: nonnegative reply lag at most `maxReplyLag` and positive RTT. -/
def validExchanges [Field K] [LinearOrder K] (maxReplyLag : K) (xs : List (EdgeObs K)) :
    List (EdgeObs K) :=
  xs.filter fun x => decide (0 ≤ x.replyLag ∧ x.replyLag ≤ maxReplyLag ∧ 0 < x.rtt)

/-- Forward one-way clock-plus-delay observation `t₂ - t₁`. -/
def edgeFwdDelay [Sub K] (x : EdgeObs K) : K := x.replyRecvTime - x.sendTime

/-- Backward one-way clock-plus-delay observation `t₄ - t₃`. -/
def edgeBwdDelay [Sub K] (x : EdgeObs K) : K := x.recvTime - x.replySendTime

/-- **Recent-window one-way-minimum edge estimator (`oneWayMinEst`):**
separately minimizes the forward (`t₂ - t₁`) and backward (`t₄ - t₃`) one-way delay observations
over valid exchanges in the recent sub-window (`tCut ≤ sendTime`). When both minima have timestamps
at most `now`, sets `offset := (f - b) / 2`, `slope := 0`, `refTime := now`, and
`minRtt := max rttFloor (f + b)` (decoupling forward and reverse jitter into 4-exponential minima
with zero slope-extrapolation amplification and zero reply-lag error). Otherwise falls back to
exact 1-RTT instant bootstrap on the global minimum-RTT valid exchange. -/
def oneWayMinEst [Field K] [LinearOrder K]
    (maxReplyLag rttFloor now tCut : K) (xs : List (EdgeObs K)) : Option (EdgeEst K) :=
  let valid := validExchanges maxReplyLag xs
  match valid.argmin EdgeObs.rtt with
  | none => none
  | some best =>
      let recent := valid.filter fun x => decide (tCut ≤ x.sendTime)
      match recent.argmin edgeFwdDelay, recent.argmin edgeBwdDelay with
      | some fN, some bN =>
          if fN.sendTime ≤ now ∧ bN.recvTime ≤ now then
            let f := edgeFwdDelay fN
            let b := edgeBwdDelay bN
            some ⟨(f - b) / 2, 0, now, max rttFloor (f + b)⟩
          else
            some ⟨best.offsetEst, 0, best.midTime, best.rtt⟩
      | _, _ =>
          some ⟨best.offsetEst, 0, best.midTime, best.rtt⟩

/-- Edge estimate from a peer's probe window: applies recent-window one-way-minimum selection
over `[now - adaptTime / 4, now]` with exact 1-RTT instant bootstrap. -/
def peerEdge [Field K] [LinearOrder K] (p : ProtocolParams K) (now : K)
    (xs : List (EdgeObs K)) : Option (EdgeEst K) :=
  oneWayMinEst p.maxReplyLag p.rttFloor now (now - p.adaptTime / 4) xs

/-- Keep only edge estimates whose reference time lies within `adaptTime` of `now`. -/
def freshEdges [Sub K] [LinearOrder K] (adaptTime now : K)
    (edges : List (H × H × EdgeEst K)) : List (H × H × EdgeEst K) :=
  edges.filter fun x => decide (now - x.2.2.refTime ≤ adaptTime)

/-- Estimate of edge `(u, v)` stored in either direction (symmetric weights, antisymmetric
offsets). -/
def edgeLookup [DecidableEq H] [Neg K] (edges : List (H × H × EdgeEst K)) (u v : H) :
    Option (EdgeEst K) :=
  match edges.find? fun e => decide (e.1 = u ∧ e.2.1 = v) with
  | some e => some e.2.2
  | none => (edges.find? fun e => decide (e.1 = v ∧ e.2.1 = u)).map fun e => e.2.2.reverse

/-- Replace the estimate of the link between `u` and `v`. -/
def setEdge [DecidableEq H] (edges : List (H × H × EdgeEst K)) (u v : H) (e : EdgeEst K) :
    List (H × H × EdgeEst K) :=
  (edges.filter fun x => !decide ((x.1 = u ∧ x.2.1 = v) ∨ (x.1 = v ∧ x.2.1 = u))) ++ [(u, v, e)]

/-- **Exact precision-weighted Graph-BLUE (`blueSolve`):** ignores edges older than `adaptTime`,
weights active links by `(2 * cfg.pairShape u v + 1) * measuredEdgeWeight p.rttFloor e.minRtt`
(matching `StreamingAsymmetryLower`'s exact inverse-variance precision), and solves the grounded
Laplacian via `ExactLaplacian.exactGraphBlue` with zero iteration residual. -/
def blueSolve [DecidableEq H] [Field K] [LinearOrder K] (cfg : ToldConfig H R K)
    (p : ProtocolParams K) (edges : List (H × H × EdgeEst K)) (now : K) : H → K × K :=
  let active := freshEdges p.adaptTime now edges
  let w : H → H → K := fun u v =>
    if u = v then 0 else ((edgeLookup active u v).map fun e =>
      (2 * cfg.pairShape u v + 1) * measuredEdgeWeight p.rttFloor e.minRtt).getD 0
  let off := exactGraphBlue cfg.remotes cfg.sender w fun u v =>
    ((edgeLookup active u v).map fun e => e.offsetAt now).getD 0
  let slope := exactGraphBlue cfg.remotes cfg.sender w fun u v =>
    ((edgeLookup active u v).map EdgeEst.slope).getD 0
  fun h => (off h, slope h)

/-! ### Self-contained pause-gated median device filter -/

/-- Least value of `r` over the sliding block window `[b - Wenv, b]`. -/
def slidingMinEnv [LinearOrder K] (Wenv : ℕ) (r : ℕ → K) (b : ℕ) : K :=
  (Finset.Icc (b - Wenv) b).inf' ⟨b, Finset.mem_Icc.2 ⟨Nat.sub_le b Wenv, le_rfl⟩⟩ r

/-- Sliding-envelope pause gate: accepts block `b` when its callback residual exceeds the least
residual over `[b - Wenv, b]` by at most `τ`. -/
def pauseGateAccepts [Field K] [LinearOrder K] (Wenv : ℕ) (τ D : K) (tcb : ℕ → K) (b : ℕ) : Bool :=
  decide (tcb b - (b : K) * D - slidingMinEnv Wenv (fun j => tcb j - (j : K) * D) b ≤ τ)

/-- Field of the callback ring at block `j`; outside the ring, carried linearly by `D`. -/
def ringValue [Field K] (D : K) (pick : K × K → K) (ring : List (ℕ × K × K)) (j : ℕ) : K :=
  match ring.find? fun e => decide (e.1 = j) with
  | some e => pick e.2
  | none =>
      match ring.head? with
      | some e => pick e.2 + ((j : K) - (e.1 : K)) * D
      | none => (j : K) * D

/-- Certified half-block tolerance of the pause gate for blocks of duration `D`. -/
def gateTol [Field K] (rateBound : K) (win : ℕ) (D : K) : K :=
  D / 2 + (win : K) * (2 * D * (rateBound - 1) / (2 - rateBound))

/-- **The device filter** (`deviceOrigin`): pause-gated median of report residuals over the newest
`win` blocks. -/
def deviceOrigin [Field K] [LinearOrder K] (win : ℕ) (tol D : K) (ring : List (ℕ × K × K)) : K :=
  medianOf ((((ring.drop (ring.length - win)).map Prod.fst).filter
    (pauseGateAccepts win tol D (ringValue D Prod.fst ring))).map fun b =>
      ringValue D Prod.snd ring b - (b : K) * D)

/-- **Device filter with empty-window detection** (`deviceOrigin?`): returns `none` when the pause
gate accepts no block in the window, and `some (deviceOrigin ...)` otherwise. -/
def deviceOrigin? [Field K] [LinearOrder K] (win : ℕ) (tol D : K)
    (ring : List (ℕ × K × K)) : Option K :=
  let acc := ((ring.drop (ring.length - win)).map Prod.fst).filter
    (pauseGateAccepts win tol D (ringValue D Prod.fst ring))
  if acc.isEmpty then none
  else some (medianOf (acc.map fun b => ringValue D Prod.snd ring b - (b : K) * D))

/-- Whenever the pause gate accepts at least one block, `deviceOrigin?` returns
`some (deviceOrigin ...)`. -/
theorem deviceOrigin?_eq_some [Field K] [LinearOrder K] (win : ℕ) (tol D : K)
    (ring : List (ℕ × K × K))
    (hne : (((ring.drop (ring.length - win)).map Prod.fst).filter
      (pauseGateAccepts win tol D (ringValue D Prod.fst ring))) ≠ []) :
    deviceOrigin? win tol D ring = some (deviceOrigin win tol D ring) := by
  unfold deviceOrigin? deviceOrigin
  simp only [List.isEmpty_iff, hne, ↓reduceIte]

/-! ### Level selection -/

/-- Per-speaker empirical delay penalty at grid point `j`: combines missed-sample and
discontinuity weights on the non-censoring empirical miss rate `empMissRate`. -/
def epochDelayCost [Field K] (p : ProtocolParams K) (s : SpeakerStats)
    (j : Fin (gridSteps + 1)) : K :=
  (p.weights.missed + p.weights.discontinuities) * s.empMissRate j

/-- Coupled grid cost table for cumulative ERM: matches `PolynomialBufferOpt.gridCost`
exactly (`chooseEpochLevels_eq_coupledGridOpt`). -/
def epochLevelCost [Field K] [LinearOrder K] (cfg : ToldConfig H R K) (p : ProtocolParams K)
    (stats : Fin R → SpeakerStats) (r : Fin R) (m j : Fin (gridSteps + 1)) : K :=
  let G := latencyGrid p.maxLat
  p.weights.sync * (G j - G m) ^ 2
    + (p.weights.latency * G j + p.weights.tracking * (G j - cfg.targetLatency) ^ 2)
    + epochDelayCost p (stats r) j

/-- Fast precomputed `epochLevelCost` using `suffixStrictSums` once per speaker (`O(K)` instead of
`O(K²)` per speaker) — identical to `epochLevelCost` whenever `counts.length = gridSteps + 1`
(`chooseEpochLevelsFast_eq`). -/
def epochLevelCostFromTab [Field K] [LinearOrder K] (cfg : ToldConfig H R K) (p : ProtocolParams K)
    (stats : Fin R → SpeakerStats) (aboveTab : Fin R → List ℕ)
    (r : Fin R) (m j : Fin (gridSteps + 1)) : K :=
  let G := latencyGrid p.maxLat
  let s := stats r
  let late : ℕ := s.unrecovered + (aboveTab r).getD j.val 0
  let rate : K := if s.total = 0 then 0 else (late : K) / (s.total : K)
  p.weights.sync * (G j - G m) ^ 2
    + (p.weights.latency * G j + p.weights.tracking * (G j - cfg.targetLatency) ^ 2)
    + (p.weights.missed + p.weights.discontinuities) * rate

/-- **Exact forgetting Epoch ERM level choice (`chooseEpochLevels`):** computes the exact
coupled minimizer on the uniform grid via `PolynomialBufferOpt.coupledIdx` over the completed
epoch's non-censoring empirical delay curves (with a direct `O(R K)` decoupling when
`weights.sync = 0`, proved identical by `chooseEpochLevels_eq_coupledIdx`). -/
def chooseEpochLevels [Field K] [LinearOrder K] (cfg : ToldConfig H R K) (p : ProtocolParams K)
    (stats : Fin R → SpeakerStats) : Fin R → K :=
  let aboveTab : Fin R → List ℕ := fun r => suffixStrictSums (stats r).counts
  let cost := epochLevelCostFromTab cfg p stats aboveTab
  let idx : Fin R → Fin (gridSteps + 1) :=
    if p.weights.sync = 0 then fun r => argminFin (cost r 0) else coupledIdx cost
  fun r => latencyGrid p.maxLat (idx r)

/-- **Cumulative level choice (`chooseCumLevels`):** the exact minimiser, over the latency grid, of
the cost of holding the levels for `blocks` capture blocks plus the weight of the recorded blocks
that are late at them. It is `chooseEpochLevels` on the statistics with `blocks` as the common
denominator of the late frequencies of all speakers. -/
def chooseCumLevels [Field K] [LinearOrder K] (cfg : ToldConfig H R K) (p : ProtocolParams K)
    (blocks : ℕ) (stats : Fin R → SpeakerStats) : Fin R → K :=
  chooseEpochLevels cfg p fun r => { stats r with total := blocks }

/-- Sync information for host `dst`, carrying the sender's current `epochId` and its levels of
all speakers. -/
def syncFor [DecidableEq H] [Sub K] [Neg K] [LinearOrder K] (cfg : ToldConfig H R K)
    (p : ProtocolParams K) (st : HostState H R K) (dst : H) : SyncInfo R K :=
  ⟨(st.blue dst).1, (st.blue dst).2, st.blueRef, (List.finRange R).map fun r => (r, st.levels r),
    st.epochId,
    (edgeLookup (freshEdges p.adaptTime st.blueRef st.edges) cfg.sender dst).isSome⟩

/-- Apply sync information monotonically: accepts the clock estimate of ready updates with
nondecreasing `refTime`, and always follows a later `epochId` of the sender, whether or not the
clock estimate is accepted. The levels are taken only together with a later round number, so the
levels of a host are always those of the sender's round `epochId`. The receiver's statistics are
kept. -/
def applySync [LinearOrder K] (st : HostState H R K) (info : SyncInfo R K) : HostState H R K :=
  let accept := match st.sync with
    | none => true
    | some prev => !prev.ready || (info.ready && decide (prev.refTime ≤ info.refTime))
  let rotated := st.epochId < info.epochId
  if accept then
    { st with
      sync := some info
      ready := st.ready || info.ready
      epochId := if rotated then info.epochId else st.epochId
      levels := if rotated then info.levels.foldl (fun f x => Function.update f x.1 x.2) st.levels
        else st.levels }
  else
    { st with
      epochId := if rotated then info.epochId else st.epochId
      levels := if rotated then info.levels.foldl (fun f x => Function.update f x.1 x.2) st.levels
        else st.levels }

/-- Gauge-invariant offset of host `h`'s clock from the sender's at reading `t`. -/
def offsetFromSender [DecidableEq H] [Field K] (cfg : ToldConfig H R K) (h : H)
    (st : HostState H R K) (t : K) : K :=
  if h = cfg.sender then 0
  else match st.sync with
    | some s => s.off + s.slope * ((t - s.off) - s.refTime)
    | none => 0

/-- Next clock-grid timer reading strictly after `now`: `((⌊now / tick⌋ + 1) : ℤ) * tick`. -/
def nextTimer [Field K] (floorInt : K → ℤ) (tick now : K) : K :=
  ((floorInt (now / tick) + 1 : ℤ) : K) * tick

/-- One output sample of playout via `LqrPlayout.playStep`, accepted when `guard` passes. After a
sample that was not played, the candidate is the largest of zero, the target, and one full step
`1 + speedBound` past the position played last: resuming a full step further keeps the playback
from stopping a second time at the same missing frame. -/
def playSample [Field K] [LinearOrder K] (p : ProtocolParams K) (guard : K → Bool) (target : K)
    (k : ℕ) (acc : Option (ℕ × K) × (K × K) × List (ℕ × K)) :
    Option (ℕ × K) × (K × K) × List (ℕ × K) :=
  let cand : K × K :=
    match acc.1 with
    | some (k', x) =>
        if k = k' + 1 then playStep p.gainE p.gain p.speedBound target (x, acc.2.1.2)
        else (max (x + 1 + p.speedBound) (max 0 target), 0)
    | none => (max 0 target, 0)
  if guard cand.1 then (some (k, cand.1), cand, acc.2.2 ++ [(k, cand.1)]) else acc

/-- Output samples of a block, in order. -/
def playBlock [Field K] [LinearOrder K] (p : ProtocolParams K) (guard : K → Bool)
    (target : ℕ → K) (last : Option (ℕ × K)) (lqr : K × K) (outputs : List ℕ) :
    Option (ℕ × K) × (K × K) × List (ℕ × K) :=
  outputs.foldl (fun acc k => playSample p guard (target k) k acc) (last, lqr, [])

/-- The position at which `playSample` plays an output sample if its guard passes. -/
def playCandPos [Field K] [LinearOrder K] (p : ProtocolParams K) (target : K) (k : ℕ)
    (acc : Option (ℕ × K) × (K × K) × List (ℕ × K)) : K :=
  match acc.1 with
  | some (k', x) =>
      if k = k' + 1 then (playStep p.gainE p.gain p.speedBound target (x, acc.2.1.2)).1
      else max (x + 1 + p.speedBound) (max 0 target)
  | none => max 0 target

/-- **The largest position asked for** (`playTop`): the larger of `top` and the positions at
which `playBlock` would play the samples of a block, among those that pass the check `aged`. -/
def playTop [Field K] [LinearOrder K] (p : ProtocolParams K) (guard aged : K → Bool)
    (target : ℕ → K) (last : Option (ℕ × K)) (lqr : K × K) (outputs : List ℕ) (top : K) : K :=
  (outputs.foldl (fun s k =>
      (playSample p guard (target k) k s.1,
        if aged (playCandPos p (target k) k s.1) then max s.2 (playCandPos p (target k) k s.1)
        else s.2))
    ((last, lqr, []), top)).2

/-! ## Event handlers -/

/-- Return record of an event handler. -/
structure Outcome (H : Type) (R : ℕ) (K : Type) where
  /-- Updated host state. -/
  state : HostState H R K
  /-- Control and probe messages. -/
  ctrl : List (H × Msg H R K)
  /-- Audio symbols `(dst, msg, groupId, symbolIdx)`. -/
  audio : List (H × Msg H R K × ℕ × ℕ)
  /-- Positions played. -/
  plays : List (ℕ × K)

section Handlers

variable [DecidableEq H] [Field K] [LinearOrder K]

/-- **The least delay recorded for a block that playback has needed already** (`neededDelay`):
when the first frame of block `s` lies below the largest position that the playback of speaker
`r` has asked for plus the lookahead, the block is recorded as late at the level in force, by
the padding `estDelayPad`; otherwise this is zero. So a block that playback found missing is
recorded as late whatever the clock estimates say. -/
def neededDelay (cfg : ToldConfig H R K) (p : ProtocolParams K) (st : HostState H R K)
    (r : Fin R) (s : ℕ) : K :=
  if ((s * cfg.capBlock : ℕ) : K) < st.needTop r + ((p.lookahead : ℕ) : K)
  then st.levels r + estDelayPad cfg else 0

/-- Whether the block identifiers `ids` contain the `n` blocks before block `b`. -/
def groupCached (ids : List ℕ) (b n : ℕ) : Bool :=
  (List.range n).all fun i => ids.any fun s => decide (s + (i + 1) = b)

/-- **Capture handover (`stepHanded`):** estimates capture time via the pause-gated device filter,
emits the systematic block symbol plus `p.fecParities` distinct MDS-FEC parity symbols on group
completion `(b + 1) % fecK = 0` (all tagged `fresh = true` for the dedicated `.audioFresh` lane),
and records conservatively padded playout-deadline delays for speakers co-located on the sender,
at least `neededDelay` for a block that their playback has needed already. A handover that
brings no frames is of a block that the capture device has overwritten: the sender counts the
block and feeds the device filter, sends nothing, keeps nothing for retransmission, and records
the block as unrecovered for the speakers on its host. The parity symbols of a group are computed
from all its blocks, so they are sent only when the cache holds the earlier blocks of the
group. -/
def stepHanded (cfg : ToldConfig H R K) (p : ProtocolParams K) (h : H) (st : HostState H R K)
    (now : K) (frames : List (ℕ × K)) (reported : K) : Outcome H R K :=
  let b := st.capCount
  let first := (frames.head?.map Prod.fst).getD (b * cfg.capBlock)
  let tgtLat := (frames.head?.map Prod.snd).getD cfg.targetLatency
  let ring := pushBounded (2 * p.devWin)
    (b, now, reported - ((first : K) - ((b * cfg.capBlock : ℕ) : K)) / cfg.rate) st.capRing
  let capOrig? := deviceOrigin? p.devWin (gateTol cfg.rateBound p.devWin cfg.blockDur)
    cfg.blockDur ring
  let nextCapOrig := capOrig?.or st.lastCapOrigin
  let capRead := nextCapOrig.getD 0 + (first : K) / cfg.rate
  let lost := frames.isEmpty
  let cache := if lost then st.cache
    else pushBounded p.cacheCap (b, first, capRead, tgtLat) st.cache
  let k : ℕ := p.fecK
  let audio := cfg.remotes.flatMap fun dst =>
    let info := syncFor cfg p st dst
    if lost then []
    else
      let sys := (dst, Msg.audio b first capRead tgtLat true info, b / k, b % k)
      let parities :=
        if (b + 1) % k = 0 ∧ groupCached (st.cache.map Prod.fst) b (k - 1) = true then
          (List.range p.fecParities).map fun j =>
            (dst, Msg.audio b first capRead tgtLat true info, b / k, k + j)
        else []
      sys :: parities
  let pad := estDelayPad cfg
  let stats1 := (cfg.speakersOn h).foldl (fun acc r =>
    let d := max (max 0 (now - capRead + cfg.speakerLead r + cfg.outBlockDur r
      + ((p.lookahead : ℕ) : K) / cfg.rate + pad)) (neededDelay cfg p st r b)
    Function.update acc r
      (if lost then (acc r).recordUnrecovered else (acc r).recordRecovered p.maxLat d))
    st.epochStats
  ⟨{ st with
      capRing := ring, capCount := b + 1, lastCapOrigin := nextCapOrig, cache := cache
      held := addHeld p.cacheCap st.held (frames.map Prod.fst)
      capRef := some (first, capRead, tgtLat), epochStats := stats1 }, [], audio, []⟩

/-- **Playback block request (`stepAsked`):** runs the pause-gated device filter and LQR playout
regulator toward the capture frame `level` seconds earlier in the sender's clock, and keeps the
largest position asked for (`needTop`). -/
def stepAsked (toNat : K → ℕ) (cfg : ToldConfig H R K) (p : ProtocolParams K) (h : H)
    (st : HostState H R K) (now : K) (r : Fin R) (outputs : List ℕ) (reported : K) :
    Outcome H R K :=
  let b := st.outCount r
  let first := outputs.head?.getD 0
  let ring := pushBounded (2 * p.devWin)
    (b, now, reported - ((first : K) - ((b * cfg.outBlock r : ℕ) : K)) / cfg.rate) (st.outRing r)
  let spkOrig? := deviceOrigin? p.devWin (gateTol cfg.rateBound p.devWin (cfg.outBlockDur r))
    (cfg.outBlockDur r) ring
  let nextSpkOrig := spkOrig?.or (st.lastSpkOrigin r)
  let origin := nextSpkOrig.getD 0
  let guard : K → Bool := fun x =>
    (decide (h = cfg.sender) || st.ready) && candPlayable toNat p.lookahead st.held x
      && ageBounded cfg.rate cfg.capBlock p.lookahead p.maxLat st.capRef x
  let target : ℕ → K := fun j =>
    match st.capRef with
    | none => 0
    | some (ref, refRead, _) =>
        let outRead := origin + (j : K) / cfg.rate
        (ref : K) + (outRead - offsetFromSender cfg h st outRead - refRead - st.levels r) * cfg.rate
  let pb := playBlock p guard target (st.lastPlayed r) (st.lqr r) outputs
  ⟨{ st with
      outRing := Function.update st.outRing r ring
      outCount := Function.update st.outCount r (b + 1)
      lastSpkOrigin := Function.update st.lastSpkOrigin r nextSpkOrig
      lastPlayed := Function.update st.lastPlayed r pb.1
      lqr := Function.update st.lqr r pb.2.1
      needTop := Function.update st.needTop r
        (playTop p guard (ageBounded cfg.rate cfg.capBlock p.lookahead p.maxLat st.capRef) target
          (st.lastPlayed r) (st.lqr r) outputs (st.needTop r)) }, [], [], pb.2.2⟩

/-- **Pong arrival (`receivePong`):** appends the `EdgeObs`, prunes to `[now - adaptTime, now]`,
updates `peerEdge` (1-RTT instant bootstrap upgrading to two-window tracking) and `blueSolve` at
the sender, and immediately pushes a `.sync` on first readiness so receivers start in ~1.5 RTT. -/
def receivePong (cfg : ToldConfig H R K) (p : ProtocolParams K) (h origin : H)
    (st : HostState H R K) (now : K) (x : EdgeObs K) :
    HostState H R K × List (H × Msg H R K) :=
  let kept := (st.probes origin ++ [x]).filter fun y => decide (now - p.adaptTime ≤ y.sendTime)
  let st1 := { st with
    probes := Function.update st.probes origin (kept.drop (kept.length - p.probeCap)) }
  if h = cfg.sender then
    let wasReady := (edgeLookup (freshEdges p.adaptTime st.blueRef st.edges)
      cfg.sender origin).isSome
    match peerEdge p now (st1.probes origin) with
    | some e =>
        let edges := setEdge st1.edges h origin e
        let st2 := { st1 with edges, blue := blueSolve cfg p edges now, blueRef := now }
        let syncNow := if !wasReady then [(origin, Msg.sync (syncFor cfg p st2 origin))] else []
        (st2, syncNow)
    | none => (st1, [])
  else (st1, [])

/-- **Audio arrival at a non-sender (`receiveAudio`):** credits direct, MDS-FEC-decoded, and
ARQ-recovered blocks with conservatively padded playout-deadline effective delays, at least
`neededDelay` for a block that playback has needed already, records expired
blocks (older than `effGrace = cacheCap - 1`, decoupled from `levels`) as `unrecovered` (no
`maxLat` censoring), maintains ascending `missing` blocks, and emits no feedback here (feedback
runs exclusively on the dedicated `.timerFeedback` lane in `stepTimer`). -/
def receiveAudio (_toNat : K → ℕ) (cfg : ToldConfig H R K) (p : ProtocolParams K) (h : H)
    (st : HostState H R K) (now : K) (seq first : ℕ) (capRead tgtLat : K)
    (brought : List ℕ) : HostState H R K × List (H × Msg H R K) :=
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
  let pad := estDelayPad cfg
  let stats1 := if st.ready then
      let sAfterArr := newlyArrived.foldl (fun acc (s : ℕ) =>
        let capReadS := capRead - ((seq : K) - (s : K)) * cfg.blockDur
        let netDelay := now - offsetFromSender cfg h st now - capReadS
        spks.foldl (fun acc2 r =>
          let d := max (max 0 (netDelay + cfg.speakerLead r + cfg.outBlockDur r
            + ((p.lookahead : ℕ) : K) / cfg.rate + pad)) (neededDelay cfg p st r s)
          Function.update acc2 r ((acc2 r).recordRecovered p.maxLat d)) acc) st.epochStats
      expired.foldl (fun acc _ =>
        spks.foldl (fun acc2 r =>
          Function.update acc2 r (acc2 r).recordUnrecovered) acc) sAfterArr
    else st.epochStats
  let st1 := { st with
    rxSeen := seen.filter fun s => decide (top < s + p.cacheCap), rxMax := some top
    missing := open1.filter fun s => decide (top < s + effGrace), epochStats := stats1
    capRef := if st.rxMax.all (· ≤ seq) then some (first, capRead, tgtLat) else st.capRef }
  (st1, [])

/-- Whether block `s` is currently on ARQ retransmission cooldown for `origin` at sender reading
`now`: true iff `s` was retransmitted to `origin` within the last `retxCooldown` seconds. -/
def onRetxCooldown (retxCooldown : K) (rec : List (ℕ × K)) (now : K) (s : ℕ) : Bool :=
  rec.any fun e => decide (e.1 = s ∧ now - e.2 ≤ retxCooldown)

/-- Record an ARQ retransmission of block `s` at sender reading `now`, keeping `≤ cap` entries. -/
def recordRetx (cap : ℕ) (rec : List (ℕ × K)) (s : ℕ) (now : K) : List (ℕ × K) :=
  pushBounded cap (s, now) (rec.filter fun e => !decide (e.1 = s))

/-- **Feedback at the sender (`receiveFeedback`):** keeps, for each reported speaker, the
cumulative statistics with the larger `total` (reports may arrive out of order; the round
`_fbEpoch` of a report does not matter), and when sender-paced
(`3 * tick / 4` since last `.audioRetx` send to `origin`) emits earliest non-stale missing blocks
off per-block cooldown (`retxCooldown`) up to `p.arqBatchCap` on the `.audioRetx` lane. -/
def receiveFeedback (cfg : ToldConfig H R K) (p : ProtocolParams K) (origin : H)
    (st : HostState H R K) (now : K) (_fbEpoch : ℕ) (missing : List ℕ)
    (stats : List (Fin R × SpeakerStats)) :
    HostState H R K × List (H × Msg H R K × ℕ × ℕ) :=
  let nextStats := stats.foldl (fun acc x =>
    if (acc x.1).total ≤ x.2.total then Function.update acc x.1 x.2 else acc) st.epochStats
  let st1 := { st with epochStats := nextStats }
  let qAll := sortNat missing.dedup
  let info := syncFor cfg p st1 origin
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
  let paced := (st.log .audioRetx origin).all fun x => decide (3 * p.tick / 4 ≤ now - x.1)
  let res := if paced then qAll.foldl step ([], st.lastRetx origin) else ([], st.lastRetx origin)
  ({ st1 with lastRetx := Function.update st1.lastRetx origin res.2 }, res.1)

/-- **Message arrival (`stepReceived`):** keeps the newest ping of each peer; processes pongs with
1-RTT bootstrap; preserves relayed `EdgeEst.refTime` verbatim (never overwriting with `now`);
applies sync monotonically; credits recovered audio blocks; and serves immediate batch ARQ on
feedback. -/
def stepReceived (toNat : K → ℕ) (cfg : ToldConfig H R K) (p : ProtocolParams K) (h : H)
    (st : HostState H R K) (now : K) (origin : H) (contents : Msg H R K) (brought : List ℕ)
    (stamp : K) : Outcome H R K :=
  let st0 := { st with held := addHeld p.cacheCap st.held brought }
  match contents with
  | .ping t1 =>
      -- A ping is not answered at once. The host keeps the newest ping of each peer, by the
      -- reading of the peer, and answers it at its timer events. A burst of old pings then costs
      -- no pong, and the newest ping is never left without an answer.
      ⟨if (st0.pend origin).all fun x => decide (x.1 < t1)
        then { st0 with pend := Function.update st0.pend origin (some (t1, stamp)) } else st0,
        [], [], []⟩
  | .pong t1 t2 t3 =>
      let res := receivePong cfg p h origin st0 now ⟨t1, t2, t3, stamp⟩
      ⟨res.1, res.2, [], []⟩
  | .edgeReport peer e =>
      -- The reporter dates its estimate by its own clock. The sender moves that reading to its
      -- own clock with its own estimate of the reporter's offset, never to after `now`, and keeps
      -- the estimate only when it is not older than the one it holds for the pair.
      let ref := min now (e.refTime
        - ((edgeLookup st0.edges cfg.sender origin).map fun eo => eo.offsetAt now).getD 0)
      if h = cfg.sender ∧ origin ≠ peer ∧ peer ≠ cfg.sender ∧ 0 < e.minRtt
          ∧ (edgeLookup st0.edges cfg.sender origin).isSome
          ∧ ((edgeLookup st0.edges origin peer).all fun old => decide (old.refTime ≤ ref)) then
        let edges := setEdge st0.edges origin peer ⟨e.off, e.slope, ref, e.minRtt⟩
        ⟨{ st0 with edges, blue := blueSolve cfg p edges now, blueRef := now }, [], [], []⟩
      else ⟨st0, [], [], []⟩
  | .sync info => ⟨if h = cfg.sender then st0 else applySync st0 info, [], [], []⟩
  | .audio seq first capRead tgtLat _ info =>
      if h = cfg.sender then ⟨st0, [], [], []⟩
      else
        let res := receiveAudio toNat cfg p h (applySync st0 info) now seq first capRead tgtLat
          brought
        ⟨res.1, res.2, [], []⟩
  | .feedback fbEpoch missing stats =>
      if h = cfg.sender then
        let res := receiveFeedback cfg p origin st0 now fbEpoch missing stats
        ⟨res.1, [], res.2, []⟩
      else ⟨st0, [], [], []⟩

/-- **Periodic timer (`stepTimer`):** pings every peer on the dedicated `.ping` lane and answers
the newest ping of every peer on the `.pong` lane; at the sender
prunes stale edges, solves precision-weighted Graph-BLUE, ends round `epochId` once the blocks
captured since it began last `(epochId + 1) * adaptTime` at the nominal rate (then choosing
`levels` by `chooseCumLevels` for the blocks captured and the statistics reported so far), and
broadcasts
`.sync`; at non-senders reports the estimates of the links to the other hosts, dated by the
host's own clock (once `ready`), and sends the cumulative statistics on `.timerFeedback`. -/
def stepTimer (cfg : ToldConfig H R K) (p : ProtocolParams K) (h : H) (st : HostState H R K)
    (now : K) : Outcome H R K :=
  let pings := (cfg.peers h).map fun d => (d, Msg.ping now)
  let pongs := (cfg.peers h).filterMap fun d =>
    (st.pend d).map fun x => (d, Msg.pong x.1 x.2 now)
  if h = cfg.sender then
    let activeEdges := freshEdges p.adaptTime now st.edges
    let epochDone := decide (0 < st.capCount
      ∧ ((st.epochId + 1 : ℕ) : K) * p.adaptTime
        ≤ ((st.capCount - st.epochCap : ℕ) : K) * cfg.blockDur)
    let newLevels := if epochDone
      then chooseCumLevels cfg p st.capCount st.epochStats else st.levels
    let st1 := { st with
      edges := activeEdges, blue := blueSolve cfg p activeEdges now, blueRef := now
      epochId := if epochDone then st.epochId + 1 else st.epochId
      epochStart := if epochDone then now else st.epochStart
      epochCap := if epochDone then st.capCount else st.epochCap
      levels := newLevels }
    ⟨st1, pings ++ (cfg.remotes.map fun d => (d, Msg.sync (syncFor cfg p st1 d))) ++ pongs,
      [], []⟩
  else
    let reports := if st.ready then
        (cfg.peers h).filterMap fun d =>
          if d = cfg.sender then none else (peerEdge p now (st.probes d)).map fun e =>
            (cfg.sender, Msg.edgeReport d e)
      else []
    let spks := cfg.speakersOn h
    let hasStats := spks.any fun r => 0 < (st.epochStats r).total
    let fb := if !hasStats ∧ st.missing.isEmpty then []
      else [(cfg.sender, Msg.feedback st.epochId st.missing
        (spks.map fun r => (r, st.epochStats r)))]
    ⟨st, pings ++ reports ++ fb ++ pongs, [], []⟩

/-- Budget of each dedicated lane per link per window, in messages and frames. -/
def laneBudget (_cfg : ToldConfig H R K) (p : ProtocolParams K) : Lane → ℕ × ℕ
  | .ping => (p.pingMsgs, 0)
  | .pong => (p.pongMsgs, 0)
  | .report => (p.reportMsgs, 0)
  | .timerFeedback => (p.fbMsgs, 0)
  | .audioFresh => (p.freshMsgs, p.freshFrames)
  | .audioRetx => (p.retxMsgs, p.retxFrames)

/-- **One event of host `h` (`stepHost`):** initializes `epochStart` on the first event, runs the
event handler, enforces sender-only audio symbols, gates every send through `gateSends`, and snaps
timers onto the clock-aligned `tick` grid. -/
def stepHost (toNat : K → ℕ) (floorInt : K → ℤ) (cfg : ToldConfig H R K) (p : ProtocolParams K)
    (h : H) (st : HostState H R K) (e : HostEvent H R K) : HostState H R K × HostAction H R K :=
  let stInit := if st.ticking then st else { st with epochStart := e.reading }
  let o : Outcome H R K :=
    match e.obs with
    | .handed frames reported => stepHanded cfg p h stInit e.reading frames reported
    | .asked r outputs reported => stepAsked toNat cfg p h stInit e.reading r outputs reported
    | .received origin contents brought stamp =>
        stepReceived toNat cfg p h stInit e.reading origin contents brought stamp
    | .timer => stepTimer cfg p h stInit e.reading
  let audio := if h = cfg.sender then o.audio else []
  let cands := audio.map (fun a => (a.1, a.2.1, some a.2.2))
    ++ o.ctrl.map fun c => (c.1, c.2, none)
  let gated := gateSends (laneBudget cfg p) (fun s => if s.isSome then cfg.capBlock else 0)
    cfg.rateBound e.reading o.state.log cands
  let tick := (match e.obs with | .timer => true | _ => false) || !o.state.ticking
  ({ o.state with
      log := gated.1
      ticking := true },
    ⟨gated.2, if tick then [nextTimer floorInt p.tick e.reading] else [], o.plays⟩)

/-- State and action after a host's events. -/
def runHostStep (toNat : K → ℕ) (floorInt : K → ℤ) (cfg : ToldConfig H R K)
    (p : ProtocolParams K) (h : H) (view : List (HostEvent H R K)) :
    HostState H R K × HostAction H R K :=
  view.foldl (fun acc e => stepHost toNat floorInt cfg p h acc.1 e)
    (HostState.init cfg, ⟨[], [], []⟩)

/-- State after a host's events. -/
def runHost (toNat : K → ℕ) (floorInt : K → ℤ) (cfg : ToldConfig H R K) (p : ProtocolParams K)
    (h : H) (view : List (HostEvent H R K)) : HostState H R K :=
  (runHostStep toNat floorInt cfg p h view).1

end Handlers

/-! ## Algebraic properties of piecewise grid, suffix sums, and cumulative ERM -/

section GridAndErmProps

/-- `latencyGrid` equals `PiecewiseGrid.piecewiseGrid` definitionally. -/
theorem latencyGrid_eq_piecewiseGrid [Field K] [LinearOrder K] (maxLat : K)
    (j : Fin (gridSteps + 1)) : latencyGrid maxLat j = piecewiseGrid maxLat j := rfl

/-- Bottom point of `latencyGrid` is `0`. -/
theorem latencyGrid_zero [Field K] [LinearOrder K] (maxLat : K) : latencyGrid maxLat 0 = 0 :=
  piecewiseGrid_zero maxLat

/-- Top point of `latencyGrid` is `maxLat`. -/
theorem latencyGrid_last [Field K] [LinearOrder K] [IsStrictOrderedRing K] (maxLat : K) :
    latencyGrid maxLat (Fin.last gridSteps) = maxLat :=
  piecewiseGrid_last maxLat

/-- `latencyGrid` is monotone for `0 ≤ maxLat`. -/
theorem latencyGrid_mono [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {maxLat : K} (hmax : 0 ≤ maxLat) : Monotone (latencyGrid maxLat) :=
  piecewiseGrid_mono hmax

/-- `SpeakerStats.recordRecovered` preserves `counts.length`. -/
theorem recordRecovered_counts_length [Field K] [LinearOrder K] (maxLat : K) (s : SpeakerStats)
    (d : K) : (s.recordRecovered maxLat d).counts.length = s.counts.length := by
  unfold SpeakerStats.recordRecovered
  cases bucketIdx maxLat d <;> simp

/-- `SpeakerStats.recordUnrecovered` preserves `counts.length`. -/
theorem recordUnrecovered_counts_length (s : SpeakerStats) :
    s.recordUnrecovered.counts.length = s.counts.length := rfl

/-- Recording a recovered delay `d` increments `lateCount j` iff `latencyGrid maxLat j < d`. -/
theorem recordRecovered_lateCount [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {maxLat : K} (hmax : 0 ≤ maxLat) {s : SpeakerStats} (hlen : s.counts.length = gridSteps + 1)
    (d : K) (j : Fin (gridSteps + 1)) :
    (s.recordRecovered maxLat d).lateCount j
      = s.lateCount j + if latencyGrid maxLat j < d then 1 else 0 := by
  unfold SpeakerStats.recordRecovered
  cases hb : bucketIdx maxLat d with
  | none =>
      have hgt : maxLat < d := by
        have hnone := List.find?_eq_none.1 hb (Fin.last gridSteps) (List.mem_finRange _)
        rw [decide_eq_true_iff, not_le, latencyGrid_last] at hnone
        exact hnone
      have hlj : latencyGrid maxLat j < d :=
        lt_of_le_of_lt (by simpa [latencyGrid_last] using latencyGrid_mono hmax (Fin.le_last j)) hgt
      simp only [SpeakerStats.lateCount, SpeakerStats.recoveredAbove, SpeakerStats.countAt, hlj,
        ↓reduceIte]
      omega
  | some b =>
      unfold bucketIdx at hb
      have hle_b : d ≤ latencyGrid maxLat b := by simpa using List.find?_some hb
      have hmin : ∀ k : Fin (gridSteps + 1), k < b → latencyGrid maxLat k < d := by
        intro k hk
        have hne := List.find?_eq_some_iff_append.1 hb
        rcases hne with ⟨_, xs, ys, hsplit, hpre⟩
        have hkx : k ∈ xs := by
          have hk_lt : k.val < (List.finRange (gridSteps + 1)).length := by
            rw [List.length_finRange]; exact k.isLt
          have hk_get : (List.finRange (gridSteps + 1))[k.val]'hk_lt = k := by simp
          have hxs_len : xs.length = b.val := by
            have hidx := congrArg (List.idxOf b) hsplit
            have hb_not_xs : b ∉ xs := fun hbx => by
              have h1 := hpre b hbx
              simp [hle_b] at h1
            rw [List.idxOf_finRange, List.idxOf_append_of_notMem hb_not_xs,
              List.idxOf_cons_self] at hidx
            omega
          have hget := congrArg (fun l => l[k.val]?) hsplit
          rw [List.getElem?_eq_getElem hk_lt, hk_get,
            List.getElem?_append_left (by omega),
            List.getElem?_eq_getElem (by omega)] at hget
          exact Option.some.inj hget ▸ List.getElem_mem (by omega)
        have hlt := hpre k hkx
        simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_le] at hlt
        exact hlt
      have hiff : latencyGrid maxLat j < d ↔ j < b := by
        constructor
        · intro hlt
          by_contra hnb
          have hbj : b ≤ j := not_lt.1 hnb
          exact not_lt.2 (hle_b.trans (latencyGrid_mono hmax hbj)) hlt
        · exact hmin j
      have hrec : ({ s with
          counts := s.counts.set b.val (s.counts.getD b.val 0 + 1)
          total := s.total + 1 } : SpeakerStats).recoveredAbove j
          = s.recoveredAbove j + if j < b then 1 else 0 := by
        unfold SpeakerStats.recoveredAbove SpeakerStats.countAt
        have hterm : ∀ k : Fin (gridSteps + 1),
            (if j < k then (s.counts.set b.val (s.counts.getD b.val 0 + 1)).getD k.val 0 else 0)
            = (if j < k then s.counts.getD k.val 0 else 0)
              + (if k = b then (if j < b then 1 else 0) else 0) := by
          intro k
          by_cases hkb : k = b
          · subst hkb
            have hset : (s.counts.set k.val (s.counts.getD k.val 0 + 1)).getD k.val 0
                = s.counts.getD k.val 0 + 1 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]
              rfl
            rw [hset]; split_ifs <;> omega
          · have hne : k.val ≠ b.val := fun h => hkb (Fin.ext h)
            have hset : (s.counts.set b.val (s.counts.getD b.val 0 + 1)).getD k.val 0
                = s.counts.getD k.val 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne),
                ← List.getD_eq_getElem?_getD]
            rw [hset]; simp [hkb]
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
      simp only [SpeakerStats.lateCount, hrec, hiff]
      omega

/-- Recording an unrecovered block increases `lateCount j` by `1` at every grid point `j`. -/
theorem recordUnrecovered_lateCount (s : SpeakerStats) (j : Fin (gridSteps + 1)) :
    s.recordUnrecovered.lateCount j = s.lateCount j + 1 := by
  simp only [SpeakerStats.recordUnrecovered, SpeakerStats.lateCount, SpeakerStats.recoveredAbove,
    SpeakerStats.countAt]
  omega

/-- On a single valid exchange, `oneWayMinEst` yields exact 1-RTT instant bootstrap with `slope = 0`
and `off = x.offsetEst`. -/
theorem oneWayMinEst_singleton [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {maxReplyLag rttFloor now tCut : K} {x : EdgeObs K}
    (hvalid : 0 ≤ x.replyLag ∧ x.replyLag ≤ maxReplyLag ∧ 0 < x.rtt) :
    ∃ e, oneWayMinEst maxReplyLag rttFloor now tCut [x] = some e
      ∧ e.off = x.offsetEst ∧ e.slope = 0 ∧ (0 < rttFloor → 0 < e.minRtt) := by
  have hv : validExchanges maxReplyLag [x] = [x] := by simp [validExchanges, hvalid]
  unfold oneWayMinEst
  rw [hv]
  simp only [List.argmin_singleton]
  by_cases h1 : tCut ≤ x.sendTime
  · have hfilt : ([x].filter fun y => decide (tCut ≤ y.sendTime)) = [x] := by simp [h1]
    rw [hfilt, List.argmin_singleton, List.argmin_singleton]
    dsimp only
    split_ifs with h2
    · refine ⟨⟨(edgeFwdDelay x - edgeBwdDelay x) / 2, 0, now,
          max rttFloor (edgeFwdDelay x + edgeBwdDelay x)⟩, rfl, ?_, rfl,
          fun hfl => lt_of_lt_of_le hfl (le_max_left _ _)⟩
      unfold edgeFwdDelay edgeBwdDelay EdgeObs.offsetEst; ring
    · exact ⟨⟨x.offsetEst, 0, x.midTime, x.rtt⟩, rfl, rfl, rfl, fun _ => hvalid.2.2⟩
  · have hfilt : ([x].filter fun y => decide (tCut ≤ y.sendTime)) = [] := by simp [h1]
    rw [hfilt, List.argmin_nil]
    exact ⟨⟨x.offsetEst, 0, x.midTime, x.rtt⟩, rfl, rfl, rfl, fun _ => hvalid.2.2⟩

/-- Any list holding at least one valid exchange yields `some` under `oneWayMinEst`. -/
theorem oneWayMinEst_isSome [Field K] [LinearOrder K]
    {maxReplyLag rttFloor now tCut : K} {xs : List (EdgeObs K)} {c : EdgeObs K}
    (hc : c ∈ xs) (hvalid : 0 ≤ c.replyLag ∧ c.replyLag ≤ maxReplyLag ∧ 0 < c.rtt) :
    (oneWayMinEst maxReplyLag rttFloor now tCut xs).isSome = true := by
  have hmem : c ∈ validExchanges maxReplyLag xs :=
    List.mem_filter.2 ⟨hc, decide_eq_true hvalid⟩
  unfold oneWayMinEst
  cases harg : (validExchanges maxReplyLag xs).argmin EdgeObs.rtt with
  | none => exact absurd (List.argmin_eq_none.1 harg) (List.ne_nil_of_mem hmem)
  | some best =>
      simp only [harg]
      cases ((validExchanges maxReplyLag xs).filter
          fun x => decide (tCut ≤ x.sendTime)).argmin edgeFwdDelay <;>
        cases ((validExchanges maxReplyLag xs).filter
          fun x => decide (tCut ≤ x.sendTime)).argmin edgeBwdDelay <;>
        try rfl
      dsimp only; split_ifs <;> rfl

/-- `oneWayMinEst` always outputs `slope = 0` and positive `minRtt` whenever `0 < rttFloor`. -/
theorem oneWayMinEst_slope_and_minRtt_pos [Field K] [LinearOrder K]
    {maxReplyLag rttFloor now tCut : K} (hfl : 0 < rttFloor)
    {xs : List (EdgeObs K)} {e : EdgeEst K}
    (he : oneWayMinEst maxReplyLag rttFloor now tCut xs = some e) :
    e.slope = 0 ∧ 0 < e.minRtt := by
  unfold oneWayMinEst at he
  cases harg : (validExchanges maxReplyLag xs).argmin EdgeObs.rtt with
  | none => simp [harg] at he
  | some best =>
      simp only [harg] at he
      have hpos : 0 < best.rtt :=
        (of_decide_eq_true (List.mem_filter.1 (List.argmin_mem harg)).2).2.2
      cases h1 : ((validExchanges maxReplyLag xs).filter
          fun x => decide (tCut ≤ x.sendTime)).argmin edgeFwdDelay <;>
        cases h2 : ((validExchanges maxReplyLag xs).filter
          fun x => decide (tCut ≤ x.sendTime)).argmin edgeBwdDelay <;>
        simp only [h1, h2] at he
      all_goals
        try (simp only [Option.some.injEq] at he; subst he; exact ⟨rfl, hpos⟩)
      split_ifs at he <;> simp only [Option.some.injEq] at he <;> subst he
      · exact ⟨rfl, lt_of_lt_of_le hfl (le_max_left _ _)⟩
      · exact ⟨rfl, hpos⟩

private theorem suffixStrictSums_aux (l : List ℕ) :
    let res := l.foldr (fun c (acc : ℕ × List ℕ) => (acc.1 + c, acc.1 :: acc.2)) (0, [])
    res.1 = l.sum ∧ res.2.length = l.length
      ∧ ∀ k : ℕ, k < l.length → res.2.getD k 0 = (l.drop (k + 1)).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rcases ih with ⟨hsum, hlen, hget⟩
    simp only [List.foldr_cons, List.sum_cons, List.length_cons]
    refine ⟨by omega, by omega, fun k hk => ?_⟩
    cases k with
    | zero => simpa [List.getD_cons_zero] using hsum
    | succ k' =>
      simpa [List.getD_cons_succ, List.drop_succ_cons] using hget k' (by omega)

/-- `suffixStrictSums` matches `SpeakerStats.recoveredAbove` for length `gridSteps + 1`. -/
theorem suffixStrictSums_getD_eq (s : SpeakerStats) (hlen : s.counts.length = gridSteps + 1)
    (j : Fin (gridSteps + 1)) :
    (suffixStrictSums s.counts).getD j.val 0 = s.recoveredAbove j := by
  have hdrop : (suffixStrictSums s.counts).getD j.val 0 = (s.counts.drop (j.val + 1)).sum :=
    (suffixStrictSums_aux s.counts).2.2 j.val (by omega)
  rw [hdrop]
  unfold SpeakerStats.recoveredAbove SpeakerStats.countAt
  have hsum_list : ∀ (n : ℕ) (l : List ℕ), l.length = n → ∀ m : ℕ,
      (l.drop (m + 1)).sum = ∑ k : Fin n, if m < k.val then l.getD k.val 0 else 0 := by
    intro n l; induction l generalizing n with
    | nil => intro hn m; subst hn; simp
    | cons a tl ih =>
      intro hn m
      cases n with
      | zero => simp at hn
      | succ n' =>
        have htl : tl.length = n' := by simpa using hn
        rw [Fin.sum_univ_succ]
        cases m with
        | zero =>
          simp only [List.drop_succ_cons, List.drop_zero, Fin.val_zero, Nat.lt_irrefl, ↓reduceIte,
            zero_add, Fin.val_succ, Nat.zero_lt_succ, List.getD_cons_succ]
          have h0 : tl.sum = ∑ k : Fin n', tl.getD k.val 0 := by
            have hof : tl = List.ofFn (fun k : Fin n' => tl.getD k.val 0) :=
              List.ext_getElem (by simp [htl]) fun i hi _ => by
                simp [List.getD_eq_getElem?_getD, hi]
            conv_lhs => rw [hof]
            rw [List.sum_ofFn]
          exact h0
        | succ m' =>
          simp only [List.drop_succ_cons, Fin.val_zero, Nat.not_lt_zero, ↓reduceIte, zero_add,
            Fin.val_succ, Nat.succ_lt_succ_iff, List.getD_cons_succ]
          exact ih n' htl m'
  exact hsum_list (gridSteps + 1) s.counts hlen j.val

/-- Adding a `j`-independent per-speaker constant `shift r` to `cost r m j` leaves `coupledIdx`
identically unchanged. -/
theorem coupledIdx_add_const {α : Type*} [AddCommMonoid α] [LinearOrder α]
    [AddLeftStrictMono α] {R K : ℕ}
    (cost : Fin R → Fin (K + 1) → Fin (K + 1) → α) (shift : Fin R → α) :
    coupledIdx (fun r m j => cost r m j + shift r) = coupledIdx cost := by
  have hbest : ∀ m r,
      bestLevelIdx (fun r m j => cost r m j + shift r) m r = bestLevelIdx cost m r := fun m r =>
    argminFin_comp (fun x => x + shift r)
      (fun _ _ h => by simpa only [add_comm _ (shift r)] using add_lt_add_right h (shift r))
      (cost r m)
  have hcentre : ∀ m,
      centreCost (fun r m j => cost r m j + shift r) m = centreCost cost m + ∑ r, shift r :=
    fun m => by simp only [centreCost, hbest, Finset.sum_add_distrib]
  have hc : bestCentreIdx (fun r m j => cost r m j + shift r) = bestCentreIdx cost := by
    unfold bestCentreIdx
    rw [show centreCost (fun r m j => cost r m j + shift r) =
      fun m => centreCost cost m + ∑ r, shift r from funext hcentre]
    exact argminFin_comp (fun x => x + ∑ r, shift r)
      (fun _ _ h => by simpa only [add_comm _ (∑ r, shift r)] using add_lt_add_right h _) _
  unfold coupledIdx; rw [hc]; funext r; exact hbest _ r

/-- **Algebraic non-censoring / ratchet-invariance theorem (`empMissRate_unrecovered_invariant`):**
1. At every grid point `j`, `empMissRate s j` decomposes as a `j`-independent constant
   `unrecovered / total` plus the recovered-tail fraction `recoveredAbove j / total`.
2. Consequently, `coupledIdx` over `epochLevelCost` is **identically unchanged** if `unrecovered`
   is zeroed out in the numerator (holding `total` fixed): unrecovered outages can NEVER ratchet
   the ERM minimizer toward `maxLat`. -/
theorem empMissRate_unrecovered_invariant [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (cfg : ToldConfig H R K) (p : ProtocolParams K) (stats : Fin R → SpeakerStats) :
    (∀ r j, (stats r).empMissRate (K := K) j
        = (if (stats r).total = 0 then 0 else ((stats r).unrecovered : K) / ((stats r).total : K))
          + (if (stats r).total = 0 then 0
              else ((stats r).recoveredAbove j : K) / ((stats r).total : K)))
      ∧ coupledIdx (epochLevelCost cfg p stats)
        = coupledIdx (epochLevelCost cfg p fun r =>
            { stats r with unrecovered := 0 }) := by
  have hdecomp : ∀ (s : SpeakerStats) (j : Fin (gridSteps + 1)),
      s.empMissRate (K := K) j
        = (if s.total = 0 then 0 else (s.unrecovered : K) / (s.total : K))
          + (if s.total = 0 then 0 else (s.recoveredAbove j : K) / (s.total : K)) := by
    intro s j
    unfold SpeakerStats.empMissRate SpeakerStats.lateCount
    split_ifs
    · simp
    · push_cast; rw [add_div]
  refine ⟨fun r j => hdecomp (stats r) j, ?_⟩
  let shift : Fin R → K := fun r =>
    (p.weights.missed + p.weights.discontinuities)
      * (if (stats r).total = 0 then 0 else ((stats r).unrecovered : K) / ((stats r).total : K))
  have hcost : epochLevelCost cfg p stats =
      fun r m j => epochLevelCost cfg p (fun r => { stats r with unrecovered := 0 }) r m j
        + shift r := by
    funext r m j
    have h0 : ({ stats r with unrecovered := 0 } : SpeakerStats).empMissRate (K := K) j =
        if (stats r).total = 0 then 0
        else ((stats r).recoveredAbove j : K) / ((stats r).total : K) := by
      unfold SpeakerStats.empMissRate SpeakerStats.lateCount
      simp only [Nat.zero_add]
      rfl
    simp only [epochLevelCost, epochDelayCost, hdecomp (stats r) j, h0, shift]
    ring
  rw [hcost]
  exact coupledIdx_add_const _ shift

/-- `chooseEpochLevels` matches `coupledIdx (epochLevelCost ...)` whenever every speaker's bucket
list has length `gridSteps + 1`. -/
theorem chooseEpochLevels_eq_coupledIdx [Field K] [LinearOrder K]
    (cfg : ToldConfig H R K) (p : ProtocolParams K) (stats : Fin R → SpeakerStats)
    (hlen : ∀ r, (stats r).counts.length = gridSteps + 1) :
    chooseEpochLevels cfg p stats =
      fun r => latencyGrid p.maxLat (coupledIdx (epochLevelCost cfg p stats) r) := by
  unfold chooseEpochLevels
  dsimp only
  have htab : epochLevelCostFromTab cfg p stats (fun r => suffixStrictSums (stats r).counts) =
      epochLevelCost cfg p stats := by
    funext r m j
    simp only [epochLevelCostFromTab, epochLevelCost, epochDelayCost, SpeakerStats.empMissRate,
      SpeakerStats.lateCount, suffixStrictSums_getD_eq (stats r) (hlen r) j]
  rw [htab]
  split_ifs with hs
  · funext r
    have hconst : ∀ m, epochLevelCost cfg p stats r m = epochLevelCost cfg p stats r 0 := by
      intro m; funext j; simp only [epochLevelCost, hs, zero_mul]
    unfold coupledIdx bestLevelIdx
    rw [hconst]
  · rfl

end GridAndErmProps

/-! ## Kernel-checked runs over `ℚ` -/

/-- Floor of a rational, clamped at zero. -/
def ratFloor (q : ℚ) : ℕ := if q ≤ 0 then 0 else q.num.toNat / q.den

/-- Integer floor of a rational. -/
def ratFloorInt (q : ℚ) : ℤ := q.floor

/-- Scale-normalized integer square root on `ℚ`, giving 20 bits of relative accuracy without Newton
denominator blowup. -/
def ratSqrt (q : ℚ) : ℚ :=
  if q ≤ 0 then 0 else
    let e : ℤ := (Nat.log2 q.num.toNat : ℤ) - (Nat.log2 q.den : ℤ)
    let h : ℤ := e / 2
    let k : ℤ := 20 - h
    let scaled : ℚ := if 0 ≤ k then q * ((2 ^ (2 * k.toNat) : ℕ) : ℚ)
      else q / ((2 ^ (2 * (-k).toNat) : ℕ) : ℚ)
    let r : ℚ := (Nat.sqrt (ratFloor scaled) : ℚ)
    if 0 ≤ k then r / ((2 ^ k.toNat : ℕ) : ℚ)
    else r * ((2 ^ (-k).toNat : ℕ) : ℚ)

/-- **Kernel-checked 1-RTT instant clock bootstrap & playout smoke test (`stepHost_rat_smoke`):**
1. A SINGLE pong (`1 RTT`, `t = 0.2 s`) immediately produces `blue true = (9 / 10, 0)` and emits
   a ready `.sync` message (NO 20 s startup mute!).
2. Delivering that 1-RTT `.sync` + audio block to remote host `true` immediately enables playback
   on the very first block request, while an un-synced host still mutes (`muted.2.plays = []`).
3. A second pong 21 s later seamlessly upgrades to two-window tracking with zero residual.
4. An `.edgeReport` about the sender's own link is ignored: the sender measures that itself.
5. Sender's own speaker plays via LQR + pause-gated device filter, and `deriveLqrGains` produces
   gains strictly inside `(0, 1)`. -/
theorem stepHost_rat_smoke :
    let cfg : ToldConfig Bool 2 ℚ :=
      { rate := 100, sender := false, host := fun r => decide (r = 0), device := fun r => r,
        messages := 200, frames := 1000, devBlockSize := fun _ => 4, capBuffer := 2,
        speakerLead := fun _ => 1 / 10, targetLatency := 1 / 20, rateBound := 1001 / 1000,
        reportOutlierCap := 1 / 20, pairShape := fun _ _ => 0 }
    let p := deriveProtocolParams ratFloor ratSqrt cfg 1 ⟨1, 1, 0, 100, 10, 0⟩ (1 / 100) 30
    let block : HostEvent Bool 2 ℚ :=
      ⟨1, .handed [(0, 1 / 20), (1, 1 / 20), (2, 1 / 20), (3, 1 / 20)] 1⟩
    let handover := runHostStep ratFloor ratFloorInt cfg p false [block]
    let pong := runHostStep ratFloor ratFloorInt cfg p true
      [⟨2, .received false (.ping 1) [] (3 / 2)⟩, ⟨21 / 10, .timer⟩]
    let oneRtt := runHostStep ratFloor ratFloorInt cfg p false
      [⟨1 / 5, .received true (.pong 0 1 1) [] (1 / 5)⟩]
    let twoWin := runHostStep ratFloor ratFloorInt cfg p false
      [⟨1 / 5, .received true (.pong 0 1 1) [] (1 / 5)⟩,
       ⟨106 / 5, .received true (.pong 21 22 22) [] (106 / 5)⟩]
    let syncInfo : SyncInfo 2 ℚ := ⟨9 / 10, 0, 1 / 5, [(0, 1 / 20)], 0, true⟩
    let remotePlay := runHostStep ratFloor ratFloorInt cfg p true
      [⟨19 / 10, .received false (.audio 0 0 1 (1 / 20) true syncInfo) [0, 1, 2, 3] (19 / 10)⟩,
       ⟨2, .asked 0 [0, 1, 2, 3] (196 / 100)⟩]
    let muted := runHostStep ratFloor ratFloorInt cfg p true [⟨3, .asked 0 [0, 1, 2, 3] 3⟩]
    let own := runHostStep ratFloor ratFloorInt cfg p false
      [block, ⟨1, .asked 1 [0, 1, 2, 3] (53 / 50)⟩]
    let relay := runHostStep ratFloor ratFloorInt cfg p false
      [⟨50, .received true (.edgeReport false ⟨1 / 2, 0, 12, 1 / 100⟩) [] 50⟩]
    let posGains := deriveLqrGains ratSqrt ⟨1, 1, 0, 100, 10, 1⟩ 100
    handover.2.sends.map (fun s => (s.1, s.2.2)) = [(true, some (0, 0))]
      ∧ handover.1.held = [(0, 3)]
      ∧ pong.2.sends = [(false, .ping (21 / 10), none), (false, .pong 1 (3 / 2) (21 / 10), none)]
      ∧ oneRtt.1.blue true = (9 / 10, 0)
      ∧ (syncFor cfg p oneRtt.1 true).ready = true
      ∧ twoWin.1.blue true = (9 / 10, 0)
      ∧ remotePlay.1.ready = true
      ∧ remotePlay.2.plays ≠ []
      ∧ muted.2.plays = []
      ∧ own.2.plays = [(0, 1), (1, 201 / 100)]
      ∧ relay.1.edges = []
      ∧ 0 < posGains.1 ∧ posGains.1 < 1
      ∧ 0 < posGains.2 ∧ posGains.2 < 1 := by
  decide +kernel

/-- **Kernel-checked cumulative level choice (`cumulative_levels_rat_check`).** One speaker, a
block of `40 ms`, a late block costing `400`, and holding a level of `L` seconds costing `40 L`
for each block. The statistics `s` are ten blocks with delay `60 ms` and one with delay `1 s`.
1. For `10` blocks captured the choice is `1 s` (`400 ≤ 24 + 400`); for `11` it is `60 ms`
   (`26.4 + 400 < 440`); for `2000` it is `0` (`4400 < 4800 + 400`): the weight of the recorded
   late blocks is fixed while the cost of holding grows with the blocks captured.
2. `stepTimer` ends round `0` once `10` blocks hold `adaptTime = 2 / 5` of audio and chooses
   `1 s`, keeps the statistics, does not end round `1` with `11` blocks, and ends it with `30`
   blocks, of which the `20` captured in round `1` hold `2 * adaptTime`, choosing `60 ms`.
3. A receiver that learns of a later round keeps its statistics (`applySync`), and the sender
   takes the statistics of a report whatever its round (`receiveFeedback`). -/
theorem cumulative_levels_rat_check :
    let cfg : ToldConfig Unit 1 ℚ :=
      { rate := 100, sender := (), host := fun _ => (), device := fun r => r,
        messages := 200, frames := 1000, devBlockSize := fun _ => 4, capBuffer := 2,
        speakerLead := fun _ => 1 / 10, targetLatency := 1 / 20, rateBound := 1001 / 1000,
        reportOutlierCap := 1 / 20, pairShape := fun _ _ => 0 }
    let p := deriveProtocolParams ratFloor ratSqrt cfg 1 ⟨0, 1000, 0, 100, 0, 0⟩ (1 / 100) (2 / 5)
    let recN : ℕ → ℚ → SpeakerStats → SpeakerStats := fun n d s =>
      (List.replicate n d).foldl (SpeakerStats.recordRecovered p.maxLat) s
    let s := recN 1 1 (recN 10 (3 / 50) SpeakerStats.empty)
    let st0 : HostState Unit 1 ℚ :=
      { HostState.init cfg with ticking := true, capCount := 10, epochStats := fun _ => s }
    let rot1 := (stepTimer cfg p () st0 (2 / 5)).state
    let wait := (stepTimer cfg p () { rot1 with capCount := 11 } 1).state
    let rot2 := (stepTimer cfg p () { wait with capCount := 30 } (6 / 5)).state
    let info : SyncInfo 1 ℚ := ⟨0, 0, 0, [], 5, true⟩
    p.maxLat = 10
      ∧ chooseCumLevels cfg p 10 (fun _ => s) 0 = 1
      ∧ chooseCumLevels cfg p 11 (fun _ => s) 0 = 3 / 50
      ∧ chooseCumLevels cfg p 2000 (fun _ => s) 0 = 0
      ∧ rot1.levels 0 = 1 ∧ rot1.epochId = 1 ∧ rot1.epochStats 0 = s
      ∧ wait.levels 0 = 1 ∧ wait.epochId = 1
      ∧ rot2.levels 0 = 3 / 50 ∧ rot2.epochId = 2 ∧ rot2.epochStats 0 = s
      ∧ (applySync st0 info).epochId = 5 ∧ (applySync st0 info).epochStats 0 = s
      ∧ (receiveFeedback cfg p () (HostState.init cfg) 0 7 [] [(0, s)]).1.epochStats 0 = s := by
  decide +kernel

/-- **Kernel-checked multi-parity MDS-FEC, urgency-ordered batch ARQ, and per-block cooldown test
(`fec_arq_batch_rat_check`):**
1. With `3 / 2` audio headroom, `deriveProtocolParams` picks `fecK = 4` and `fecParities = 2`.
2. Completing group `0` (block `3`) emits systematic `(0, 3)` PLUS two distinct parity symbols
   `(0, 4)` and `(0, 5)` in `CodedTransport.fecGroup`.
3. Receiving `.feedback 0 [3, 0, 2, 1] []` at `t = 6/5` immediately retransmits all 4 missing blocks
   in ONE urgency-ordered batch `[(0, 0), (0, 1), (0, 2), (0, 3)]`.
4. A duplicate feedback `1 / 10` later (`< retxCooldown`) is suppressed by per-block cooldown
   (`arqDup.2.sends = []`), while a feedback `3 / 10` later (`> retxCooldown`) resends them. -/
theorem fec_arq_batch_rat_check :
    let cfg : ToldConfig Bool 2 ℚ :=
      { rate := 100, sender := false, host := fun r => decide (r = 0), device := fun r => r,
        messages := 200, frames := 1000, devBlockSize := fun _ => 4, capBuffer := 2,
        speakerLead := fun _ => 1 / 10, targetLatency := 1 / 20, rateBound := 1001 / 1000,
        reportOutlierCap := 1 / 20, pairShape := fun _ _ => 0 }
    let p := deriveProtocolParams ratFloor ratSqrt cfg 1 ⟨1, 1, 0, 100, 10, 0⟩ (1 / 100) 30
    let mkBlock : ℕ → HostEvent Bool 2 ℚ := fun b =>
      let t : ℚ := 1 + (b : ℚ) / 25
      let f := 4 * b
      ⟨t, .handed [(f, 1 / 20), (f + 1, 1 / 20), (f + 2, 1 / 20), (f + 3, 1 / 20)] t⟩
    let grp := runHostStep ratFloor ratFloorInt cfg p false
      [mkBlock 0, mkBlock 1, mkBlock 2, mkBlock 3]
    let arq := stepHost ratFloor ratFloorInt cfg p false grp.1
      ⟨6 / 5, .received true (.feedback 0 [3, 0, 2, 1] []) [] (6 / 5)⟩
    let arqDup := stepHost ratFloor ratFloorInt cfg p false arq.1
      ⟨13 / 10, .received true (.feedback 0 [3, 0, 2, 1] []) [] (13 / 10)⟩
    let arqLater := stepHost ratFloor ratFloorInt cfg p false arqDup.1
      ⟨3 / 2, .received true (.feedback 0 [3, 0, 2, 1] []) [] (3 / 2)⟩
    p.fecK.val = 4
      ∧ p.fecParities = 2
      ∧ grp.2.sends.map (fun s => (s.1, s.2.2))
          = [(true, some (0, 3)), (true, some (0, 4)), (true, some (0, 5))]
      ∧ arq.2.sends.map (fun s => (s.1, s.2.2))
          = [(true, some (0, 0)), (true, some (0, 1)),
             (true, some (0, 2)), (true, some (0, 3))]
      ∧ arqDup.2.sends = []
      ∧ arqLater.2.sends.map (fun s => (s.1, s.2.2))
          = [(true, some (0, 0)), (true, some (0, 1)),
             (true, some (0, 2)), (true, some (0, 3))] := by
  decide +kernel

end Unisono.Solutions.Adaptive

/-! ## The coded solution over `ℝ` -/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 Unisono.Solutions.Optimal.ExactLaplacian

variable {H : Type} {R : ℕ}

/-- What the algorithm is told by model `m` (including told split shapes `m.pairShape`). -/
def ToldConfig.ofTold (m : Told H R) : ToldConfig H R ℝ :=
  { rate := m.rate, sender := m.sender, host := m.host, device := m.device
    messages := m.messages, frames := m.frames, devBlockSize := m.devBlockSize
    capBuffer := m.captureBuffer
    speakerLead := m.speakerLead, targetLatency := m.targetLatency
    rateBound := Real.exp m.clockTolerance, reportOutlierCap := m.reportOutlierCap
    pairShape := m.pairShape }

/-- The six weights of the objective as reals. -/
def ObjectiveWeights.ofWeights (c : Weights) : ObjectiveWeights ℝ :=
  ⟨c.sync, c.latency, c.tracking, c.missed, c.discontinuities, c.roughness⟩

/-- `latencyGrid` over `ℝ` equals `PiecewiseGrid.piecewiseGrid`. -/
theorem latencyGrid_eq_piecewiseGrid_real (maxLat : ℝ) (j : Fin (gridSteps + 1)) :
    latencyGrid maxLat j = piecewiseGrid maxLat j := rfl

/-- **Exact equivalence of derived LQR gains over `ℝ`** (`deriveLqrGains_real_eq`). -/
theorem deriveLqrGains_real_eq (c : Weights) (rate : ℝ) :
    deriveLqrGains Real.sqrt (ObjectiveWeights.ofWeights c) rate
      = (optGain c rate, optGainE c rate) := by
  set a := regParam c rate
  have ha : 0 < a := regParam_pos c rate
  have ha2 : (if 0 < (c.roughness : ℝ) ∧ 0 < (c.sync : ℝ) + (c.tracking : ℝ) ∧ 0 < rate
      then Real.sqrt (((c.sync : ℝ) + (c.tracking : ℝ)) / (c.roughness : ℝ)) / (rate * rate)
      else if 0 < (c.roughness : ℝ) ∧ 0 < rate
      then if 0 < (c.latency : ℝ)
        then min 1 ((c.latency : ℝ) / ((c.roughness : ℝ) * rate * rate))
        else 1 / (rate * rate)
      else 1) = a ^ 2 := by
    by_cases h : 0 < (c.roughness : ℝ) ∧ 0 < (c.sync : ℝ) + (c.tracking : ℝ) ∧ 0 < rate
    · have h' : 0 < (c.roughness : ℝ) ∧ 0 < timingWeight c ∧ 0 < rate := h
      dsimp only [a, regParam]
      rw [ite_eq_left h, ite_eq_left h', div_pow, Real.sq_sqrt (Real.sqrt_nonneg _), sq]
      rfl
    · have h' : ¬ (0 < (c.roughness : ℝ) ∧ 0 < timingWeight c ∧ 0 < rate) := h
      dsimp only [a, regParam]
      rw [ite_eq_right h, ite_eq_right h']
      by_cases h2 : 0 < (c.roughness : ℝ) ∧ 0 < rate
      · rw [ite_eq_left h2, ite_eq_left h2]
        by_cases h3 : 0 < (c.latency : ℝ)
        · rw [ite_eq_left h3, Real.sq_sqrt]
          exact le_min zero_le_one
            (div_nonneg h3.le (mul_nonneg (mul_nonneg h2.1.le h2.2.le) h2.2.le))
        · rw [ite_eq_right h3, Real.sq_sqrt]
          exact div_nonneg zero_le_one (mul_nonneg h2.2.le h2.2.le)
      · rw [ite_eq_right h2, ite_eq_right h2, one_pow]
  have hR : Real.sqrt (a ^ 4 + 16) ^ 2 = a ^ 4 + 16 := Real.sq_sqrt (by positivity)
  have hy_eq : (a ^ 2 + Real.sqrt (a ^ 2 * a ^ 2 + 16)) / 2
      = Unisono.Model.Regulation.modulusSum a := by
    unfold Unisono.Model.Regulation.modulusSum
    have h4 : a ^ 2 * a ^ 2 = a ^ 4 := by ring
    rw [h4]
  have hquad : Unisono.Model.Regulation.modulusSum a ^ 2
      - a ^ 2 * Unisono.Model.Regulation.modulusSum a - 4 = 0 := by
    unfold Unisono.Model.Regulation.modulusSum
    linear_combination (1 / 4 : ℝ) * hR
  have hay : a ^ 2 * Unisono.Model.Regulation.modulusSum a
      = Unisono.Model.Regulation.modulusSum a ^ 2 - 4 := by linarith only [hquad]
  have hy_pos : 0 < Unisono.Model.Regulation.modulusSum a := by
    unfold Unisono.Model.Regulation.modulusSum
    have h4 : 0 < Real.sqrt (a ^ 4 + 16) := Real.sqrt_pos.mpr (by positivity)
    nlinarith [sq_nonneg a]
  have hs_nonneg : 0 ≤ Unisono.Model.Regulation.modulusSum a ^ 2 - 4 := by
    rw [← hay]; exact mul_nonneg (sq_nonneg a) hy_pos.le
  have hs2 : Real.sqrt (Unisono.Model.Regulation.modulusSum a ^ 2 - 4) ^ 2
      = Unisono.Model.Regulation.modulusSum a ^ 2 - 4 := Real.sq_sqrt hs_nonneg
  unfold deriveLqrGains ObjectiveWeights.ofWeights
  dsimp only; rw [ha2, hy_eq, hay]
  ext
  · change Unisono.Model.Regulation.modulus a
        * Real.sqrt (Unisono.Model.Regulation.modulusSum a ^ 2 - 4)
      = Unisono.Model.Regulation.gainFor a
    unfold Unisono.Model.Regulation.gainFor Unisono.Model.Regulation.modulus
    linear_combination (-1 / 4 : ℝ) * hs2
  · change a ^ 2 * Unisono.Model.Regulation.modulus a
      = Unisono.Model.Regulation.gainE (Unisono.Model.Regulation.gainFor a)
    exact (Unisono.Model.Regulation.gainE_gainFor ha).symm

/-- Protocol parameters for model `m`, with derived optimal regulator gains. -/
def paramsOfTold (m : Told H R) (lookahead : ℕ+) (c : Weights) (u adaptTime : ℝ) :
    ProtocolParams ℝ :=
  deriveProtocolParams Nat.floor Real.sqrt (ToldConfig.ofTold m) lookahead
    (ObjectiveWeights.ofWeights c) u adaptTime

/-- **Exact equivalence of `chooseEpochLevels` and `PolynomialBufferOpt.coupledGridOpt` over `ℝ`:**
whenever every speaker's bucket list has length `gridSteps + 1` and `D` agrees with
`epochDelayCost` on the piecewise grid points, `chooseEpochLevels` equals `coupledGridOpt`
identically. -/
theorem chooseEpochLevels_eq_coupledGridOpt (m : Told H R) (lookahead : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (stats : Fin R → SpeakerStats)
    (hlen : ∀ r, (stats r).counts.length = gridSteps + 1) (D : Fin R → ℝ → ℝ)
    (hD : ∀ r j, D r (piecewiseGrid (paramsOfTold m lookahead c u adaptTime).maxLat j)
      = epochDelayCost (paramsOfTold m lookahead c u adaptTime) (stats r) j) :
    let p := paramsOfTold m lookahead c u adaptTime
    chooseEpochLevels (ToldConfig.ofTold m) p stats
      = coupledGridOpt c m.targetLatency (piecewiseGrid p.maxLat) D := by
  intro p
  rw [chooseEpochLevels_eq_coupledIdx _ _ _ hlen]
  unfold coupledGridOpt coupledGridIdx
  have hgrid : latencyGrid p.maxLat = piecewiseGrid p.maxLat := rfl
  have hcost : epochLevelCost (ToldConfig.ofTold m) p stats
      = gridCost c m.targetLatency (piecewiseGrid p.maxLat) D := by
    funext r m' j
    have hwSync : p.weights.sync = (c.sync : ℝ) := rfl
    have hwLat : p.weights.latency = (c.latency : ℝ) := rfl
    have hwTrack : p.weights.tracking = (c.tracking : ℝ) := rfl
    have hD' : D r (piecewiseGrid p.maxLat j) = epochDelayCost p (stats r) j := hD r j
    simp only [epochLevelCost, gridCost, levelPenalty, ToldConfig.ofTold, hwSync, hwLat,
      hwTrack, hD']
    rfl
  rw [hgrid, hcost]
  rfl

/-- FEC group `g` of `k` blocks of `bs` frames. -/
def fecGroup (k : ℕ+) (bs g : ℕ) : FecGroup where
  groupId := g
  k := k
  blockFrames i := Finset.Ico ((g * k + i) * bs) ((g * k + i + 1) * bs)

/-- What a send carries of the source: symbol `i` of group `g`, or nothing. -/
def codedSendOf (k : ℕ+) (bs : ℕ) : Option (ℕ × ℕ) → CodedSend
  | none => .raw ∅
  | some (g, i) => .fec (fecGroup k bs g) i

/-- Observation of the coded run as the algorithm sees it. -/
def toObs : Observation H R (Msg H R ℝ × CodedSend) → Obs H R ℝ
  | .handed frames reported => .handed frames reported
  | .asked r outputs reported => .asked r outputs reported
  | .received origin contents brought stamp =>
      .received origin contents.1 (brought.sort (· ≤ ·)) stamp
  | .timer => .timer

/-- Event of the coded run as the algorithm sees it. -/
def toHostEvent (e : Event H R (Msg H R ℝ × CodedSend)) : HostEvent H R ℝ :=
  ⟨e.reading, toObs e.observation⟩

/-- Action of the algorithm as a `CodedAction`. -/
def HostAction.toCodedAction (k : ℕ+) (bs : ℕ) (a : HostAction H R ℝ) :
    CodedAction H (Msg H R ℝ) where
  sends := a.sends.map fun s => (s.1, s.2.1, codedSendOf k bs s.2.2)
  timers := a.timers
  plays := playAt a.plays

/-- **The adaptive coded solution (`adaptiveCodedSolution`).** -/
def adaptiveCodedSolution [DecidableEq H] (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) :
    CodedSolution H R (Msg H R ℝ) :=
  fun h view => (runHostStep Nat.floor Int.floor cfg p h (view.map toHostEvent)).2.toCodedAction
    p.fecK cfg.capBlock

/-- **DEPRECATED (legacy `StreamingWorld` entry point):**
The adaptive coded solution for the deprecated `StreamingWorld.Told` model
(`adaptiveCodedSolutionOfTold`). Retained only for backwards compatibility with legacy proofs;
new specifications, theorems, audits, and documentation use the zero-leakage
`Unisono.Solutions.Adaptive.Unified.unifiedSolution` parameterized solely by `Deployment H R`. -/
def adaptiveCodedSolutionOfTold [DecidableEq H] (m : Told H R) (lookahead : ℕ+) (c : Weights)
    (u adaptTime : ℝ) : CodedSolution H R (Msg H R ℝ) :=
  adaptiveCodedSolution (ToldConfig.ofTold m) (paramsOfTold m lookahead c u adaptTime)

/-! ## Properties of one event -/

section OneEvent

variable {K : Type}

/-- `gateStep` keeps the sends that passed and appends the candidate or not. -/
theorem gateStep_snd [DecidableEq H] [Sub K] [LinearOrder K] (budget : Lane → ℕ × ℕ)
    (cost : Option (ℕ × ℕ) → ℕ) (window now : K)
    (acc : (Lane → H → List (K × ℕ)) × List (H × Msg H R K × Option (ℕ × ℕ)))
    (c : H × Msg H R K × Option (ℕ × ℕ)) :
    (gateStep budget cost window now acc c).2 = acc.2 ++ [c]
      ∨ (gateStep budget cost window now acc c).2 = acc.2 := by
  simp only [gateStep]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **The budgets pass only candidates** (`gateSends_mem`). -/
theorem gateSends_mem [DecidableEq H] [Sub K] [LinearOrder K] {budget : Lane → ℕ × ℕ}
    {cost : Option (ℕ × ℕ) → ℕ} {window now : K} {log : Lane → H → List (K × ℕ)}
    {cands : List (H × Msg H R K × Option (ℕ × ℕ))} {c : H × Msg H R K × Option (ℕ × ℕ)}
    (hc : c ∈ (gateSends budget cost window now log cands).2) : c ∈ cands := by
  have key : ∀ (cs : List (H × Msg H R K × Option (ℕ × ℕ)))
      (acc : (Lane → H → List (K × ℕ)) × List (H × Msg H R K × Option (ℕ × ℕ))),
      c ∈ (cs.foldl (gateStep budget cost window now) acc).2 → c ∈ acc.2 ∨ c ∈ cs := by
    intro cs
    induction cs with
    | nil => exact fun acc h => Or.inl h
    | cons x xs ih =>
        intro acc h
        rcases ih _ h with h1 | h1
        · rcases gateStep_snd budget cost window now acc x with h2 | h2 <;> rw [h2] at h1
          · rcases List.mem_append.1 h1 with h3 | h3
            · exact Or.inl h3
            · rw [List.mem_singleton.1 h3]; exact Or.inr List.mem_cons_self
          · exact Or.inl h1
        · exact Or.inr (List.mem_cons_of_mem _ h1)
  exact (key cands (log, []) hc).resolve_left List.not_mem_nil

/-- **Only the sender sends coded symbols** (`stepHost_symbol_sender`). -/
theorem stepHost_symbol_sender [DecidableEq H] [Field K] [LinearOrder K] (toNat : K → ℕ)
    (floorInt : K → ℤ) (cfg : ToldConfig H R K) (p : ProtocolParams K) (h : H)
    (st : HostState H R K) (e : HostEvent H R K) {c : H × Msg H R K × Option (ℕ × ℕ)}
    (hc : c ∈ (stepHost toNat floorInt cfg p h st e).2.sends) (hs : c.2.2.isSome) :
    h = cfg.sender := by
  by_contra hne
  simp only [stepHost] at hc
  have hmem := gateSends_mem hc
  simp only [hne, ite_false, List.map_nil, List.nil_append, List.mem_map] at hmem
  obtain ⟨a, -, rfl⟩ := hmem
  simp at hs

/-- With a guard that refuses every position, a block plays nothing and keeps its state. -/
theorem playBlock_of_guard_false [Field K] [LinearOrder K] {p : ProtocolParams K}
    {guard : K → Bool} (target : ℕ → K) (last : Option (ℕ × K)) (lqr : K × K)
    (outputs : List ℕ) (hg : ∀ x, guard x = false) :
    playBlock p guard target last lqr outputs = (last, lqr, []) := by
  have key : ∀ (ks : List ℕ) (acc : Option (ℕ × K) × (K × K) × List (ℕ × K)),
      ks.foldl (fun acc k => playSample p guard (target k) k acc) acc = acc := by
    intro ks
    induction ks with
    | nil => exact fun acc => rfl
    | cons k ks ih => intro acc; rw [List.foldl_cons, ih]; simp [playSample, hg]
  exact key outputs _

/-- One sample plays a position that passes the guard, or nothing. -/
theorem playSample_plays [Field K] [LinearOrder K] (p : ProtocolParams K) (guard : K → Bool)
    (target : K) (k : ℕ) (acc : Option (ℕ × K) × (K × K) × List (ℕ × K)) :
    (playSample p guard target k acc).2.2 = acc.2.2
      ∨ ∃ y, guard y = true ∧ (playSample p guard target k acc).2.2 = acc.2.2 ++ [(k, y)] := by
  simp only [playSample]
  split_ifs with hg
  · exact Or.inr ⟨_, hg, rfl⟩
  · exact Or.inl rfl

/-- **Every position that a block plays passes the guard** (`playBlock_guard`). -/
theorem playBlock_guard [Field K] [LinearOrder K] {p : ProtocolParams K} {guard : K → Bool}
    {target : ℕ → K} {last : Option (ℕ × K)} {lqr : K × K} {outputs : List ℕ} {k : ℕ} {x : K}
    (hx : (k, x) ∈ (playBlock p guard target last lqr outputs).2.2) : guard x = true := by
  have key : ∀ (ks : List ℕ) (acc : Option (ℕ × K) × (K × K) × List (ℕ × K)),
      (∀ y ∈ acc.2.2, guard y.2 = true) →
      ∀ y ∈ (ks.foldl (fun acc k => playSample p guard (target k) k acc) acc).2.2,
        guard y.2 = true := by
    intro ks
    induction ks with
    | nil => exact fun acc h => h
    | cons j ks ih =>
        intro acc h
        refine ih _ fun y hy => ?_
        rcases playSample_plays p guard (target j) j acc with h1 | ⟨z, hz, h1⟩ <;> rw [h1] at hy
        · exact h y hy
        · rcases List.mem_append.1 hy with h2 | h2
          · exact h y h2
          · rw [List.mem_singleton.1 h2]; exact hz
  exact key outputs (last, lqr, []) (fun y hy => absurd hy List.not_mem_nil) (k, x) hx

/-- **One step of playout keeps the speed bound** (`playSample_step_le`). -/
theorem playSample_step_le [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {p : ProtocolParams K} (hu : 0 ≤ p.speedBound) (guard : K → Bool) (target : K) {k : ℕ}
    {x y : K} {lqr : K × K} {plays : List (ℕ × K)}
    (hy : (playSample p guard target (k + 1) (some (k, x), lqr, plays)).1 = some (k + 1, y)) :
    |y - x - 1| ≤ p.speedBound := by
  simp only [playSample, ↓reduceIte] at hy
  split_ifs at hy
  · simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hy
    rw [← hy]; exact abs_step_sub_one_le hu (x, lqr.2)
  · simp at hy

/-- **Playout does not go back** (`playSample_ge_last`). -/
theorem playSample_ge_last [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {p : ProtocolParams K} (hu0 : 0 ≤ p.speedBound) (hu1 : p.speedBound ≤ 1) (guard : K → Bool)
    (target : K) {j k : ℕ} {x y : K} {lqr : K × K} {plays : List (ℕ × K)}
    (hy : (playSample p guard target j (some (k, x), lqr, plays)).1 = some (j, y)) : x ≤ y := by
  simp only [playSample] at hy
  split_ifs at hy with hj hg hg
  · simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hy
    have h := abs_step_sub_one_le (gE := p.gainE) (g := p.gain) (y := target) hu0 (x, lqr.2)
    rw [hy] at h; linarith [(abs_le.mp h).1]
  · simp only [Option.some.injEq, Prod.mk.injEq] at hy; rw [← hy.2]
  · simp only [Option.some.injEq, Prod.mk.injEq] at hy; rw [← hy.2]
    exact (by linarith : x ≤ x + 1 + p.speedBound).trans (le_max_left _ _)
  · simp only [Option.some.injEq, Prod.mk.injEq] at hy; rw [← hy.2]

/-- **A requested block plays inside the age window** (`stepAsked_plays_age`). -/
theorem stepAsked_plays_age [DecidableEq H] [Field K] [LinearOrder K] (toNat : K → ℕ)
    (cfg : ToldConfig H R K) (p : ProtocolParams K) (h : H) (st : HostState H R K) (now : K)
    (r : Fin R) (outputs : List ℕ) (reported : K) {k : ℕ} {x : K}
    (hx : (k, x) ∈ (stepAsked toNat cfg p h st now r outputs reported).plays) :
    ∃ ref refRead tgt, st.capRef = some (ref, refRead, tgt)
      ∧ (ref : K) ≤ x + (p.maxLat + 1) * cfg.rate
      ∧ x ≤ (ref : K) + cfg.capBlock + (p.lookahead : ℕ) := by
  have hg := playBlock_guard hx
  simp only [Bool.and_eq_true] at hg
  have ha := hg.2
  unfold ageBounded at ha
  rcases hc : st.capRef with _ | ⟨ref, refRead, tgt⟩
  · simp [hc] at ha
  · simp only [hc, decide_eq_true_eq] at ha; exact ⟨ref, refRead, tgt, rfl, ha⟩

/-- **A host whose clock is not ready plays nothing** (`stepAsked_mutes`). -/
theorem stepAsked_mutes [DecidableEq H] [Field K] [LinearOrder K] (toNat : K → ℕ)
    (cfg : ToldConfig H R K) (p : ProtocolParams K) {h : H} (hh : h ≠ cfg.sender)
    (st : HostState H R K) (hready : st.ready = false) (now : K) (r : Fin R)
    (outputs : List ℕ) (reported : K) :
    (stepAsked toNat cfg p h st now r outputs reported).plays = [] := by
  simp only [stepAsked]
  rw [playBlock_of_guard_false]
  intro x; simp [hh, hready]

/-- **Timers** (`stepHost_timers`): an event sets no timer, or one snapped to `nextTimer`. -/
theorem stepHost_timers [DecidableEq H] [Field K] [LinearOrder K] (toNat : K → ℕ)
    (floorInt : K → ℤ) (cfg : ToldConfig H R K) (p : ProtocolParams K) (h : H)
    (st : HostState H R K) (e : HostEvent H R K) :
    (stepHost toNat floorInt cfg p h st e).2.timers = []
      ∨ (stepHost toNat floorInt cfg p h st e).2.timers
          = [nextTimer floorInt p.tick e.reading] := by
  cases hst : st.ticking <;>
    simp only [stepHost, hst, Bool.false_eq_true, ↓reduceIte] <;>
    split_ifs <;> first | exact Or.inr rfl | exact Or.inl rfl

/-- `nextTimer Int.floor` always lies strictly after `now` when `0 < tick`. -/
theorem nextTimer_gt {tick now : ℝ} (htick : 0 < tick) :
    now < nextTimer Int.floor tick now := by
  unfold nextTimer
  have hlt : now / tick < (Int.floor (now / tick) : ℝ) + 1 := Int.lt_floor_add_one (now / tick)
  have hmul := mul_lt_mul_of_pos_right hlt htick
  rw [div_mul_cancel₀ now (ne_of_gt htick)] at hmul
  simpa only [Int.cast_add, Int.cast_one] using hmul

/-- `nextTimer Int.floor` lies at most `tick` after `now` when `0 < tick`. -/
theorem nextTimer_le {tick now : ℝ} (htick : 0 < tick) :
    nextTimer Int.floor tick now ≤ now + tick := by
  unfold nextTimer
  have hle : (Int.floor (now / tick) : ℝ) ≤ now / tick := Int.floor_le (now / tick)
  have hmul := mul_le_mul_of_nonneg_right hle htick.le
  rw [div_mul_cancel₀ now (ne_of_gt htick)] at hmul
  push_cast; linarith only [hmul]

/-- On any grid multiple `k * tick`, `nextTimer Int.floor` advances by one `tick`. -/
theorem nextTimer_grid {tick : ℝ} (htick : 0 < tick) (k : ℤ) :
    nextTimer Int.floor tick ((k : ℝ) * tick) = ((k + 1 : ℤ) : ℝ) * tick := by
  unfold nextTimer
  rw [mul_div_cancel_right₀ (k : ℝ) (ne_of_gt htick), Int.floor_intCast]

/-- **The timer period is positive** (`deriveProtocolParams_tick_pos`). -/
theorem deriveProtocolParams_tick_pos [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (toNat : K → ℕ) (sqrtK : K → K) (cfg : ToldConfig H R K) (lookahead : ℕ+)
    (w : ObjectiveWeights K) (u adaptTime : K) (hrb : 0 < cfg.rateBound) (hT : 0 < adaptTime) :
    0 < (deriveProtocolParams toNat sqrtK cfg lookahead w u adaptTime).tick := by
  simp only [deriveProtocolParams]
  split_ifs with h2
  · have := Nat.sub_pos_of_lt h2; positivity
  · exact hT

/-- **The six dedicated lanes share the link's message and frame budgets exactly**
(`deriveProtocolParams_lanes`). -/
theorem deriveProtocolParams_lanes [Field K] [LinearOrder K] (toNat : K → ℕ) (sqrtK : K → K)
    (cfg : ToldConfig H R K) (lookahead : ℕ+) (w : ObjectiveWeights K) (u adaptTime : K) :
    let p := deriveProtocolParams toNat sqrtK cfg lookahead w u adaptTime
    p.pingMsgs + p.pongMsgs + p.reportMsgs + p.fbMsgs + p.freshMsgs + p.retxMsgs = cfg.messages
      ∧ p.freshFrames + p.retxFrames = cfg.frames := by
  simp only [deriveProtocolParams]; omega

/-- **Guaranteed dedicated probe and control minimums**
(`deriveProtocolParams_probe_control_ge`). -/
theorem deriveProtocolParams_probe_control_ge [Field K] [LinearOrder K] (toNat : K → ℕ)
    (sqrtK : K → K) (cfg : ToldConfig H R K) (lookahead : ℕ+) (w : ObjectiveWeights K)
    (u adaptTime : K) (hm : 32 ≤ cfg.messages) :
    let p := deriveProtocolParams toNat sqrtK cfg lookahead w u adaptTime
    4 ≤ p.pingMsgs ∧ 4 ≤ p.pongMsgs ∧ 4 ≤ p.reportMsgs ∧ 4 ≤ p.fbMsgs := by
  simp only [deriveProtocolParams]; omega

/-- **Guaranteed systematic audio capacity** (`deriveProtocolParams_audio_ge`). -/
theorem deriveProtocolParams_audio_ge [Field K] [LinearOrder K] (toNat : K → ℕ) (sqrtK : K → K)
    (cfg : ToldConfig H R K) (lookahead : ℕ+) (w : ObjectiveWeights K) (u adaptTime : K)
    (hm : toNat (cfg.rate / (cfg.capBlock : K) * cfg.rateBound) + 1 + 125 ≤ cfg.messages) :
    toNat (cfg.rate / (cfg.capBlock : K) * cfg.rateBound) + 1
      ≤ (deriveProtocolParams toNat sqrtK cfg lookahead w u adaptTime).audioMsgs := by
  simp only [deriveProtocolParams, ProtocolParams.audioMsgs]; omega

/-- **Bounded FEC group size** (`deriveProtocolParams_fecK_bounds`): `fecK ∈ [2, 8]`. -/
theorem deriveProtocolParams_fecK_bounds [Field K] [LinearOrder K] (toNat : K → ℕ) (sqrtK : K → K)
    (cfg : ToldConfig H R K) (lookahead : ℕ+) (w : ObjectiveWeights K) (u adaptTime : K) :
    let p := deriveProtocolParams toNat sqrtK cfg lookahead w u adaptTime
    2 ≤ p.fecK.val ∧ p.fecK.val ≤ 8 := by
  simp only [deriveProtocolParams, PNat.mk_coe]; omega

/-- **Positive RTT weight floor** (`deriveProtocolParams_rttFloor_pos`). -/
theorem deriveProtocolParams_rttFloor_pos [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (toNat : K → ℕ) (sqrtK : K → K) (cfg : ToldConfig H R K) (lookahead : ℕ+)
    (w : ObjectiveWeights K) (u adaptTime : K) (hrate : 0 < cfg.rate) :
    0 < (deriveProtocolParams toNat sqrtK cfg lookahead w u adaptTime).rttFloor := by
  simp only [deriveProtocolParams]
  have hcb : (0 : K) < (cfg.capBlock : K) :=
    Nat.cast_pos.mpr (by unfold ToldConfig.capBlock; omega)
  have hbd : 0 < cfg.blockDur := div_pos hcb hrate
  exact lt_min (by positivity) (by positivity)

/-- **Decoupled `maxLat` lower bound** (`deriveProtocolParams_maxLat_ge`). -/
theorem deriveProtocolParams_maxLat_ge [Field K] [LinearOrder K]
    (toNat : K → ℕ) (sqrtK : K → K) (cfg : ToldConfig H R K) (lookahead : ℕ+)
    (w : ObjectiveWeights K) (u adaptTime : K) :
    10 ≤ (deriveProtocolParams toNat sqrtK cfg lookahead w u adaptTime).maxLat := by
  simp only [deriveProtocolParams]; exact le_max_right _ _

end OneEvent

/-! ## Properties of the run -/

section Run

variable [DecidableEq H]

/-- Action after one more event is that of `stepHost` on the state before it. -/
theorem runHostStep_append {K : Type} [Field K] [LinearOrder K] (toNat : K → ℕ)
    (floorInt : K → ℤ) (cfg : ToldConfig H R K) (p : ProtocolParams K) (h : H)
    (view : List (HostEvent H R K)) (e : HostEvent H R K) :
    runHostStep toNat floorInt cfg p h (view ++ [e])
      = stepHost toNat floorInt cfg p h (runHost toNat floorInt cfg p h view) e := by
  simp only [runHostStep, runHost, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Action of the coded solution at one more event. -/
theorem adaptiveCodedSolution_append (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    (view : List (Event H R (Msg H R ℝ × CodedSend))) (e : Event H R (Msg H R ℝ × CodedSend)) :
    adaptiveCodedSolution cfg p h (view ++ [e])
      = (stepHost Nat.floor Int.floor cfg p h
          (runHost Nat.floor Int.floor cfg p h (view.map toHostEvent))
          (toHostEvent e)).2.toCodedAction p.fecK cfg.capBlock := by
  simp only [adaptiveCodedSolution, List.map_append, List.map_cons, List.map_nil,
    runHostStep_append]

/-- **Only the sender sends source data** (`adaptiveCodedSolution_carriesFramesOn`). -/
theorem adaptiveCodedSolution_carriesFramesOn (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) :
    ∀ h view dst msg (s : CodedSend), (dst, msg, s) ∈ (adaptiveCodedSolution cfg p h view).sends →
      s.needs.Nonempty → h = cfg.sender ∨ dst = cfg.sender := by
  intro h view dst msg s hmem hne
  left
  rcases List.eq_nil_or_concat view with rfl | ⟨view', e, rfl⟩
  · simp [adaptiveCodedSolution, runHostStep, HostAction.toCodedAction] at hmem
  · rw [List.concat_eq_append, adaptiveCodedSolution_append] at hmem
    obtain ⟨c, hc, hceq⟩ := List.mem_map.1 hmem
    rcases hsym : c.2.2 with _ | gi
    · simp only [hsym, codedSendOf, Prod.mk.injEq] at hceq
      rw [← hceq.2.2] at hne; simp [CodedSend.needs] at hne
    · exact stepHost_symbol_sender Nat.floor Int.floor cfg p h _ _ hc (by rw [hsym]; rfl)

/-- **A host whose clock is not ready plays nothing**
(`adaptiveCodedSolution_mutes_before_clockReady`). -/
theorem adaptiveCodedSolution_mutes_before_clockReady (cfg : ToldConfig H R ℝ)
    (p : ProtocolParams ℝ) {h : H} (hh : h ≠ cfg.sender)
    (view : List (Event H R (Msg H R ℝ × CodedSend)))
    (hready : (runHost Nat.floor Int.floor cfg p h (view.map toHostEvent)).ready = false)
    (r : Fin R) (outputs : List ℕ) (reported now : ℝ) (k : ℕ) :
    (adaptiveCodedSolution cfg p h (view ++ [⟨now, .asked r outputs reported⟩])).plays k
      = none := by
  rw [adaptiveCodedSolution_append]
  dsimp only [toHostEvent, toObs, HostAction.toCodedAction, stepHost]
  have hready' : (if (runHost Nat.floor Int.floor cfg p h (view.map toHostEvent)).ticking then
      runHost Nat.floor Int.floor cfg p h (view.map toHostEvent)
    else { runHost Nat.floor Int.floor cfg p h (view.map toHostEvent) with
      epochStart := now }).ready = false := by split_ifs <;> exact hready
  rw [stepAsked_mutes Nat.floor cfg p hh _ hready']
  rfl

/-- The position looked up at a sample is one of the plays. -/
theorem playAt_mem {K : Type} {l : List (ℕ × K)} {k : ℕ} {x : K} (h : playAt l k = some x) :
    (k, x) ∈ l := by
  unfold playAt at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨⟨a, b⟩, he, hx⟩ := h
  have hk : a = k := by simpa using List.find?_some he
  simp only at hx; subst hk hx
  exact List.mem_of_find?_eq_some he

section Generic

variable {Msg : Type}

private theorem coded_handle_askedNext (σ : CodedSolution H R Msg) (w : World H R)
    (lookahead : ℕ+) (st : CodedState H R Msg) (h : H) (t : Time)
    (obs : Observation H R (Msg × CodedSend)) :
    (st.handle σ w lookahead h t obs).askedNext = st.askedNext := by
  show ((st.observe w h t obs).sendAll w h t _ _).askedNext = st.askedNext
  exact (CodedState.sendAll_fields w h t _ _ _).2.2.2.1

private theorem coded_handle_plays_eq (σ : CodedSolution H R Msg) (w : World H R)
    (lookahead : ℕ+) (st : CodedState H R Msg) (h : H) (t : Time)
    (obs : Observation H R (Msg × CodedSend)) (r' : Fin R) (k : ℕ) :
    (st.handle σ w lookahead h t obs).plays r' k =
      match obs with
      | .asked r outputs _ =>
          if r' = r ∧ k ∈ outputs then
            if t < (w.speaker r).out k then
              playable lookahead (st.held h ∪ obs.frames)
                ((σ h (st.views h ++ [⟨(w.clock h).read t, obs⟩])).plays k)
            else none
          else st.plays r' k
      | _ => st.plays r' k := by
  have hsend : ∀ (sends : List (H × Msg × CodedSend)) (s : CodedState H R Msg),
      (s.sendAll w h t (st.held h ∪ obs.frames) sends).plays = s.plays := by
    intro sends; induction sends with
    | nil => intro s; rfl
    | cons a l ih => intro s; exact ih _
  unfold CodedState.handle
  cases obs <;> simp [hsend, CodedState.observe]

private theorem coded_askedNext_step (σ : CodedSolution H R Msg) (w : World H R)
    (lookahead : ℕ+) (n : ℕ) (r : Fin R) :
    (σ.states w lookahead (n + 1)).askedNext r = (σ.states w lookahead n).askedNext r
      ∨ (earliest ((σ.states w lookahead n).toState.key w) (σ.states w lookahead n).toState.due
          = some (.asked r ((σ.states w lookahead n).askedNext r))
        ∧ (σ.states w lookahead (n + 1)).askedNext r
            = (σ.states w lookahead n).askedNext r + 1) := by
  set st := σ.states w lookahead n
  show (st.step σ w lookahead).askedNext r = _ ∨ _
  unfold CodedState.step
  cases he : earliest (st.toState.key w) st.toState.due with
    | none => left; rfl
    | some e =>
        cases e with
        | handed b => left; exact coded_handle_askedNext σ w lookahead st _ _ _ ▸ rfl
        | asked r' b =>
            by_cases hrr : r' = r
            · subst hrr
              have hb : b = st.askedNext r' := by
                have hm := (earliest_spec _ _ _ he).1
                rcases st.toState.mem_due hm with h1 | ⟨r0, h2⟩ | ⟨p, _, h3⟩ | ⟨p, _, h4⟩
                · cases h1
                · injection h2 with hr0 hb0; subst hr0; exact hb0
                · cases h3
                · cases h4
              subst hb; right; refine ⟨rfl, ?_⟩
              change (st.step σ w lookahead).askedNext r' = st.askedNext r' + 1
              unfold CodedState.step; rw [he]; simp [Function.update_self]
            · left; dsimp only; simp [Function.update_of_ne (Ne.symm hrr)]
        | arrival p =>
            dsimp only; cases st.inFlight[p]? with
            | none => left; rfl
            | some m => left; exact congrFun (coded_handle_askedNext σ w lookahead _ _ _ _) r
        | timer p =>
            dsimp only; cases st.timers[p]? with
            | none => left; rfl
            | some u => left; exact congrFun (coded_handle_askedNext σ w lookahead _ _ _ _) r

/-- **Where a played sample comes from** (`exists_asked_step_of_plays`). -/
theorem exists_asked_step_of_plays (σ : CodedSolution H R Msg) (w : World H R)
    (lookahead : ℕ+) {r : Fin R} {k : ℕ} {x : ℝ} (hx : σ.plays w lookahead r k = some x) :
    ∃ b n, k ∈ (w.speaker r).block b
      ∧ (σ.states w lookahead n).askedNext r = b
      ∧ earliest ((σ.states w lookahead n).toState.key w)
          (σ.states w lookahead n).toState.due = some (.asked r b)
      ∧ (σ (w.host r) ((σ.states w lookahead n).views (w.host r) ++
          [⟨(w.clock (w.host r)).read ((w.speaker r).asked b),
            .asked r ((w.speaker r).block b) ((w.speaker r).reported b)⟩])).plays k = some x := by
  unfold CodedSolution.plays at hx
  split_ifs at hx with hex
  set m := Nat.find hex
  have hm : k < (w.speaker r).first ((σ.states w lookahead m).askedNext r) := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0] at hm
    simp [CodedSolution.states, CodedState.start, State.start, (w.speaker r).first_zero] at hm
  set n := m - 1
  have hmn : m = n + 1 := by omega
  have hprev : ¬ k < (w.speaker r).first ((σ.states w lookahead n).askedNext r) :=
    Nat.find_min hex (by omega)
  rcases coded_askedNext_step σ w lookahead n r with heq | ⟨he, hinc⟩
  · rw [hmn, heq] at hm; exact absurd hm hprev
  · set b := (σ.states w lookahead n).askedNext r
    have hmem : k ∈ (w.speaker r).block b := by
      unfold PlaybackDevice.block; rw [List.mem_range'_1]; rw [hmn, hinc] at hm
      have hlt := (w.speaker r).first_strictMono (Nat.lt_add_one b); omega
    refine ⟨b, n, hmem, rfl, he, ?_⟩
    rw [hmn] at hx
    change ((σ.states w lookahead n).step σ w lookahead).plays r k = some x at hx
    unfold CodedState.step at hx; rw [he, coded_handle_plays_eq] at hx
    simp only [true_and, hmem, ite_true] at hx
    split_ifs at hx with hlt
    unfold playable at hx
    cases hp : (σ (w.host r) ((σ.states w lookahead n).views (w.host r) ++
        [⟨(w.clock (w.host r)).read ((w.speaker r).asked b),
          .asked r ((w.speaker r).block b) ((w.speaker r).reported b)⟩])).plays k with
    | none => simp [hp] at hx
    | some y => simp only [hp] at hx; split_ifs at hx; exact hx

end Generic

/-- **Played samples lie in the age window** (`adaptiveCodedSolution_played_frame_age_bounded`). -/
theorem adaptiveCodedSolution_played_frame_age_bounded (cfg : ToldConfig H R ℝ)
    (p : ProtocolParams ℝ) (w : World H R) (lookahead : ℕ+) {r : Fin R} {k : ℕ} {x : ℝ}
    (hx : (adaptiveCodedSolution cfg p).plays w lookahead r k = some x) :
    ∃ b n, k ∈ (w.speaker r).block b
      ∧ ((adaptiveCodedSolution cfg p).states w lookahead n).askedNext r = b
      ∧ earliest (((adaptiveCodedSolution cfg p).states w lookahead n).toState.key w)
          ((adaptiveCodedSolution cfg p).states w lookahead n).toState.due = some (.asked r b)
      ∧ ∃ ref refRead tgt,
          (runHost Nat.floor Int.floor cfg p (w.host r)
            ((((adaptiveCodedSolution cfg p).states w lookahead n).views (w.host r)).map
              toHostEvent)).capRef = some (ref, refRead, tgt)
          ∧ (ref : ℝ) ≤ x + (p.maxLat + 1) * cfg.rate
          ∧ x ≤ (ref : ℝ) + cfg.capBlock + (p.lookahead : ℕ) := by
  obtain ⟨b, n, hk, hb, hE, hact⟩ := exists_asked_step_of_plays _ w lookahead hx
  refine ⟨b, n, hk, hb, hE, ?_⟩
  rw [adaptiveCodedSolution_append] at hact
  have hage := stepAsked_plays_age Nat.floor cfg p _ _ _ r _ _ (playAt_mem hact)
  obtain ⟨ref, refRead, tgt, hcap, hlo, hhi⟩ := hage
  have hcap' : (runHost Nat.floor Int.floor cfg p (w.host r)
      ((((adaptiveCodedSolution cfg p).states w lookahead n).views (w.host r)).map
        toHostEvent)).capRef = some (ref, refRead, tgt) := by
    split_ifs at hcap <;> exact hcap
  exact ⟨ref, refRead, tgt, hcap', hlo, hhi⟩

end Run

end Unisono.Solutions.Adaptive

end
