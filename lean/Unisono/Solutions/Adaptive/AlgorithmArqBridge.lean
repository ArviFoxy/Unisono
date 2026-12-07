/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RequestRounds
public import Unisono.Solutions.Adaptive.AlgorithmEmission
public import Unisono.Solutions.Adaptive.SenderHolds
public import Unisono.Solutions.Adaptive.AlgorithmMeasurable

/-!
# A block is missed on the run of the adaptive algorithm

The bound of the probability that a receiver does not hold a block at its deadline, on the run of
`adaptiveCodedSolutionOfTold` in worlds built from draws of the prior of the streaming model.

* `adaptive_linkDraws_iid`, `counted_drops_le`: the jitters and drops of the messages of the run to
  a receiver are i.i.d. and independent of the rest of the draw, although their numbers depend on
  the run; and the drops of the messages that the bound counts are no more likely than independent
  ones, in whatever order the run sends them.
* `AttemptPlan`: the windows in which the bound looks for the first transmission and for the rounds
  of a request and a retransmission.
* `streaming_algo_block_not_held_le`, `streaming_algo_block_not_held_captureAt_le`: the probability
  that a block is missed is at most `attemptsBound` for the attempts and the symbols of the group,
  plus the probability that a message that counts is late (`AnyLate`), plus the probability that the
  attempts do not go as planned (`AttemptsRegular`): `HandoversRegular`, `AsksRegular`,
  `AnswersRegular`, `TimesRegular`, `SpacedRegular`.
* `adaptive_timer_at`: the timer events of a receiver, at which it asks, are at true times that do
  not depend on the messages.
* `paramsOfTold_lanes`: the budgets of the lanes for a common configuration.

The drop probability of an attempt is the sum of those of the link and of its reverse link, as a
request can be lost; the bound `roundLoss` of the losses to episodes takes the place of `lossBound`
of `FastArqBounds`, as the times of the retransmissions depend on the run.

What the algorithm does not guarantee enters the bound as the probability that the attempts do not
go as planned. A request is sent at timer events and when a block is first found missing, not at
every later arrival. A block is listed only until a block that is `effGrace` blocks newer arrives.
Feedback is the last message of a timer event on the control lane, after the reports on the links to
the other receivers, so that it is the first to be dropped when the lane is full.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open Unisono.Spec Unisono.Spec.StreamingWorld Unisono.Spec.CodedTransport
open Unisono.Solutions.Optimal.V2

/-! ## Attempts at a block -/

section Attempts

variable {H : Type} {R : ℕ}

/-- **A plan of attempts at a block over the link from `i` to `j`** (`AttemptPlan`): the windows in
which a bound looks for the messages of the attempts, none of which depends on what loses
messages. -/
structure AttemptPlan (H : Type) (R : ℕ) (i j : H) where
  /-- The number of attempts: the first transmission, and rounds of a request of `j` and the
  retransmission by `i` that answers it. -/
  attempts : ℕ
  attempts_pos : 0 < attempts
  /-- Boundaries in true time: the messages of attempt `a` are sent from `bound (2 a)` to before
  `bound (2 a + 1)`. -/
  bound : ℕ → Draw H R → Time
  bound_schedule : ∀ k, OnSchedule i j (bound k)
  bound_mono : ∀ d, Monotone fun k => bound k d
  /-- The length of the windows in which the message times of a message lie. -/
  length : ℝ
  length_nonneg : 0 ≤ length
  /-- Where the windows of the message times of attempt `a ≥ 1` start: of the retransmission
  (`true`) and of the request (`false`). Attempt `0` has no request; `round 0 false` are any times
  before the windows of the later requests. -/
  round : ℕ → Bool → Draw H R → MessageTimes
  round_schedule : ∀ a side, OnSchedule i j (round a side)
  /-- The least distance between the windows of attempts that are `s` apart. -/
  gap : ℕ → ℝ
  gap_nonneg : ∀ s, 0 ≤ gap s

/-- The block at whose handover the sender sends symbol `idx` of the group of block `b`, for groups
of `k` blocks: the block of a systematic symbol, and the last block of the group for a parity
symbol. -/
def symbolBlock (k : ℕ+) (b idx : ℕ) : ℕ := b / (k : ℕ) * k + min idx ((k : ℕ) - 1)

/-- Where the windows of the message times of an attempt start: for the first transmission, the
message times of a message that is sent at the handover of block `b`. -/
def roundStart {m : Told H R} (f : Member m) (b : ℕ) {i j : H} (pl : AttemptPlan H R i j) (a : ℕ)
    (side : Bool) (d : Draw H R) : MessageTimes :=
  if a = 0 ∧ side = true then streamingMsgTimesM f d i j (d.handedAtM f b) else pl.round a side d

/-- **The messages that the bound counts** (`CountedMessage`): the symbols of the group of the
block, and the request and the retransmission of attempt `a + 1`. -/
inductive CountedMessage
  | symbol (idx : ℕ)
  | request (a : ℕ)
  | retransmission (a : ℕ)
  deriving DecidableEq

namespace CountedMessage

/-- The host that sends a message, for attempts over the link from `i` to `j`. -/
def host (i j : H) : CountedMessage → H
  | symbol _ => i
  | request _ => j
  | retransmission _ => i

/-- The host that a message goes to. -/
def dest (i j : H) : CountedMessage → H
  | symbol _ => j
  | request _ => i
  | retransmission _ => j

/-- The contents of a message, for block `b` and groups of `k` blocks of `bs` frames: a symbol of
the group of the block, or feedback that lists the block. -/
def content (k : ℕ+) (bs b : ℕ) : CountedMessage → Set (Msg H R ℝ × CodedSend)
  | symbol idx => {x | x.2 = .fec (fecGroup k bs (b / k)) idx}
  | request _ => {x | ∃ epoch missing stats, x.1 = .feedback epoch missing stats ∧ b ∈ missing}
  | retransmission _ => {x | x.2 = .fec (fecGroup k bs (b / k)) (b % k)}

/-- The number of the boundary from which on a message is sent. -/
def first : CountedMessage → ℕ
  | symbol _ => 0
  | request a => 2 * (a + 1)
  | retransmission a => 2 * (a + 1)

/-- The number of the boundary before which a message is sent, for `K` attempts and the own symbol
`own` of the block. -/
def last (own K : ℕ) : CountedMessage → ℕ
  | symbol idx => if idx = own then 1 else 2 * K - 1
  | request a => 2 * (a + 1) + 1
  | retransmission a => 2 * (a + 1) + 1

/-- Whether a message counts, for `N` symbols and `K` attempts. -/
def Counts (N K : ℕ) : CountedMessage → Prop
  | symbol idx => idx < N
  | request a => a + 1 < K
  | retransmission a => a + 1 < K

/-- Where the windows of the message times of a message start: for a symbol of the group of block
`b`, the message times of a message that is sent at the handover of its block. -/
def windowStart {m : Told H R} (f : Member m) (k : ℕ+) (b : ℕ) {i j : H} (pl : AttemptPlan H R i j)
    (d : Draw H R) : CountedMessage → MessageTimes
  | symbol idx => streamingMsgTimesM f d i j (d.handedAtM f (symbolBlock k b idx))
  | request a => pl.round (a + 1) false d
  | retransmission a => pl.round (a + 1) true d

/-- **A message that is handled at `t` is late**: a request when the window of its attempt is over,
the others after the deadline `tDead`. -/
def LateAt {i j : H} (pl : AttemptPlan H R i j) (d : Draw H R) (tDead t : Time) :
    CountedMessage → Prop
  | symbol _ => tDead < t
  | request a => pl.bound (2 * (a + 1) + 1) d ≤ t
  | retransmission _ => tDead < t

/-- The limit of a message: the end of the window of its attempt for a request, and the deadline for
the others. -/
def limit {i j : H} (pl : AttemptPlan H R i j) (d : Draw H R) (tDead : Time) :
    CountedMessage → Time
  | symbol _ => tDead
  | request a => pl.bound (2 * (a + 1) + 1) d
  | retransmission _ => tDead

/-- A message that is handled late is not handled before its limit. -/
theorem LateAt.limit_le {i j : H} {pl : AttemptPlan H R i j} {d : Draw H R} {tDead t : Time}
    {x : CountedMessage} (h : x.LateAt pl d tDead t) : x.limit pl d tDead ≤ t := by
  cases x with
  | symbol idx => exact le_of_lt h
  | request a => exact h
  | retransmission a => exact le_of_lt h

variable [DecidableEq H] {j : H}

/-- The message at entry `l` of what its host sends at step `n` is the first one of its kind that
the run of the algorithm sends in its window. -/
def IsFirst (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (b : ℕ)
    (pl : AttemptPlan H R cfg.sender j) (w : World H R) (la : ℕ+) (d : Draw H R)
    (x : CountedMessage) (n l : ℕ) : Prop :=
  FirstSent (adaptiveCodedSolution cfg p) w la (x.host cfg.sender j) (x.dest cfg.sender j)
    (x.content p.fecK cfg.capBlock b) (pl.bound x.first d)
    (pl.bound (x.last (b % (p.fecK : ℕ)) pl.attempts) d) n l

/-- **A message that counts is lost** (`Fails`): the first one of its kind in its window is. -/
def Fails {m : Told H R} (f : Member m) (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (b : ℕ)
    (pl : AttemptPlan H R cfg.sender j) (w : World H R) (la : ℕ+) (d : Draw H R)
    (x : CountedMessage) : Prop :=
  ∃ n l, x.IsFirst cfg p b pl w la d n l
    ∧ d.lost f (x.host cfg.sender j) (x.dest cfg.sender j)
      ((adaptiveCodedSolution cfg p).eventTime w la n)
      (numberAt (adaptiveCodedSolution cfg p) w la (x.host cfg.sender j) (x.dest cfg.sender j) n l)

/-- **A message that counts arrives, but late** (`ArrivesLate`): the first one of its kind in its
window is not lost, but handled late. -/
def ArrivesLate {m : Told H R} (f : Member m) (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (b : ℕ) (pl : AttemptPlan H R cfg.sender j) (w : World H R) (la : ℕ+) (d : Draw H R)
    (tDead : Time) (x : CountedMessage) : Prop :=
  ∃ n l, x.IsFirst cfg p b pl w la d n l
    ∧ ¬ d.lost f (x.host cfg.sender j) (x.dest cfg.sender j)
      ((adaptiveCodedSolution cfg p).eventTime w la n)
      (numberAt (adaptiveCodedSolution cfg p) w la (x.host cfg.sender j) (x.dest cfg.sender j) n l)
    ∧ x.LateAt pl d tDead (d.observed f (x.host cfg.sender j) (x.dest cfg.sender j)
      ((adaptiveCodedSolution cfg p).eventTime w la n)
      (numberAt (adaptiveCodedSolution cfg p) w la (x.host cfg.sender j) (x.dest cfg.sender j) n l))

/-- **A message that arrives late has a delay that reaches its limit** (`ArrivesLate.delay`): its
delay from sending to handling exceeds every `Δ` for which a message sent at that time and handled
`Δ` later would be before its limit. -/
theorem ArrivesLate.delay {m : Told H R} {f : Member m} {cfg : ToldConfig H R ℝ}
    {p : ProtocolParams ℝ} {b : ℕ} {pl : AttemptPlan H R cfg.sender j} {w : World H R} {la : ℕ+}
    {d : Draw H R} {tDead : Time} {x : CountedMessage}
    (hx : x.ArrivesLate f cfg p b pl w la d tDead) :
    ∃ n l, x.IsFirst cfg p b pl w la d n l ∧ ∀ Δ,
      (adaptiveCodedSolution cfg p).eventTime w la n + Δ < x.limit pl d tDead →
      observedDelayExceeds f d (x.host cfg.sender j) (x.dest cfg.sender j)
        ((adaptiveCodedSolution cfg p).eventTime w la n)
        (numberAt (adaptiveCodedSolution cfg p) w la (x.host cfg.sender j) (x.dest cfg.sender j)
          n l) Δ := by
  obtain ⟨n, l, hfst, -, hlate⟩ := hx
  refine ⟨n, l, hfst, fun Δ hΔ => ?_⟩
  have h := hlate.limit_le
  unfold observedDelayExceeds
  linarith

end CountedMessage

variable [DecidableEq H]

/-- **Host `j` asks the sender for block `b` at step `n`** (`AsksAt`): it handles a timer event,
it has kept asking for at least `G` blocks, the newest block that it knows of is `b` or newer by
less than `G` blocks, and its dedicated `.timerFeedback` lane to the sender has room for its
feedback message. -/
def AsksAt (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (w : World H R) (la : ℕ+) (j : H)
    (b n : ℕ) : Prop :=
  HandlesAt (adaptiveCodedSolution cfg p) w la n j .timer
    ∧ (∃ G M, G ≤ p.cacheCap ∧ GraceAtLeast cfg p w la j G n
      ∧ (hostAt cfg p w la n j).rxMax = some M ∧ b ≤ M ∧ M < b + G)
    ∧ HasRoom cfg p (hostAt cfg p w la n j).log
      ((w.clock j).read ((adaptiveCodedSolution cfg p).eventTime w la n)) .timerFeedback cfg.sender
      1 0

/-- A message of the algorithm at an event that a host handles is among its sends of the step. -/
theorem mem_sendsAt_of_mem_sends {cfg : ToldConfig H R ℝ} {p : ProtocolParams ℝ} {w : World H R}
    {la : ℕ+} {n : ℕ} {h : H} {obs : Observation H R (Msg H R ℝ × CodedSend)}
    (hat : HandlesAt (adaptiveCodedSolution cfg p) w la n h obs) {dst : H} {msg : Msg H R ℝ}
    {o : Option (ℕ × ℕ)}
    (hs : (dst, msg, o) ∈ (stepHost Nat.floor Int.floor cfg p h (hostAt cfg p w la n h)
      ⟨(w.clock h).read ((adaptiveCodedSolution cfg p).eventTime w la n), toObs obs⟩).2.sends) :
    (dst, msg, codedSendOf p.fecK cfg.capBlock o)
      ∈ sendsAt (adaptiveCodedSolution cfg p) w la n h := by
  rw [sendsAt_adaptive cfg p w la hat]
  exact List.mem_map.2 ⟨(dst, msg, o), hs, rfl⟩

/-- **A host that asks for a block that it does not hold sends a request**
(`request_sent_of_asksAt`). -/
theorem request_sent_of_asksAt {cfg : ToldConfig H R ℝ} {p : ProtocolParams ℝ} {w : World H R}
    {la : ℕ+} {j : H} (hj : j ≠ cfg.sender) {b n : ℕ} (ha : AsksAt cfg p w la j b n)
    (hheld : ¬ Finset.Ico (b * cfg.capBlock) ((b + 1) * cfg.capBlock)
      ⊆ ((adaptiveCodedSolution cfg p).states w la n).held j) :
    ∃ s ∈ sendsAt (adaptiveCodedSolution cfg p) w la n j, s.1 = cfg.sender
      ∧ ∃ epoch missing stats, s.2.1 = .feedback epoch missing stats ∧ b ∈ missing := by
  rcases ha with ⟨hat, ⟨G, M, hG, hgr, hM, hbM, hMb⟩, hroom⟩
  have hmiss := mem_missing_of_not_held cfg p w la n hj hG hgr hM hbM hMb hheld
  obtain ⟨epoch, stats, hs⟩ := timer_feedback_sent (cfg := cfg) (p := p) hj hmiss hroom
  exact ⟨_, mem_sendsAt_of_mem_sends hat hs, rfl, epoch, _, stats, rfl, hmiss⟩

/-- **The handovers go as planned** (`HandoversRegular`): the sender handles the handovers of the
blocks of the group of block `b` in their windows, each handover brings the frames of its block,
the dedicated `.audioFresh` lane to `j` has room for a systematic symbol and the parity symbols,
and at the handover of the last block of the group the cache holds the earlier blocks of the
group. -/
def HandoversRegular (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) {j : H} (b : ℕ)
    (pl : AttemptPlan H R cfg.sender j) (w : World H R) (la : ℕ+) (d : Draw H R) : Prop :=
  ∀ b', b' / (p.fecK : ℕ) = b / (p.fecK : ℕ) → ∀ n,
    HandlesAt (adaptiveCodedSolution cfg p) w la n cfg.sender
      (.handed ((w.source.brings b').map fun k => (k, w.target k)) (w.source.reported b')) →
    (pl.bound 0 d ≤ (adaptiveCodedSolution cfg p).eventTime w la n
      ∧ (adaptiveCodedSolution cfg p).eventTime w la n
        < pl.bound (if b' = b then 1 else 2 * pl.attempts - 1) d)
    ∧ ((w.source.brings b').map fun k => (k, w.target k)) ≠ []
    ∧ HasRoom cfg p (hostAt cfg p w la n cfg.sender).log
      ((w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)) .audioFresh j
      (p.fecParities + 1) ((p.fecParities + 1) * cfg.capBlock)
    ∧ ((b' + 1) % (p.fecK : ℕ) = 0 →
      groupCached ((hostAt cfg p w la n cfg.sender).cache.map Prod.fst)
        (hostAt cfg p w la n cfg.sender).capCount ((p.fecK : ℕ) - 1) = true)

/-- **The receiver asks as planned** (`AsksRegular`): in the window of every later attempt, `j` asks
for block `b`, unless it holds the block by then. -/
def AsksRegular (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) {j : H} (b : ℕ)
    (pl : AttemptPlan H R cfg.sender j) (w : World H R) (la : ℕ+) (d : Draw H R) : Prop :=
  ∀ a, 1 ≤ a → a < pl.attempts →
    (∃ n, (adaptiveCodedSolution cfg p).eventTime w la n < pl.bound (2 * a + 1) d
      ∧ Finset.Ico (b * cfg.capBlock) ((b + 1) * cfg.capBlock)
        ⊆ ((adaptiveCodedSolution cfg p).states w la n).held j)
    ∨ ∃ n, pl.bound (2 * a) d ≤ (adaptiveCodedSolution cfg p).eventTime w la n
      ∧ (adaptiveCodedSolution cfg p).eventTime w la n < pl.bound (2 * a + 1) d
      ∧ AsksAt cfg p w la j b n

/-- **The sender answers as planned** (`AnswersRegular`): when it handles feedback of `j` that lists
block `b` in the window of a later attempt, the block is in its cache with an estimated capture at
most `maxLat` before, fewer than `arqBatchCap` blocks come before it in the queue of
retransmissions, and the dedicated `.audioRetx` lane to `j` has room for a batch of
retransmissions. -/
def AnswersRegular (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) {j : H} (b : ℕ)
    (pl : AttemptPlan H R cfg.sender j) (w : World H R) (la : ℕ+) (d : Draw H R) : Prop :=
  ∀ a, 1 ≤ a → a < pl.attempts → ∀ n epoch missing stats cs brought stamp,
    HandlesAt (adaptiveCodedSolution cfg p) w la n cfg.sender
      (.received j (.feedback epoch missing stats, cs) brought stamp) → b ∈ missing →
    pl.bound (2 * a) d ≤ (adaptiveCodedSolution cfg p).eventTime w la n →
    (adaptiveCodedSolution cfg p).eventTime w la n < pl.bound (2 * a + 1) d →
    (∃ e ∈ (hostAt cfg p w la n cfg.sender).cache, e.1 = b
      ∧ (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n) - e.2.2.1
        ≤ p.maxLat)
    ∧ onRetxCooldown p.retxCooldown ((hostAt cfg p w la n cfg.sender).lastRetx j)
        ((w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)) b = false
    ∧ arqPaced p (hostAt cfg p w la n cfg.sender) j
        ((w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)) = true
    ∧ (retransmissionQueue (hostAt cfg p w la n cfg.sender) j missing).idxOf b < p.arqBatchCap
    ∧ HasRoom cfg p (hostAt cfg p w la n cfg.sender).log
      ((w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)) .audioRetx j
      p.arqBatchCap (p.arqBatchCap * cfg.capBlock)

/-- **The message times are as planned** (`TimesRegular`): those of the first request and of the
first retransmission of every later attempt lie in their windows. -/
def TimesRegular {m : Told H R} (f : Member m) (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    {j : H} (b : ℕ) (pl : AttemptPlan H R cfg.sender j) (w : World H R) (la : ℕ+)
    (d : Draw H R) : Prop :=
  ∀ a, a + 1 < pl.attempts → ∀ x ∈ [CountedMessage.request a, .retransmission a], ∀ n l,
    x.IsFirst cfg p b pl w la d n l →
    InWindow (x.windowStart f p.fecK b pl d) pl.length
      (streamingMsgTimes f d (x.host cfg.sender j) (x.dest cfg.sender j)
        ((adaptiveCodedSolution cfg p).eventTime w la n))

/-- **The windows are as far apart as planned** (`SpacedRegular`): those of the message times of
attempts `s` apart are at least `gap s` apart. -/
def SpacedRegular {m : Told H R} (f : Member m) (b : ℕ) {i j : H} (pl : AttemptPlan H R i j)
    (d : Draw H R) : Prop :=
  ∀ a s, 1 ≤ s → a + s < pl.attempts →
    SpacedRounds (fun side => roundStart f b pl a side d)
      (fun side => roundStart f b pl (a + s) side d) (pl.length + pl.gap s)

/-- **The attempts of a plan go as planned in a run** (`AttemptsRegular`), for block `b` and the
receiver `j`. -/
structure AttemptsRegular {m : Told H R} (f : Member m) (cfg : ToldConfig H R ℝ)
    (p : ProtocolParams ℝ) {j : H} (b : ℕ) (pl : AttemptPlan H R cfg.sender j) (w : World H R)
    (la : ℕ+) (d : Draw H R) : Prop where
  handover : HandoversRegular cfg p b pl w la d
  asks : AsksRegular cfg p b pl w la d
  answers : AnswersRegular cfg p b pl w la d
  times : TimesRegular f cfg p b pl w la d
  spaced : SpacedRegular f b pl d

/-- **Some message that counts arrives late** (`AnyLate`), for block `b`, the receiver `j` and the
deadline `tDead`. -/
def AnyLate {m : Told H R} (f : Member m) (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) {j : H}
    (b : ℕ) (pl : AttemptPlan H R cfg.sender j) (w : World H R) (la : ℕ+) (d : Draw H R)
    (tDead : Time) : Prop :=
  ∃ x : CountedMessage, x.Counts ((p.fecK : ℕ) + p.fecParities) pl.attempts
    ∧ x.ArrivesLate f cfg p b pl w la d tDead

/-- The frames that host `h` holds at true time `t` of the run: those that it holds after an event
that the run handles at or before `t`. -/
def heldAt {Msg : Type} (σ : CodedSolution H R Msg) (w : World H R) (la : ℕ+) (h : H) (t : Time) :
    Set ℕ :=
  {x | ∃ n, σ.eventTime w la n ≤ t ∧ x ∈ (σ.states w la (n + 1)).held h}

end Attempts

/-! ## What fails when a block is missed -/

section Missed

variable {H : Type} {R : ℕ} [DecidableEq H] {m : Told H R} {f : Member m} {cfg : ToldConfig H R ℝ}
  {p : ProtocolParams ℝ} {w : World H R} {la : ℕ+} {d : Draw H R} {j : H} {b : ℕ}
  {pl : AttemptPlan H R cfg.sender j} {tDead : Time}

/-- **A message of the run that is not lost arrives**, in a world whose network delivers as the draw
says. -/
theorem arrives_of_not_lost (hdel : ∀ i j s q, w.network.deliver i j s q = d.delivery f i j s q)
    (hpass : ∀ T : Time, ∃ n, T < (adaptiveCodedSolution cfg p).eventTime w la n) {n l : ℕ} {h : H}
    {s : H × Msg H R ℝ × CodedSend}
    (hs : (sendsAt (adaptiveCodedSolution cfg p) w la n h)[l]? = some s)
    (hlost : ¬ d.lost f h s.1 ((adaptiveCodedSolution cfg p).eventTime w la n)
      (numberAt (adaptiveCodedSolution cfg p) w la h s.1 n l)) :
    ∃ n' q msg, n + 1 ≤ n'
      ∧ earliest (((adaptiveCodedSolution cfg p).states w la n').toState.key w)
          ((adaptiveCodedSolution cfg p).states w la n').toState.due = some (.arrival q)
      ∧ ((adaptiveCodedSolution cfg p).states w la n').inFlight[q]? = some msg
      ∧ (adaptiveCodedSolution cfg p).eventTime w la n'
        = d.observed f h s.1 ((adaptiveCodedSolution cfg p).eventTime w la n)
          (numberAt (adaptiveCodedSolution cfg p) w la h s.1 n l)
      ∧ msg.origin = h ∧ msg.destination = s.1
      ∧ msg.contents = (s.2.1, s.2.2.authorize
        (((adaptiveCodedSolution cfg p).states w la (n + 1)).held h)) :=
  message_arrives (adaptiveCodedSolution cfg p) w la hpass hs (by
    rw [hdel]
    exact ite_eq_right hlost)

/-- **A symbol of the sender that is not lost arrives.** -/
theorem symbol_arrives (hs : w.sender = cfg.sender)
    (hfirst : ∀ b, w.source.first b = b * cfg.capBlock)
    (hdel : ∀ i j s q, w.network.deliver i j s q = d.delivery f i j s q)
    (hpass : ∀ T : Time, ∃ n, T < (adaptiveCodedSolution cfg p).eventTime w la n) {n l : ℕ}
    {s : H × Msg H R ℝ × CodedSend}
    (hsend : (sendsAt (adaptiveCodedSolution cfg p) w la n cfg.sender)[l]? = some s) (hj : s.1 = j)
    {grp : FecGroup} {idx : ℕ} (hc : s.2.2 = .fec grp idx)
    (hlost : ¬ d.lost f cfg.sender j ((adaptiveCodedSolution cfg p).eventTime w la n)
      (numberAt (adaptiveCodedSolution cfg p) w la cfg.sender j n l)) :
    ∃ n' q msg, earliest (((adaptiveCodedSolution cfg p).states w la n').toState.key w)
          ((adaptiveCodedSolution cfg p).states w la n').toState.due = some (.arrival q)
      ∧ ((adaptiveCodedSolution cfg p).states w la n').inFlight[q]? = some msg
      ∧ (adaptiveCodedSolution cfg p).eventTime w la n'
        = d.observed f cfg.sender j ((adaptiveCodedSolution cfg p).eventTime w la n)
          (numberAt (adaptiveCodedSolution cfg p) w la cfg.sender j n l)
      ∧ msg.destination = j ∧ msg.contents.2 = .fec grp idx := by
  subst hj
  obtain ⟨n', q, msg, -, he, hq, ht, -, hdest, hcont⟩ :=
    arrives_of_not_lost hdel hpass hsend hlost
  refine ⟨n', q, msg, he, hq, ht, hdest, ?_⟩
  have hneeds := symbol_needs_held cfg p w la hs hfirst n (List.mem_of_getElem? hsend)
  rw [hc] at hneeds
  rw [hcont]
  simp only [hc, CodedSend.authorize]
  exact ite_eq_left hneeds

/-- A block that a host holds after an event at or before `t` is held at `t`. -/
theorem subset_heldAt {Msg : Type} {σ : CodedSolution H R Msg} {h : H} {t : Time} {F : Finset ℕ}
    {n : ℕ} (ht : σ.eventTime w la n ≤ t) (hF : F ⊆ (σ.states w la (n + 1)).held h) :
    (F : Set ℕ) ⊆ heldAt σ w la h t :=
  fun _ hx => ⟨n, ht, hF hx⟩

/-- **A symbol that arrives in time with the block's own symbol gives the block**: the first
transmission and the retransmissions. -/
theorem held_of_own_symbol {n q : ℕ} {msg : InFlight H (Msg H R ℝ × CodedSend)}
    (he : earliest (((adaptiveCodedSolution cfg p).states w la n).toState.key w)
      ((adaptiveCodedSolution cfg p).states w la n).toState.due = some (.arrival q))
    (hq : ((adaptiveCodedSolution cfg p).states w la n).inFlight[q]? = some msg)
    (hdest : msg.destination = j)
    (hc : msg.contents.2 = .fec (fecGroup p.fecK cfg.capBlock (b / (p.fecK : ℕ)))
      (b % (p.fecK : ℕ)))
    (ht : (adaptiveCodedSolution cfg p).eventTime w la n ≤ tDead) :
    (Finset.Ico (b * cfg.capBlock) ((b + 1) * cfg.capBlock) : Set ℕ)
      ⊆ heldAt (adaptiveCodedSolution cfg p) w la j tDead := by
  have h := codedState_blockFrames_subset_held_of_arrival (adaptiveCodedSolution cfg p) w la p.fecK
    cfg.capBlock b n q msg (b % (p.fecK : ℕ)) he hq hc (Or.inl rfl) (N := n + 1) le_rfl
  rw [hdest] at h
  exact subset_heldAt ht h

/-- The block at whose handover a symbol of the group is sent is in the group. -/
theorem symbolBlock_div (k : ℕ+) (b idx : ℕ) : symbolBlock k b idx / (k : ℕ) = b / (k : ℕ) := by
  have hk := k.pos
  have hlt : min idx ((k : ℕ) - 1) < (k : ℕ) := by omega
  unfold symbolBlock
  rw [Nat.mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt hlt, Nat.add_zero]

/-- The block's own symbol is sent at its handover. -/
theorem symbolBlock_own (k : ℕ+) (b : ℕ) : symbolBlock k b (b % (k : ℕ)) = b := by
  have hk := k.pos
  have hlt := Nat.mod_lt b hk
  unfold symbolBlock
  rw [min_eq_left (by omega), Nat.div_add_mod']

/-- **Every symbol of the group of the block is sent in its window**, in a run that goes as planned:
at the handover of its block. -/
theorem symbol_sentIn (hs : w.sender = cfg.sender) (hj : j ∈ cfg.remotes)
    (hpass : ∀ T : Time, ∃ n, T < (adaptiveCodedSolution cfg p).eventTime w la n)
    (hreg : AttemptsRegular f cfg p b pl w la d) {idx : ℕ}
    (hidx : idx < (p.fecK : ℕ) + p.fecParities) :
    ∃ n, (hostAt cfg p w la n cfg.sender).capCount = symbolBlock p.fecK b idx
      ∧ (adaptiveCodedSolution cfg p).eventTime w la n
        = w.source.handed (symbolBlock p.fecK b idx)
      ∧ ∃ l, SentIn (adaptiveCodedSolution cfg p) w la cfg.sender j
        ((CountedMessage.symbol idx).content p.fecK cfg.capBlock b) (pl.bound 0 d)
        (pl.bound ((CountedMessage.symbol idx).last (b % (p.fecK : ℕ)) pl.attempts) d) n l := by
  have hk := p.fecK.pos
  have hKpos := pl.attempts_pos
  have hmodlt := Nat.mod_lt b hk
  set g := b / (p.fecK : ℕ) with hg
  have hb : g * (p.fecK : ℕ) + b % (p.fecK : ℕ) = b := Nat.div_add_mod' b _
  have hdiv : symbolBlock p.fecK b idx / (p.fecK : ℕ) = g := symbolBlock_div _ _ _
  obtain ⟨n, hat, ht, hcount⟩ := handover_step cfg p w la hs hpass (symbolBlock p.fecK b idx)
  obtain ⟨⟨h0, h1⟩, hne, hroom, hcached⟩ := hreg.handover _ hdiv n hat
  -- the message of a handover is an entry of what the sender sends
  have hentry : ∀ {msg : Msg H R ℝ}, (j, msg, some (g, idx))
      ∈ (stepHost Nat.floor Int.floor cfg p cfg.sender (hostAt cfg p w la n cfg.sender)
        ⟨(w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n),
          .handed ((w.source.brings (symbolBlock p.fecK b idx)).map fun k => (k, w.target k))
            (w.source.reported (symbolBlock p.fecK b idx))⟩).2.sends →
      (adaptiveCodedSolution cfg p).eventTime w la n
        < pl.bound ((CountedMessage.symbol idx).last (b % (p.fecK : ℕ)) pl.attempts) d →
      ∃ l, SentIn (adaptiveCodedSolution cfg p) w la cfg.sender j
        ((CountedMessage.symbol idx).content p.fecK cfg.capBlock b) (pl.bound 0 d)
        (pl.bound ((CountedMessage.symbol idx).last (b % (p.fecK : ℕ)) pl.attempts) d) n l := by
    intro msg hmsg hlt
    obtain ⟨l, hl⟩ := List.mem_iff_getElem?.1 (mem_sendsAt_of_mem_sends hat hmsg)
    exact ⟨l, ⟨_, hl, rfl, rfl⟩, h0, hlt⟩
  refine ⟨n, hcount, ht, ?_⟩
  by_cases hik : idx < (p.fecK : ℕ)
  · -- a systematic symbol, at the handover of its block
    have hblk : symbolBlock p.fecK b idx = g * (p.fecK : ℕ) + idx := by
      unfold symbolBlock
      rw [min_eq_left (by omega)]
    have hmod : symbolBlock p.fecK b idx % (p.fecK : ℕ) = idx := by
      rw [hblk, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hik]
    obtain ⟨msg, hmsg⟩ := (handed_symbols_sent hj hne hroom).1
    rw [hcount, hdiv, hmod] at hmsg
    refine hentry hmsg (lt_of_lt_of_eq h1 ?_)
    congr 1
    simp only [CountedMessage.last]
    have hiff : symbolBlock p.fecK b idx = b ↔ idx = b % (p.fecK : ℕ) := by
      rw [hblk]
      omega
    simp only [hiff]
  · -- a parity symbol, at the handover of the last block of the group
    have hgrp : (symbolBlock p.fecK b idx + 1) % (p.fecK : ℕ) = 0 := by
      unfold symbolBlock
      rw [min_eq_right (by omega), show b / (p.fecK : ℕ) * (p.fecK : ℕ) + ((p.fecK : ℕ) - 1) + 1
        = (b / (p.fecK : ℕ) + 1) * (p.fecK : ℕ) by rw [Nat.succ_mul]; omega]
      exact Nat.mul_mod_left _ _
    obtain ⟨msg, hmsg⟩ := (handed_symbols_sent hj hne hroom).2 (by rw [hcount]; exact hgrp)
      (hcached hgrp) (idx - (p.fecK : ℕ)) (by omega)
    rw [hcount, hdiv, Nat.add_sub_cancel' (not_lt.1 hik)] at hmsg
    refine hentry hmsg (lt_of_lt_of_le h1 ?_)
    have hlast : (CountedMessage.symbol idx).last (b % (p.fecK : ℕ)) pl.attempts
        = 2 * pl.attempts - 1 := by
      simp only [CountedMessage.last]
      exact ite_eq_right (by omega)
    rw [hlast]
    refine pl.bound_mono d ?_
    split_ifs <;> omega

/-- **A symbol of the group is first sent at the handover of its block** (`symbol_time`), in a run
that goes as planned. -/
theorem symbol_time (hs : w.sender = cfg.sender) (hj : j ∈ cfg.remotes)
    (hpass : ∀ T : Time, ∃ n, T < (adaptiveCodedSolution cfg p).eventTime w la n)
    (hreg : AttemptsRegular f cfg p b pl w la d) {idx : ℕ}
    (hidx : idx < (p.fecK : ℕ) + p.fecParities) {n l : ℕ}
    (hfst : (CountedMessage.symbol idx).IsFirst cfg p b pl w la d n l) :
    (adaptiveCodedSolution cfg p).eventTime w la n
      = w.source.handed (symbolBlock p.fecK b idx) := by
  obtain ⟨n₀, hat, ht₀, l₀, hl₀⟩ := symbol_sentIn hs hj hpass hreg hidx
  have hle : n ≤ n₀ := by
    rcases hfst.2 n₀ l₀ hl₀ with h1 | ⟨h1, -⟩
    · exact h1.le
    · exact h1.le
  refine le_antisymm (ht₀ ▸ CodedSolution.eventTime_mono _ w la hle) ?_
  rw [← ht₀]
  refine CodedSolution.eventTime_mono _ w la ?_
  -- the symbol is not sent before the handover of its block
  obtain ⟨s, hsend, -, hc⟩ := hfst.1.1
  have hcount : ((adaptiveCodedSolution cfg p).states w la n₀).handedNext
      = symbolBlock p.fecK b idx := by
    rw [← (hostAt_sender cfg p w la hs n₀).1]
    exact hat
  have hnext : symbolBlock p.fecK b idx
      < ((adaptiveCodedSolution cfg p).states w la (n + 1)).handedNext := by
    have hc' : s.2.2 = .fec (fecGroup p.fecK cfg.capBlock (b / (p.fecK : ℕ))) idx := hc
    rcases symbolBefore_of_sendsAt cfg p w la hs n (List.mem_of_getElem? hsend) with h1
      | ⟨g, i, hgi, hsym⟩
    · rw [h1] at hc'
      exact absurd hc' nofun
    · rw [hgi] at hc'
      obtain ⟨hg, rfl⟩ := CodedSend.fec.inj hc'
      obtain rfl := fecGroup_injective p.fecK cfg.capBlock hg
      have hk := p.fecK.pos
      unfold symbolBlock
      rcases hsym with ⟨hik, h1⟩ | h1
      · rw [min_eq_left (by omega)]
        exact h1
      · rw [Nat.succ_mul] at h1
        have := min_le_right i ((p.fecK : ℕ) - 1)
        omega
  by_contra hlt
  have h2 : ((adaptiveCodedSolution cfg p).states w la (n + 1)).handedNext
      ≤ ((adaptiveCodedSolution cfg p).states w la n₀).handedNext :=
    handedNext_mono (adaptiveCodedSolution cfg p) w la (by omega)
  omega

/-- **The own symbol and the retransmissions that arrive in time give the block**: when the block is
missed and the first such message of a kind is not late, it is lost. -/
theorem lost_of_missed (hs : w.sender = cfg.sender)
    (hfirst : ∀ b, w.source.first b = b * cfg.capBlock)
    (hdel : ∀ i j s q, w.network.deliver i j s q = d.delivery f i j s q)
    (hpass : ∀ T : Time, ∃ n, T < (adaptiveCodedSolution cfg p).eventTime w la n)
    (hmiss : ¬ (Finset.Ico (b * cfg.capBlock) ((b + 1) * cfg.capBlock) : Set ℕ)
      ⊆ heldAt (adaptiveCodedSolution cfg p) w la j tDead) {n l : ℕ}
    {s : H × Msg H R ℝ × CodedSend}
    (hsend : (sendsAt (adaptiveCodedSolution cfg p) w la n cfg.sender)[l]? = some s) (hj : s.1 = j)
    (hc : s.2.2 = .fec (fecGroup p.fecK cfg.capBlock (b / (p.fecK : ℕ))) (b % (p.fecK : ℕ)))
    (hlate : ¬ d.lost f cfg.sender j ((adaptiveCodedSolution cfg p).eventTime w la n)
        (numberAt (adaptiveCodedSolution cfg p) w la cfg.sender j n l) →
      ¬ tDead < d.observed f cfg.sender j ((adaptiveCodedSolution cfg p).eventTime w la n)
        (numberAt (adaptiveCodedSolution cfg p) w la cfg.sender j n l)) :
    d.lost f cfg.sender j ((adaptiveCodedSolution cfg p).eventTime w la n)
      (numberAt (adaptiveCodedSolution cfg p) w la cfg.sender j n l) := by
  by_contra hlost
  obtain ⟨n', q, msg, he, hq, ht, hdest, hcont⟩ :=
    symbol_arrives hs hfirst hdel hpass hsend hj hc hlost
  exact hmiss (held_of_own_symbol he hq hdest hcont (ht.trans_le (not_lt.1 (hlate hlost))))

/-- **The own symbol is lost** when the block is missed. -/
theorem own_symbol_fails (hs : w.sender = cfg.sender) (hj : j ∈ cfg.remotes)
    (hfirst : ∀ b, w.source.first b = b * cfg.capBlock)
    (hdel : ∀ i j s q, w.network.deliver i j s q = d.delivery f i j s q)
    (hpass : ∀ T : Time, ∃ n, T < (adaptiveCodedSolution cfg p).eventTime w la n)
    (hreg : AttemptsRegular f cfg p b pl w la d)
    (hlate : ¬ AnyLate f cfg p b pl w la d tDead)
    (hmiss : ¬ (Finset.Ico (b * cfg.capBlock) ((b + 1) * cfg.capBlock) : Set ℕ)
      ⊆ heldAt (adaptiveCodedSolution cfg p) w la j tDead) :
    (CountedMessage.symbol (b % (p.fecK : ℕ))).Fails f cfg p b pl w la d := by
  have hcounts : b % (p.fecK : ℕ) < (p.fecK : ℕ) + p.fecParities :=
    Nat.lt_add_right p.fecParities (Nat.mod_lt b p.fecK.pos)
  obtain ⟨n₀, -, -, l₀, h₀⟩ := symbol_sentIn hs hj hpass hreg hcounts
  obtain ⟨n, l, hfst⟩ := h₀.exists_first
  obtain ⟨s, hsend, hj', hc⟩ := hfst.1.1
  exact ⟨n, l, hfst, lost_of_missed hs hfirst hdel hpass hmiss hsend hj' hc fun hlost ht =>
    hlate ⟨.symbol (b % (p.fecK : ℕ)), hcounts, n, l, hfst, hlost, ht⟩⟩

/-- **The request or the retransmission of every later attempt is lost** when the block is missed.
-/
theorem round_fails (hs : w.sender = cfg.sender) (hj : j ∈ cfg.remotes)
    (hfirst : ∀ b, w.source.first b = b * cfg.capBlock)
    (hdel : ∀ i j s q, w.network.deliver i j s q = d.delivery f i j s q)
    (hpass : ∀ T : Time, ∃ n, T < (adaptiveCodedSolution cfg p).eventTime w la n)
    (hreg : AttemptsRegular f cfg p b pl w la d)
    (hlate : ¬ AnyLate f cfg p b pl w la d tDead)
    (hdead : pl.bound (2 * pl.attempts - 1) d ≤ tDead)
    (hmiss : ¬ (Finset.Ico (b * cfg.capBlock) ((b + 1) * cfg.capBlock) : Set ℕ)
      ⊆ heldAt (adaptiveCodedSolution cfg p) w la j tDead) {a : ℕ} (ha : a + 1 < pl.attempts) :
    (CountedMessage.request a).Fails f cfg p b pl w la d
      ∨ (CountedMessage.retransmission a).Fails f cfg p b pl w la d := by
  have hjs : j ≠ cfg.sender := by
    have h := (List.mem_filter.1 hj).2
    exact of_decide_eq_true h
  have hle : pl.bound (2 * (a + 1) + 1) d ≤ tDead :=
    (pl.bound_mono d (show 2 * (a + 1) + 1 ≤ 2 * pl.attempts - 1 by omega)).trans hdead
  have hnot : ∀ n, (adaptiveCodedSolution cfg p).eventTime w la n < pl.bound (2 * (a + 1) + 1) d →
      ¬ Finset.Ico (b * cfg.capBlock) ((b + 1) * cfg.capBlock)
        ⊆ ((adaptiveCodedSolution cfg p).states w la n).held j := fun n hn hsub =>
    hmiss (subset_heldAt (hn.le.trans hle) (hsub.trans
      (codedSolution_held_mono (adaptiveCodedSolution cfg p) w la j (Nat.le_succ n))))
  rcases hreg.asks (a + 1) (Nat.le_add_left 1 a) ha with ⟨n, hn, hsub⟩ | ⟨n₀, h0, h1, hasks⟩
  · exact absurd hsub (hnot n hn)
  -- the request
  obtain ⟨s₀, hs₀, hd₀, epoch₀, missing₀, stats₀, hc₀, hb₀⟩ :=
    request_sent_of_asksAt hjs hasks (hnot n₀ h1)
  obtain ⟨l₀, hl₀⟩ := List.mem_iff_getElem?.1 hs₀
  have hsent : SentIn (adaptiveCodedSolution cfg p) w la j cfg.sender
      ((CountedMessage.request a).content p.fecK cfg.capBlock b) (pl.bound (2 * (a + 1)) d)
      (pl.bound (2 * (a + 1) + 1) d) n₀ l₀ :=
    ⟨⟨s₀, hl₀, hd₀, epoch₀, missing₀, stats₀, hc₀, hb₀⟩, h0, h1⟩
  obtain ⟨n₁, l₁, hfst₁⟩ := hsent.exists_first
  obtain ⟨s₁, hsend₁, hd₁, epoch, missing, stats, hc₁, hb₁⟩ := hfst₁.1.1
  by_cases hlost₁ : d.lost f j cfg.sender ((adaptiveCodedSolution cfg p).eventTime w la n₁)
      (numberAt (adaptiveCodedSolution cfg p) w la j cfg.sender n₁ l₁)
  · exact Or.inl ⟨n₁, l₁, hfst₁, hlost₁⟩
  refine Or.inr ?_
  -- the request arrives in its window
  obtain ⟨n₂, q₂, msg₂, hn₂, he₂, hq₂, ht₂, horig₂, hdest₂, hcont₂⟩ :=
    arrives_of_not_lost hdel hpass hsend₁ (by rw [hd₁]; exact hlost₁)
  rw [hd₁] at ht₂ hdest₂
  have hin : (adaptiveCodedSolution cfg p).eventTime w la n₂ < pl.bound (2 * (a + 1) + 1) d := by
    by_contra hge
    exact hlate ⟨.request a, ha, n₁, l₁, hfst₁, hlost₁, (not_lt.1 hge).trans_eq ht₂⟩
  have hfrom : pl.bound (2 * (a + 1)) d ≤ (adaptiveCodedSolution cfg p).eventTime w la n₂ :=
    hfst₁.1.2.1.trans (CodedSolution.eventTime_mono _ w la (by omega))
  have hat : HandlesAt (adaptiveCodedSolution cfg p) w la n₂ cfg.sender
      (.received j (.feedback epoch missing stats, s₁.2.2.authorize
          (((adaptiveCodedSolution cfg p).states w la (n₁ + 1)).held j))
        (((adaptiveCodedSolution cfg p).states w la n₂).brought msg₂)
        ((w.clock cfg.sender).read msg₂.reached)) := by
    obtain ⟨ht, hv, -⟩ := arrival_step (adaptiveCodedSolution cfg p) w la he₂ hq₂
    unfold HandlesAt
    rw [hv, hdest₂, Function.update_self, horig₂, hcont₂, hc₁, ht]
  -- the sender answers
  obtain ⟨hcache, hcool, hpaced, hidx, hroom⟩ := hreg.answers (a + 1) (Nat.le_add_left 1 a) ha n₂
    epoch missing stats _ _ _ hat hb₁ hfrom hin
  obtain ⟨rmsg, hrmsg⟩ := feedback_retransmission_sent (cfg := cfg) (p := p) (epoch := epoch)
    (stats := stats)
    (brought := (((adaptiveCodedSolution cfg p).states w la n₂).brought msg₂).sort (· ≤ ·))
    (stamp := (w.clock cfg.sender).read msg₂.reached) hb₁ hcache hcool hpaced hidx hroom
  obtain ⟨l₃, hl₃⟩ := List.mem_iff_getElem?.1 (mem_sendsAt_of_mem_sends hat hrmsg)
  have hsent₃ : SentIn (adaptiveCodedSolution cfg p) w la cfg.sender j
      ((CountedMessage.retransmission a).content p.fecK cfg.capBlock b) (pl.bound (2 * (a + 1)) d)
      (pl.bound (2 * (a + 1) + 1) d) n₂ l₃ := ⟨⟨_, hl₃, rfl, rfl⟩, hfrom, hin⟩
  obtain ⟨n₄, l₄, hfst₄⟩ := hsent₃.exists_first
  obtain ⟨s₄, hsend₄, hj₄, hc₄⟩ := hfst₄.1.1
  exact ⟨n₄, l₄, hfst₄, lost_of_missed hs hfirst hdel hpass hmiss hsend₄ hj₄ hc₄
    fun hlost ht => hlate ⟨.retransmission a, ha, n₄, l₄, hfst₄, hlost, ht⟩⟩

/-- **As many other symbols as there are parity symbols are lost** when the block is missed. -/
theorem symbols_fail (hs : w.sender = cfg.sender) (hj : j ∈ cfg.remotes)
    (hfirst : ∀ b, w.source.first b = b * cfg.capBlock)
    (hdel : ∀ i j s q, w.network.deliver i j s q = d.delivery f i j s q)
    (hpass : ∀ T : Time, ∃ n, T < (adaptiveCodedSolution cfg p).eventTime w la n)
    (hreg : AttemptsRegular f cfg p b pl w la d)
    (hlate : ¬ AnyLate f cfg p b pl w la d tDead)
    (hmiss : ¬ (Finset.Ico (b * cfg.capBlock) ((b + 1) * cfg.capBlock) : Set ℕ)
      ⊆ heldAt (adaptiveCodedSolution cfg p) w la j tDead) :
    ∃ S ⊆ (Finset.range ((p.fecK : ℕ) + p.fecParities)).erase (b % (p.fecK : ℕ)),
      S.card = p.fecParities
        ∧ ∀ idx ∈ S, (CountedMessage.symbol idx).Fails f cfg p b pl w la d := by
  classical
  set N := (p.fecK : ℕ) + p.fecParities with hN
  set F : Finset ℕ := (Finset.range N).filter fun idx =>
    (CountedMessage.symbol idx).Fails f cfg p b pl w la d with hF
  -- the symbols that do not fail arrive in time
  have harr : ∀ idx ∈ Finset.range N \ F, ∃ n q msg,
      earliest (((adaptiveCodedSolution cfg p).states w la n).toState.key w)
          ((adaptiveCodedSolution cfg p).states w la n).toState.due = some (.arrival q)
        ∧ ((adaptiveCodedSolution cfg p).states w la n).inFlight[q]? = some msg
        ∧ (adaptiveCodedSolution cfg p).eventTime w la n ≤ tDead
        ∧ msg.destination = j ∧ msg.contents.2
          = .fec (fecGroup p.fecK cfg.capBlock (b / (p.fecK : ℕ))) idx := by
    intro idx hidx
    obtain ⟨hidxN, hidxF⟩ := Finset.mem_sdiff.1 hidx
    obtain ⟨n₀, -, -, l₀, h₀⟩ := symbol_sentIn hs hj hpass hreg (Finset.mem_range.1 hidxN)
    obtain ⟨n, l, hfst⟩ := h₀.exists_first
    obtain ⟨s, hsend, hj', hc⟩ := hfst.1.1
    have hlost : ¬ d.lost f cfg.sender j ((adaptiveCodedSolution cfg p).eventTime w la n)
        (numberAt (adaptiveCodedSolution cfg p) w la cfg.sender j n l) := fun hlost =>
      hidxF (Finset.mem_filter.2 ⟨hidxN, n, l, hfst, hlost⟩)
    obtain ⟨n', q, msg, he, hq, ht, hdest, hcont⟩ :=
      symbol_arrives hs hfirst hdel hpass hsend hj' hc hlost
    refine ⟨n', q, msg, he, hq, ht.trans_le (not_lt.1 fun hgt => ?_), hdest, hcont⟩
    exact hlate ⟨.symbol idx, Finset.mem_range.1 hidxN, n, l, hfst, hlost, hgt⟩
  have hfew : (Finset.range N \ F).card < (p.fecK : ℕ) := by
    by_contra hge
    have hmsg0 : Nonempty (InFlight H (Msg H R ℝ × CodedSend)) := by
      have hpos : 0 < (Finset.range N \ F).card := lt_of_lt_of_le p.fecK.pos (not_lt.1 hge)
      obtain ⟨idx, hidx⟩ := Finset.card_pos.1 hpos
      obtain ⟨-, -, msg, -⟩ := harr idx hidx
      exact ⟨msg⟩
    choose! n q msg he hq ht hdest hcont using harr
    obtain ⟨idx, hidx, hsub⟩ := block_held_of_arrivals (adaptiveCodedSolution cfg p) w la p.fecK
      cfg.capBlock b (not_lt.1 hge) he hq hdest hcont
    exact hmiss (subset_heldAt (ht idx hidx) hsub)
  have hcard : N - ((p.fecK : ℕ) - 1) ≤ F.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (show F ⊆ Finset.range N from
      Finset.filter_subset _ _)
    rw [Finset.card_range] at h1
    omega
  have hk := p.fecK.pos
  obtain ⟨S, hS, hScard⟩ := Finset.exists_subset_card_eq (s := F.erase (b % (p.fecK : ℕ)))
    (n := p.fecParities) (by
      have h1 := Finset.pred_card_le_card_erase (s := F) (a := b % (p.fecK : ℕ))
      omega)
  refine ⟨S, fun idx hidx => ?_, hScard, fun idx hidx => ?_⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_erase.1 (hS hidx)
    exact Finset.mem_erase.2 ⟨h1, (Finset.mem_filter.1 h2).1⟩
  · exact (Finset.mem_filter.1 (Finset.mem_erase.1 (hS hidx)).2).2

end Missed

/-! ## The messages that the bound counts as messages that the run chooses -/

section Rules

open scoped Unisono.Spec.StreamingWorld.RunMeasurable

variable {H : Type} {R : ℕ}

/-- The reading of the clock of host `h` at boundary `k`, for boundaries `φ` that are functions of
the parts `scheduleOf i j` of the draw; the largest reading so far. -/
def boundaryReading {m : Told H R} (f : Member m) {i j : H}
    (φ : ℕ → ((p : scheduleParts (R := R) i j) → p.1.Val) → Time) (h : H) (k : ℕ)
    (d : Draw H R) : ℝ :=
  fifoMax (fun k' => d.readingAtM f h (φ k' (scheduleOf i j d))) k

/-- The reading of a clock at a boundary is a measurable function of the draw. -/
theorem measurable_boundaryReading {m : Told H R} (f : Member m) {i j : H}
    {φ : ℕ → ((p : scheduleParts (R := R) i j) → p.1.Val) → Time} (hφ : ∀ k, Measurable (φ k))
    (h : H) (k : ℕ) : Measurable (boundaryReading f φ h k) :=
  Finset.measurable_range_sup'' fun k' _ =>
    measurable_readingAtM f h ((hφ k').comp (measurable_scheduleOf i j))

/-- The reading of a clock at a boundary does not depend on the jitters and drops of the
messages. -/
theorem boundaryReading_maskDraw {m : Told H R} (f : Member m) {i j : H}
    (φ : ℕ → ((p : scheduleParts (R := R) i j) → p.1.Val) → Time) (h : H) (k : ℕ)
    (c : H × H → ℕ) (d : Draw H R) :
    boundaryReading f φ h k (maskDraw c d) = boundaryReading f φ h k d := by
  simp only [boundaryReading, scheduleOf_maskDraw]
  rfl

/-- On a regular draw, the reading of a clock at a boundary of a plan is its reading there. -/
theorem boundaryReading_eq {m : Told H R} {f : Member m} {i j : H} {d : Draw H R}
    (hd : d.Regular f) {φ : ℕ → ((p : scheduleParts (R := R) i j) → p.1.Val) → Time}
    (hφ : Monotone fun k => φ k (scheduleOf i j d)) (h : H) (k : ℕ) :
    boundaryReading f φ h k d = d.reading f h (φ k (scheduleOf i j d)) := by
  have hst : StrictMono (d.reading f h) := fun x y hxy => by
    have := clockAdvance_strictMono (hd.clock_continuous h) hxy
    rw [Draw.reading_eq, Draw.reading_eq]
    linarith
  unfold boundaryReading
  simp only [Draw.readingAtM_eq hd]
  exact fifoMax_eq_of_mono (hst.monotone.comp hφ) k

namespace CountedMessage

variable [MeasurableSpace H]

/-- The contents of a message that counts are a measurable condition. -/
theorem measurableSet_content (k : ℕ+) (bs b : ℕ) (x : CountedMessage) :
    MeasurableSet (x.content k bs b : Set (Msg H R ℝ × CodedSend)) := by
  have hsym : ∀ s : CodedSend, MeasurableSet {x : Msg H R ℝ × CodedSend | x.2 = s} := fun s =>
    measurable_snd (MeasurableSet.of_discrete (s := {s}))
  cases x with
  | symbol idx => exact hsym _
  | retransmission a => exact hsym _
  | request a =>
    set T : Set (ℕ × List ℕ × List (Fin R × SpeakerStats)) := {y | b ∈ y.2.1} with hT
    have hTm : MeasurableSet T := by
      have hlist : MeasurableSet {l : List ℕ | b ∈ l} := by
        have hset : {l : List ℕ | b ∈ l} = ⋃ k : ℕ, {l | ∃ s ∈ ({b} : Set ℕ), l[k]? = some s} := by
          ext l
          simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_singleton_iff, exists_eq_left]
          exact List.mem_iff_getElem?
        rw [hset]
        exact MeasurableSet.iUnion fun k =>
          (RunMeasurable.measurable_list_getElem?_const measurable_id k)
            (measurableSet_exists_some (measurableSet_singleton b))
      exact (measurable_fst.comp measurable_snd) hlist
    have hset : {x : Msg H R ℝ × CodedSend | ∃ epoch missing stats,
          x.1 = .feedback epoch missing stats ∧ b ∈ missing}
        = (Msg.embed ∘ Prod.fst) ⁻¹' (Sum.inr '' (Sum.inr '' (Sum.inr '' (Sum.inr ''
          (Sum.inr '' T))))) := by
      ext ⟨msg, cs⟩
      cases msg <;> simp [Msg.embed, hT]
    have hemb : Measurable (Msg.embed (H := H) (R := R) (K := ℝ)) := comap_measurable _
    change MeasurableSet {x : Msg H R ℝ × CodedSend | ∃ epoch missing stats,
      x.1 = .feedback epoch missing stats ∧ b ∈ missing}
    rw [hset]
    exact (hemb.comp measurable_fst)
      hTm.inr_image.inr_image.inr_image.inr_image.inr_image

omit [MeasurableSpace H] in
/-- **The rule by which the run chooses a message that counts**: the first one of its kind in its
window. -/
def rule {m : Told H R} (f : Member m) {i j : H}
    (φ : ℕ → ((p : scheduleParts (R := R) i j) → p.1.Val) → Time) (k : ℕ+) (bs b K : ℕ)
    (x : CountedMessage) : SendRule H R (Msg H R ℝ) where
  host := x.host i j
  dest := x.dest i j
  content := x.content k bs b
  start := boundaryReading f φ (x.host i j) x.first
  stop := boundaryReading f φ (x.host i j) (x.last (b % (k : ℕ)) K)

/-- The rule of a message that counts can be decided along the run. -/
theorem decided_rule {m : Told H R} (f : Member m) {i j : H}
    {φ : ℕ → ((p : scheduleParts (R := R) i j) → p.1.Val) → Time} (hφ : ∀ k, Measurable (φ k))
    (k : ℕ+) (bs b K : ℕ) (x : CountedMessage) : (x.rule f φ k bs b K).Decided where
  content := x.measurableSet_content k bs b
  start := measurable_boundaryReading f hφ _ _
  stop := measurable_boundaryReading f hφ _ _
  start_mask := boundaryReading_maskDraw f φ _ _
  stop_mask := boundaryReading_maskDraw f φ _ _

/-- Different messages that count are different messages of the run. -/
theorem disjoint_rule [DecidableEq H] [Countable H] [DiscreteMeasurableSpace H] {m : Told H R}
    (f : Member m) {i j : H} (hij : i ≠ j)
    {φ : ℕ → ((p : scheduleParts (R := R) i j) → p.1.Val) → Time} (hφ : ∀ k, Measurable (φ k))
    (k : ℕ+) (bs b K : ℕ) {σ : CodedSolution H R (Msg H R ℝ)} (hσ : CodedMeasurableSolution σ)
    (la : ℕ+) {x y : CountedMessage} (hxy : x ≠ y) (t : ℕ ×ₗ ℕ) :
    Disjoint (((x.rule f φ k bs b K).message hσ m f la (decided_rule f hφ k bs b K x)).isAt t)
      (((y.rule f φ k bs b K).message hσ m f la (decided_rule f hφ k bs b K y)).isAt t) := by
  have hmono : ∀ (h : H) (d : Draw H R), Monotone fun k' => boundaryReading f φ h k' d :=
    fun h d => fifoMax_mono _
  have hsym : ∀ s s' : CodedSend, s ≠ s' → Disjoint {x : Msg H R ℝ × CodedSend | x.2 = s}
      {x | x.2 = s'} := fun s s' hne =>
    Set.disjoint_left.2 fun x hx hx' => hne (hx.symm.trans hx')
  refine SendRule.disjoint_message hσ (decided_rule f hφ k bs b K x)
    (decided_rule f hφ k bs b K y) ?_ t
  cases x with
  | symbol idx =>
    cases y with
    | symbol idx' =>
      refine Or.inr (Or.inr (Or.inl (hsym _ _ fun h => hxy ?_)))
      rw [(CodedSend.fec.inj h).2]
    | request a => exact Or.inl hij
    | retransmission a =>
      by_cases hidx : idx = b % (k : ℕ)
      · refine Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl fun d => ?_⟩))
        refine hmono i d (show last (b % (k : ℕ)) K (symbol idx) ≤ 2 * (a + 1) from ?_)
        simp only [last, hidx, ↓reduceIte]
        omega
      · exact Or.inr (Or.inr (Or.inl (hsym _ _ fun h => hidx (CodedSend.fec.inj h).2)))
  | request a =>
    cases y with
    | symbol idx' => exact Or.inl (Ne.symm hij)
    | request a' =>
      have hne : a ≠ a' := fun h => hxy (h ▸ rfl)
      refine Or.inr (Or.inr (Or.inr ⟨rfl, ?_⟩))
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl fun d => hmono j d (show 2 * (a + 1) + 1 ≤ 2 * (a' + 1) by omega)
      · exact Or.inr fun d => hmono j d (show 2 * (a' + 1) + 1 ≤ 2 * (a + 1) by omega)
    | retransmission a' => exact Or.inl (Ne.symm hij)
  | retransmission a =>
    cases y with
    | symbol idx' =>
      by_cases hidx : idx' = b % (k : ℕ)
      · refine Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr fun d => ?_⟩))
        refine hmono i d (show last (b % (k : ℕ)) K (symbol idx') ≤ 2 * (a + 1) from ?_)
        simp only [last, hidx, ↓reduceIte]
        omega
      · exact Or.inr (Or.inr (Or.inl (hsym _ _ fun h => hidx (CodedSend.fec.inj h).2.symm)))
    | request a' => exact Or.inl hij
    | retransmission a' =>
      have hne : a ≠ a' := fun h => hxy (h ▸ rfl)
      refine Or.inr (Or.inr (Or.inr ⟨rfl, ?_⟩))
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl fun d => hmono i d (show 2 * (a + 1) + 1 ≤ 2 * (a' + 1) by omega)
      · exact Or.inr fun d => hmono i d (show 2 * (a' + 1) + 1 ≤ 2 * (a + 1) by omega)

/-- The side of the round of a message that counts: of the link (`true`) or of its reverse. -/
def side : CountedMessage → Bool
  | symbol _ => true
  | request _ => false
  | retransmission _ => true

omit [MeasurableSpace H] in
/-- **A message that counts and is dropped, as read from the draw**: the message that the run
chooses by its rule is sent and dropped. -/
theorem mem_sentIn_of_dropped [DecidableEq H] [Countable H] [MeasurableSpace H]
    [DiscreteMeasurableSpace H] {m : Told H R} {f : Member m} {cfg : ToldConfig H R ℝ}
    {p : ProtocolParams ℝ} {w : World H R} {la : ℕ+} {d : Draw H R} {j : H} {b : ℕ}
    {pl : AttemptPlan H R cfg.sender j} (hd : d.Regular f)
    (hclock : ∀ h t, (w.clock h).read t = d.reading f h t)
    (hσ : CodedMeasurableSolution (adaptiveCodedSolution cfg p))
    (hst : ∀ n, (adaptiveCodedSolution cfg p).states w la n
      = codedStatesM (adaptiveCodedSolution cfg p) m f la n d)
    {φ : ℕ → ((p : scheduleParts (R := R) cfg.sender j) → p.1.Val) → Time}
    (hφ : ∀ k, Measurable (φ k)) (hφe : ∀ k, pl.bound k d = φ k (scheduleOf cfg.sender j d))
    {x : CountedMessage} {n l : ℕ} (hfst : x.IsFirst cfg p b pl w la d n l)
    (hdrop : d.dropped (x.host cfg.sender j) (x.dest cfg.sender j)
      (numberAt (adaptiveCodedSolution cfg p) w la (x.host cfg.sender j) (x.dest cfg.sender j) n l)
      = true) :
    d ∈ ((x.rule f φ p.fecK cfg.capBlock b pl.attempts).message hσ m f la
      (decided_rule f hφ p.fecK cfg.capBlock b pl.attempts x)).sentIn Set.univ
        {z | z.2 = true} := by
  have hmono : Monotone fun k => φ k (scheduleOf cfg.sender j d) := fun a a' haa => by
    simp only [← hφe]
    exact pl.bound_mono d haa
  have hread : ∀ (h : H) (k : ℕ),
      boundaryReading f φ h k d = (w.clock h).read (pl.bound k d) := fun h k => by
    rw [boundaryReading_eq hd hmono, ← hφe, hclock]
  refine ⟨toLex (n, l), Set.mem_univ _, ?_, ?_⟩
  · exact ((x.rule f φ p.fecK cfg.capBlock b pl.attempts).mem_isAt_iff hσ hst
      (decided_rule f hφ p.fecK cfg.capBlock b pl.attempts x) (hread _ _) (hread _ _) n l).2 hfst
  · have hnum := sentBefore_eq_numberAt hst n l (x.host cfg.sender j) (x.dest cfg.sender j)
    change d.dropped (x.host cfg.sender j) (x.dest cfg.sender j)
      (sentBefore (adaptiveCodedSolution cfg p) m f la (toLex (n, l)) d
        (x.host cfg.sender j, x.dest cfg.sender j)) = true
    rw [hnum]
    exact hdrop

omit [MeasurableSpace H] in
/-- **A message that counts is lost at its times or dropped**: a message whose first one of its kind
is lost may be lost to episodes in its windows, or it is dropped, as read from the draw. -/
theorem fails_cases [DecidableEq H] [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    {m : Told H R} {f : Member m} {cfg : ToldConfig H R ℝ} {p : ProtocolParams ℝ} {w : World H R}
    {la : ℕ+} {d : Draw H R} {j : H} {b : ℕ} {pl : AttemptPlan H R cfg.sender j}
    (hd : d.Regular f) (hsh : d.Shaped f) (hclock : ∀ h t, (w.clock h).read t = d.reading f h t)
    (hσ : CodedMeasurableSolution (adaptiveCodedSolution cfg p))
    (hst : ∀ n, (adaptiveCodedSolution cfg p).states w la n
      = codedStatesM (adaptiveCodedSolution cfg p) m f la n d)
    {φ : ℕ → ((p : scheduleParts (R := R) cfg.sender j) → p.1.Val) → Time}
    (hφ : ∀ k, Measurable (φ k)) (hφe : ∀ k, pl.bound k d = φ k (scheduleOf cfg.sender j d))
    {x : CountedMessage} (htimes : ∀ n l, x.IsFirst cfg p b pl w la d n l →
      InWindow (x.windowStart f p.fecK b pl d) pl.length
        (streamingMsgTimes f d (x.host cfg.sender j) (x.dest cfg.sender j)
          ((adaptiveCodedSolution cfg p).eventTime w la n)))
    (hx : x.Fails f cfg p b pl w la d) :
    LostIn (LossProc.path cfg.sender j d) x.side (x.windowStart f p.fecK b pl d) pl.length
      ∨ d ∈ ((x.rule f φ p.fecK cfg.capBlock b pl.attempts).message hσ m f la
        (decided_rule f hφ p.fecK cfg.capBlock b pl.attempts x)).sentIn Set.univ
          {z | z.2 = true} := by
  obtain ⟨n, l, hfst, hlost⟩ := hx
  by_cases hdrop : d.dropped (x.host cfg.sender j) (x.dest cfg.sender j)
      (numberAt (adaptiveCodedSolution cfg p) w la (x.host cfg.sender j) (x.dest cfg.sender j) n l)
      = true
  · exact Or.inr (mem_sentIn_of_dropped hd hclock hσ hst hφ hφe hfst hdrop)
  · left
    have hdrop' := Bool.not_eq_true _ ▸ hdrop
    have hwin := htimes n l hfst
    cases x with
    | symbol idx => exact lostIn_of_lost hsh hlost hdrop' hwin
    | request a => exact lostIn_reverse_of_lost hsh hlost hdrop' hwin
    | retransmission a => exact lostIn_of_lost hsh hlost hdrop' hwin

end CountedMessage

end Rules

/-! ## A block is missed on the run of the adaptive algorithm -/

section MainBound

variable {H : Type} {R : ℕ} [DecidableEq H] {m : Told H R} {f : Member m}

/-- **The run of the adaptive algorithm passes every true time** in a world built from a regular
draw. -/
theorem adaptive_passes [Fintype H] {d : Draw H R} {w : World H R} (hB : Builds m f d w)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hd : d.Regular f) (lookahead : ℕ+)
    (c : Weights) (u : ℝ) {adaptTime : ℝ} (hadapt : 0 < adaptTime) (la : ℕ+) (T : Time) :
    ∃ n, T < (adaptiveCodedSolutionOfTold m lookahead c u adaptTime).eventTime w la n := by
  obtain rfl := hB.eq_drawWorld hex hd
  refine adaptiveCodedSolutionOfTold_nonZeno m f hB.toDevices hd.wander_continuous
    (fun h => (hd.logRate_mem h).2) lookahead c u hadapt la (fun T => ?_)
    (fun r T => hd.asked_unbounded hex r T) T
  obtain ⟨n, hn⟩ := hd.capture_unbounded (T + 1)
  refine ⟨n, ?_⟩
  set src := (drawWorld m f hex d hd).source with hsrc
  have h1 : n ≤ src.first (n + 1) - 1 := by
    have := src.first_strictMono.id_le (n + 1)
    simp only [id_eq] at this
    omega
  have h2 : T + 1 ≤ src.capture n := hn
  linarith [src.capture_strictMono.monotone h1, src.handed_after n]

omit [DecidableEq H] in
/-- The frames per block of the capture device. -/
theorem capBlock_ofTold (m : Told H R) : (ToldConfig.ofTold m).capBlock = m.devBlockSize none :=
  Nat.max_eq_right (m.devBlockSize_pos none)

/-- A host of a speaker other than the sender is a remote host. -/
theorem host_mem_remotes {r : Fin R} (hr : m.host r ≠ m.sender) :
    m.host r ∈ (ToldConfig.ofTold m).remotes := by
  unfold ToldConfig.remotes ToldConfig.hosts
  refine List.mem_filter.2 ⟨?_, decide_eq_true hr⟩
  rw [List.mem_dedup]
  exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨r, List.mem_finRange r, rfl⟩)

omit [DecidableEq H] in
/-- The handover of a block in a world built from a regular draw, read from the draw. -/
theorem handed_eq_handedAtM {d : Draw H R} {w : World H R} (hB : Builds m f d w)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hd : d.Regular f) (hsh : d.Shaped f) (b : ℕ) :
    w.source.handed b = d.handedAtM f b := by
  obtain rfl := hB.eq_drawWorld hex hd
  rw [Draw.handedAtM_eq hd hsh]
  rfl

/-- The windows of the message times of an attempt do not depend on what loses messages. -/
theorem onSchedule_roundStart (f : Member m) (b : ℕ) {i j : H} (pl : AttemptPlan H R i j) (a : ℕ)
    (side : Bool) : OnSchedule i j (roundStart f b pl a side) := by
  by_cases h : a = 0 ∧ side = true
  · have heq : roundStart f b pl a side = fun d => streamingMsgTimesM f d i j (d.handedAtM f b) :=
      funext fun d => ite_eq_left h
    rw [heq]
    exact (onSchedule_handedAtM f i j b).streamingMsgTimesM f i j
  · have heq : roundStart f b pl a side = pl.round a side := funext fun d => ite_eq_right h
    rw [heq]
    exact pl.round_schedule a side

/-- **The run of the algorithm in the world `w`, as read from the draw `d`** (`RunOfDraw`): the
states of the run are those computed from the draw, which is regular, the world is built from
the draw, and the cache of the sender has room for the blocks of a group. -/
structure RunOfDraw (f : Member m) (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (w : World H R)
    (la : ℕ+) (d : Draw H R) : Prop where
  states : ∀ n, (adaptiveCodedSolution cfg p).states w la n
    = codedStatesM (adaptiveCodedSolution cfg p) m f la n d
  regular : d.Regular f
  shaped : d.Shaped f
  clock : ∀ h t, (w.clock h).read t = d.reading f h t
  deliver : ∀ i j s q, w.network.deliver i j s q = d.delivery f i j s q
  sender : w.sender = cfg.sender
  first : ∀ b, w.source.first b = b * cfg.capBlock
  handed : ∀ b, w.source.handed b = d.handedAtM f b
  passes : ∀ T : Time, ∃ n, T < (adaptiveCodedSolution cfg p).eventTime w la n
  cache : (p.fecK : ℕ) - 1 ≤ p.cacheCap

omit [DecidableEq H] in
/-- The cache of the sender has room for the blocks of a group. -/
theorem paramsOfTold_group_le_cache (m : Told H R) (lookahead : ℕ+) (c : Weights)
    (u adaptTime : ℝ) :
    ((paramsOfTold m lookahead c u adaptTime).fecK : ℕ) - 1
      ≤ (paramsOfTold m lookahead c u adaptTime).cacheCap :=
  (Nat.sub_le _ _).trans (le_max_left _ _)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R}
  {world : Ω → World H R}

/-- Almost every run of the adaptive algorithm is read from its draw. -/
theorem ae_runOfDraw [Fintype H] (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω))
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (lookahead : ℕ+) (c : Weights) (u : ℝ)
    {adaptTime : ℝ} (hadapt : 0 < adaptTime) (la : ℕ+) :
    ∀ᵐ ω ∂P, RunOfDraw f (ToldConfig.ofTold m) (paramsOfTold m lookahead c u adaptTime) (world ω) la
      (D ω) := by
  have h1 : ∀ᵐ ω ∂P, ∀ n,
      (adaptiveCodedSolutionOfTold m lookahead c u adaptTime).states (world ω) la n
        = codedStatesM (adaptiveCodedSolutionOfTold m lookahead c u adaptTime) m f la n (D ω) :=
    ae_all_iff.2 fun n => CodedSolution.ae_states_eq m f la n hex hD hB
  filter_upwards [h1, hD.ae_regular] with ω h2 h3
  exact ⟨h2, h3, hD.shaped ω, (hB ω).clock, (hB ω).deliver, (hB ω).sender_eq, fun b => by
      rw [capBlock_ofTold]
      exact (hB ω).capture_first b, handed_eq_handedAtM (hB ω) hex h3 (hD.shaped ω),
    adaptive_passes (hB ω) hex h3 lookahead c u hadapt la,
    paramsOfTold_group_le_cache m lookahead c u adaptTime⟩

namespace CountedMessage

/-- The messages of attempt `a`, for the own symbol `own` of the block: the own symbol, or the
request and the retransmission. -/
def attempt (own : ℕ) : ℕ → Finset CountedMessage
  | 0 => {symbol own}
  | a + 1 => {request a, retransmission a}

/-- The other symbols of a group of `N` symbols. -/
def others (N own : ℕ) : Finset CountedMessage := ((Finset.range N).erase own).image symbol

/-- The messages of different attempts are different. -/
theorem disjoint_attempt (own : ℕ) {a a' : ℕ} (hne : a ≠ a') :
    Disjoint (attempt own a) (attempt own a') := by
  refine Finset.disjoint_left.2 fun y hy hy' => ?_
  rcases a with _ | a <;> rcases a' with _ | a'
  · exact hne rfl
  · simp only [attempt, Finset.mem_singleton, Finset.mem_insert] at hy hy'
    subst hy
    rcases hy' with h | h <;> cases h
  · simp only [attempt, Finset.mem_singleton, Finset.mem_insert] at hy hy'
    subst hy'
    rcases hy with h | h <;> cases h
  · simp only [attempt, Finset.mem_singleton, Finset.mem_insert] at hy hy'
    rcases hy with rfl | rfl <;> rcases hy' with h | h <;> cases h <;> exact hne rfl

/-- The messages of an attempt are not other symbols of the group. -/
theorem disjoint_attempt_others (N own a : ℕ) : Disjoint (attempt own a) (others N own) := by
  refine Finset.disjoint_left.2 fun y hy hy' => ?_
  obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.1 hy'
  rcases a with _ | a
  · simp only [attempt, Finset.mem_singleton] at hy
    exact (Finset.mem_erase.1 hidx).1 (symbol.inj hy)
  · simp only [attempt, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with h | h <;> cases h

/-- The number of other symbols. -/
theorem card_others {N own : ℕ} (h : own < N) : (others N own).card = N - 1 := by
  rw [others, Finset.card_image_of_injective _ fun a a' h => symbol.inj h,
    Finset.card_erase_of_mem (Finset.mem_range.2 h), Finset.card_range]

omit [DecidableEq H] in
/-- The drop probabilities of the messages of an attempt sum to at most those of the link and of its
reverse link. -/
theorem sum_attempt_le (f : Member m) (i j : H) (own a : ℕ) :
    ∑ x ∈ attempt own a, f.lossProbability (x.host i j) (x.dest i j)
      ≤ f.lossProbability i j + f.lossProbability j i := by
  rcases a with _ | a
  · simp only [attempt, Finset.sum_singleton, host, dest]
    linarith [f.lossProbability_nonneg j i]
  · simp only [attempt]
    rw [Finset.sum_pair (a := request a) (b := retransmission a) (fun h => by cases h)]
    exact (add_comm _ _).le

/-- **A message that counts is lost in its windows or dropped**, in a run that goes as planned. -/
theorem fails_cases_of_regular [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    {cfg : ToldConfig H R ℝ} {p : ProtocolParams ℝ} {w : World H R} {la : ℕ+} {d : Draw H R}
    {j : H} {b : ℕ} {pl : AttemptPlan H R cfg.sender j} (hR : RunOfDraw f cfg p w la d)
    (hj : j ∈ cfg.remotes) (hreg : AttemptsRegular f cfg p b pl w la d)
    (hσ : CodedMeasurableSolution (adaptiveCodedSolution cfg p))
    {φ : ℕ → ((p : scheduleParts (R := R) cfg.sender j) → p.1.Val) → Time}
    (hφ : ∀ k, Measurable (φ k)) (hφe : ∀ k, pl.bound k d = φ k (scheduleOf cfg.sender j d))
    {x : CountedMessage} (hx : x.Counts ((p.fecK : ℕ) + p.fecParities) pl.attempts)
    (hfail : x.Fails f cfg p b pl w la d) :
    LostIn (LossProc.path cfg.sender j d) x.side (x.windowStart f p.fecK b pl d) pl.length
      ∨ d ∈ ((x.rule f φ p.fecK cfg.capBlock b pl.attempts).message hσ m f la
        (decided_rule f hφ p.fecK cfg.capBlock b pl.attempts x)).sentIn Set.univ
          {z | z.2 = true} := by
  refine fails_cases hR.regular hR.shaped hR.clock hσ hR.states hφ hφe (fun n l hfst => ?_) hfail
  cases x with
  | symbol idx =>
    have ht := symbol_time hR.sender hj hR.passes hreg (show idx < _ from hx) hfst
    rw [hR.handed] at ht
    simp only [windowStart, host, dest]
    rw [shaped_streamingMsgTimes_eq_M hR.shaped, ht]
    have hβ := pl.length_nonneg
    exact ⟨⟨le_rfl, le_add_of_nonneg_right hβ⟩, ⟨le_rfl, le_add_of_nonneg_right hβ⟩, le_rfl,
      le_add_of_nonneg_right hβ⟩
  | request a => exact hreg.times a hx _ List.mem_cons_self n l hfst
  | retransmission a =>
    exact hreg.times a hx _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)) n l hfst

end CountedMessage

/-- **What fails when a block is missed**, in a run that goes as planned and in which no message
that counts is late: the own symbol, the request or the retransmission of every later attempt, and
as many other symbols as there are parity symbols. -/
theorem fails_of_missed {cfg : ToldConfig H R ℝ} {p : ProtocolParams ℝ} {w : World H R} {la : ℕ+}
    {d : Draw H R} {j : H} {b : ℕ} {pl : AttemptPlan H R cfg.sender j} {tDead : Time}
    (hR : RunOfDraw f cfg p w la d) (hj : j ∈ cfg.remotes)
    (hreg : AttemptsRegular f cfg p b pl w la d)
    (hlate : ¬ AnyLate f cfg p b pl w la d tDead)
    (hdead : pl.bound (2 * pl.attempts - 1) d ≤ tDead)
    (hmiss : ¬ (Finset.Ico (b * cfg.capBlock) ((b + 1) * cfg.capBlock) : Set ℕ)
      ⊆ heldAt (adaptiveCodedSolution cfg p) w la j tDead) :
    (CountedMessage.symbol (b % (p.fecK : ℕ))).Fails f cfg p b pl w la d
      ∧ (∀ a, a + 1 < pl.attempts → (CountedMessage.request a).Fails f cfg p b pl w la d
        ∨ (CountedMessage.retransmission a).Fails f cfg p b pl w la d)
      ∧ ∃ S ⊆ (Finset.range ((p.fecK : ℕ) + p.fecParities)).erase (b % (p.fecK : ℕ)),
        S.card = p.fecParities
          ∧ ∀ idx ∈ S, (CountedMessage.symbol idx).Fails f cfg p b pl w la d :=
  ⟨own_symbol_fails hR.sender hj hR.first hR.deliver hR.passes hreg hlate hmiss,
    fun _ ha => round_fails hR.sender hj hR.first hR.deliver hR.passes hreg hlate hdead hmiss ha,
    symbols_fail hR.sender hj hR.first hR.deliver hR.passes hreg hlate hmiss⟩

/-- The bound `streaming_algo_block_not_held_le` for a remote host `j`, with a set of runs that are
read from their draws. -/
private theorem block_not_held_le_aux [Finite H] {cfg : ToldConfig H R ℝ} {p : ProtocolParams ℝ}
    (hD : Prior m f P D) {la : ℕ+}
    (hσ : ∀ [MeasurableSpace H] [DiscreteMeasurableSpace H],
      CodedMeasurableSolution (adaptiveCodedSolution cfg p))
    {j : H} (hjr : j ∈ cfg.remotes) (b : ℕ) (sF : TwoPhaseLinkEpisodes m f cfg.sender j)
    (sR : TwoPhaseLinkEpisodes m f j cfg.sender) {E : ℝ → ℝ}
    (hE : ∀ x, 0 ≤ x → Real.exp (-x) ≤ E x) (pl : AttemptPlan H R cfg.sender j) {tDead : Ω → Time}
    (hfacts : ∀ᵐ ω ∂P, RunOfDraw f cfg p (world ω) la (D ω)
      ∧ pl.bound (2 * pl.attempts - 1) (D ω) ≤ tDead ω) :
    P {ω | ¬ (Finset.Ico (b * cfg.capBlock) ((b + 1) * cfg.capBlock) : Set ℕ)
        ⊆ heldAt (adaptiveCodedSolution cfg p) (world ω) la j (tDead ω)}
      ≤ ENNReal.ofReal (attemptsBound pl.attempts (p.fecK + p.fecParities - 1) p.fecParities
          (f.lossProbability cfg.sender j + f.lossProbability j cfg.sender)
          (roundLoss E (LossProc.episodes sF sR) pl.length pl.gap))
        + P {ω | AnyLate f cfg p b pl (world ω) la (D ω) (tDead ω)}
        + P {ω | ¬ AttemptsRegular f cfg p b pl (world ω) la (D ω)} := by
  let _ : MeasurableSpace H := ⊤
  have _ : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  have _ : Countable (ℕ ×ₗ ℕ) := inferInstanceAs (Countable (ℕ × ℕ))
  have hr : cfg.sender ≠ j := Ne.symm (of_decide_eq_true (List.mem_filter.1 hjr).2)
  choose φb hφbm hφbe using pl.bound_schedule
  choose φr hφrm hφre using onSchedule_roundStart f b pl
  choose φs hφsm hφse using fun idx : ℕ => (onSchedule_handedAtM f cfg.sender j
    (symbolBlock p.fecK b idx)).streamingMsgTimesM f cfg.sender j
  set facts : Ω → Prop := fun ω => RunOfDraw f cfg p (world ω) la (D ω)
    ∧ pl.bound (2 * pl.attempts - 1) (D ω) ≤ tDead ω with hfactsdef
  set late : Set Ω := {ω | AnyLate f cfg p b pl (world ω) la (D ω) (tDead ω)} with hlate
  set irr : Set Ω := {ω | ¬ AttemptsRegular f cfg p b pl (world ω) la (D ω)} with hirr
  have hout : ∀ ω, ω ∉ ({ω | ¬ facts ω} ∪ late) ∪ irr → facts ω ∧ ω ∉ late
      ∧ AttemptsRegular f cfg p b pl (world ω) la (D ω) := fun ω hω => by
    simp only [Set.mem_union, not_or] at hω
    exact ⟨not_not.1 hω.1.1, hω.1.2, not_not.1 hω.2⟩
  have hcase : ∀ ω, facts ω → AttemptsRegular f cfg p b pl (world ω) la (D ω) →
      ∀ y : CountedMessage, y.Counts ((p.fecK : ℕ) + p.fecParities) pl.attempts →
      y.Fails f cfg p b pl (world ω) la (D ω) → _ := fun ω hω hreg y hy hfail =>
    CountedMessage.fails_cases_of_regular hω.1 hjr hreg hσ hφbm
      (fun k => hφbe k (D ω) (hD.split_swap ω)) hy hfail
  have hround : ∀ ω a side,
      roundStart f b pl a side (D ω) = φr a side (scheduleOf cfg.sender j (D ω)) :=
    fun ω a side => hφre a side (D ω) (hD.split_swap ω)
  have hownk : b % (p.fecK : ℕ) < (p.fecK : ℕ) + p.fecParities :=
    (Nat.mod_lt b p.fecK.pos).trans_le (Nat.le_add_right _ _)
  have hbound := chosen_rounds_miss_le hD
    (fun t => knownAt_sentBefore (adaptiveCodedSolution cfg p) m f la t)
    (fun t => measurable_sentBefore hσ t) sentBefore_mono
    (fun y => (y.rule f φb p.fecK cfg.capBlock b pl.attempts).message hσ m f la
      (CountedMessage.decided_rule f hφbm p.fecK cfg.capBlock b pl.attempts y))
    (fun y y' hyy t => CountedMessage.disjoint_rule f hr hφbm p.fecK cfg.capBlock b pl.attempts hσ
      la hyy t) hr sF sR hE (K := pl.attempts) (r := p.fecParities)
    (M := CountedMessage.attempt (b % (p.fecK : ℕ)))
    (O := CountedMessage.others ((p.fecK : ℕ) + p.fecParities) (b % (p.fecK : ℕ)))
    (fun a _ a' _ hne => CountedMessage.disjoint_attempt _ hne)
    (fun a _ => CountedMessage.disjoint_attempt_others _ _ a) pl.length_nonneg
    (τ := fun a z side => φr a side z) (fun a => measurable_pi_iff.2 fun side => hφrm a side)
    (τO := fun y z _ => match y with
      | .symbol idx => φs idx z
      | _ => φs 0 z)
    (fun y => measurable_pi_iff.2 fun _ => by cases y <;> exact hφsm _)
    (gap := pl.gap) pl.gap_nonneg
    (p := f.lossProbability cfg.sender j + f.lossProbability j cfg.sender)
    (add_nonneg (f.lossProbability_nonneg _ _) (f.lossProbability_nonneg _ _))
    (fun a _ => CountedMessage.sum_attempt_le f cfg.sender j _ a)
    (fun y hy => by
      obtain ⟨idx, -, rfl⟩ := Finset.mem_image.1 hy
      exact le_add_of_nonneg_right (f.lossProbability_nonneg j cfg.sender))
    (missed := {ω | ¬ (Finset.Ico (b * cfg.capBlock) ((b + 1) * cfg.capBlock) : Set ℕ)
      ⊆ heldAt (adaptiveCodedSolution cfg p) (world ω) la j (tDead ω)})
    (irregular := ({ω | ¬ facts ω} ∪ late) ∪ irr)
    (fun ω hω a s hs has => by
      have heq : ∀ a, (fun side => roundStart f b pl a side (D ω))
          = fun side => φr a side (scheduleOf cfg.sender j (D ω)) := fun a =>
        funext fun side => hround ω a side
      exact heq a ▸ heq (a + s) ▸ (hout ω hω).2.2.spaced a s hs has)
    (fun ω hmiss hω a ha => by
      obtain ⟨hf, hnl, hreg⟩ := hout ω hω
      obtain ⟨h0, h1, -⟩ := fails_of_missed hf.1 hjr hreg hnl hf.2 hmiss
      rcases a with _ | a
      · refine (hcase ω hf hreg (.symbol (b % (p.fecK : ℕ))) hownk h0).imp (fun h => ⟨true, ?_⟩)
          fun h => ⟨_, Finset.mem_singleton_self _, h⟩
        dsimp only
        rw [← hround]
        simpa [CountedMessage.windowStart, CountedMessage.side, symbolBlock_own, roundStart] using h
      · rcases h1 a ha with h2 | h2
        · refine (hcase ω hf hreg (.request a) ha h2).imp (fun h => ⟨false, ?_⟩)
            fun h => ⟨_, Finset.mem_insert_self _ _, h⟩
          dsimp only
          rw [← hround]
          simpa [CountedMessage.windowStart, CountedMessage.side, roundStart] using h
        · refine (hcase ω hf hreg (.retransmission a) ha h2).imp (fun h => ⟨true, ?_⟩)
            fun h => ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), h⟩
          dsimp only
          rw [← hround]
          simpa [CountedMessage.windowStart, CountedMessage.side, roundStart] using h)
    (fun ω hmiss hω => by
      obtain ⟨hf, hnl, hreg⟩ := hout ω hω
      obtain ⟨-, -, S, hS, hScard, hSfail⟩ := fails_of_missed hf.1 hjr hreg hnl hf.2 hmiss
      refine ⟨S.image CountedMessage.symbol, Finset.image_subset_image hS, ?_, fun y hy => ?_⟩
      · rw [Finset.card_image_of_injective _ fun a a' h => CountedMessage.symbol.inj h, hScard]
      · obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.1 hy
        refine (hcase ω hf hreg (.symbol idx)
          (Finset.mem_range.1 (Finset.mem_erase.1 (hS hidx)).2) (hSfail idx hidx)).imp
            (fun h => ⟨true, ?_⟩) fun h => h
        dsimp only
        rw [← hφse idx (D ω) (hD.split_swap ω)]
        exact h)
  rw [CountedMessage.card_others hownk] at hbound
  have hsplit : P (({ω | ¬ facts ω} ∪ late) ∪ irr) ≤ P late + P irr :=
    (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans_eq (by
      rw [show P {ω | ¬ facts ω} = 0 from hfacts, zero_add])) le_rfl)
  refine (hbound.trans (add_le_add hsplit le_rfl)).trans_eq ?_
  rw [add_comm, add_assoc]

/-- **A block is missed on the run of the adaptive algorithm** (`streaming_algo_block_not_held_le`).
In a member `f` of the model, let the worlds be built from draws of the prior, and let
`adaptiveCodedSolutionOfTold` run in them. Let `j = m.host r` be the host of a speaker other than
the sender `i = m.sender`, and let `pl` be a plan of attempts at block `b` whose windows end by the
deadline `tDead`. The probability that `j` does not hold all frames of block `b` at `tDead` is at
most the sum of:

* `attemptsBound K (k + p.fecParities - 1) p.fecParities (p_ij + p_ji) (roundLoss …)`, for the `K =
  pl.attempts` attempts and the group of `k = p.fecK` systematic and `p.fecParities` parity symbols,
  where `p_ij` and `p_ji` are the drop probabilities of a message on the link and on its reverse
  link, and `roundLoss` bounds the losses of rounds to the episodes of the link and of its reverse
  link (`E x` is an upper bound of `e^(-x)`);
* the probability that the first message of some kind that the bound counts is not lost, but is
  handled late (`AnyLate`);
* the probability that the attempts do not go as planned (`AttemptsRegular`): a handover out of its
  window, stale, or with no room in the audio lane; a window in which the receiver does not ask for
  the block; a request that the sender does not answer at once; or message times out of their
  windows. -/
theorem streaming_algo_block_not_held_le [Fintype H] (hD : Prior m f P D)
    (hB : ∀ ω, Builds m f (D ω) (world ω)) (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    (lookahead : ℕ+) (c : Weights) (u : ℝ) {adaptTime : ℝ} (hadapt : 0 < adaptTime) (la : ℕ+)
    {r : Fin R} (hr : m.host r ≠ m.sender) (b : ℕ)
    (sF : TwoPhaseLinkEpisodes m f m.sender (m.host r))
    (sR : TwoPhaseLinkEpisodes m f (m.host r) m.sender) {E : ℝ → ℝ}
    (hE : ∀ x, 0 ≤ x → Real.exp (-x) ≤ E x) (pl : AttemptPlan H R m.sender (m.host r))
    (tDead : Ω → Time) (hdead : ∀ᵐ ω ∂P, pl.bound (2 * pl.attempts - 1) (D ω) ≤ tDead ω) :
    P {ω | ¬ (Finset.Ico (b * m.devBlockSize none) ((b + 1) * m.devBlockSize none) : Set ℕ)
        ⊆ heldAt (adaptiveCodedSolutionOfTold m lookahead c u adaptTime) (world ω) la (m.host r)
          (tDead ω)}
      ≤ ENNReal.ofReal (attemptsBound pl.attempts
          ((paramsOfTold m lookahead c u adaptTime).fecK
            + (paramsOfTold m lookahead c u adaptTime).fecParities - 1)
          (paramsOfTold m lookahead c u adaptTime).fecParities
          (f.lossProbability m.sender (m.host r) + f.lossProbability (m.host r) m.sender)
          (roundLoss E (LossProc.episodes sF sR) pl.length pl.gap))
        + P {ω | AnyLate f (ToldConfig.ofTold m) (paramsOfTold m lookahead c u adaptTime) b pl
            (world ω) la (D ω) (tDead ω)}
        + P {ω | ¬ AttemptsRegular f (ToldConfig.ofTold m)
            (paramsOfTold m lookahead c u adaptTime) b pl (world ω) la (D ω)} := by
  rw [← capBlock_ofTold m]
  refine block_not_held_le_aux (cfg := ToldConfig.ofTold m)
    (p := paramsOfTold m lookahead c u adaptTime) hD
    (fun {_ _} => adaptiveCodedSolutionOfTold_codedMeasurable m lookahead c u adaptTime)
    (host_mem_remotes hr) b sF sR hE pl ?_
  filter_upwards [ae_runOfDraw hD hB hex lookahead c u hadapt la, hdead] with ω h1 h2
  exact ⟨h1, h2⟩

end MainBound

/-! ## The draws of the messages of the run -/

section RunDraws

open scoped Unisono.Spec.StreamingWorld.RunMeasurable

variable {H : Type} {R : ℕ} [DecidableEq H] {m : Told H R} {f : Member m} {Ω : Type}
  [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R}

/-- **The jitters and drops of the messages of the adaptive algorithm to a receiver are i.i.d.**
(`adaptive_linkDraws_iid`). Let `S 0 ≤ S 1 ≤ …` be steps of the run of
`adaptiveCodedSolutionOfTold`, each decided by the run up to it (`hstop`), such that the sender
sends a message to the host of speaker `r` between the steps `S k` and `S (k + 1)` (`hgrow`). The
jitters and drops of the next messages from the sender to that host after the steps `S k`, `k < K`,
whose numbers on the link depend on the run, are independent with the laws of the prior, and
independent of the draw with the jitters and drops of all messages masked. -/
theorem adaptive_linkDraws_iid [Finite H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    (hD : Prior m f P D) (lookahead : ℕ+) (c : Weights) (u adaptTime : ℝ) (la : ℕ+) (r : Fin R)
    {S : ℕ → Draw H R → ℕ} (hSm : ∀ k, Measurable (S k))
    (hstop : ∀ k d d', (∀ t ≤ S k d,
      codedStatesM (adaptiveCodedSolutionOfTold m lookahead c u adaptTime) m f la t d'
        = codedStatesM (adaptiveCodedSolutionOfTold m lookahead c u adaptTime) m f la t d) →
      S k d' = S k d)
    (hgrow : ∀ k d, S k d ≤ S (k + 1) d
      ∧ (codedStatesM (adaptiveCodedSolutionOfTold m lookahead c u adaptTime) m f la (S k d)
          d).sentCount m.sender (m.host r)
        < (codedStatesM (adaptiveCodedSolutionOfTold m lookahead c u adaptTime) m f la
          (S (k + 1) d) d).sentCount m.sender (m.host r)) (K : ℕ) :
    HasLaw (fun ω (k : Fin K) => linkDraw D m.sender (m.host r)
        ((codedStatesM (adaptiveCodedSolutionOfTold m lookahead c u adaptTime) m f la
          (S k (D ω)) (D ω)).sentCount m.sender (m.host r)) ω)
        (Measure.pi fun _ : Fin K => (f.pktJitterLaw m.sender (m.host r)).prod
          (dropLaw (f.lossProbability m.sender (m.host r)))) P
      ∧ IndepFun (fun ω => maskDraw 0 (D ω)) (fun ω (k : Fin K) => linkDraw D m.sender (m.host r)
        ((codedStatesM (adaptiveCodedSolutionOfTold m lookahead c u adaptTime) m f la
          (S k (D ω)) (D ω)).sentCount m.sender (m.host r)) ω) P :=
  streaming_codedRun_stepConsumed_iid hD
    (adaptiveCodedSolutionOfTold_codedMeasurable m lookahead c u adaptTime) la hSm hstop
    (L := fun _ => (m.sender, m.host r)) hgrow K

variable {world : Ω → World H R}

/-- **The drops of the messages of a block are no more likely than independent ones**
(`counted_drops_le`): on the run of `adaptiveCodedSolutionOfTold`, the probability that an event `F`
that does not depend on the jitters and drops of the messages happens, and that for every message of
`U`, the first one of its kind in its window is sent and dropped, is at most `P F` times the product
of the drop probabilities of the links of the messages. The numbers of these messages on their links
and their order depend on the run. -/
theorem counted_drops_le [Fintype H] (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω))
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (lookahead : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (la : ℕ+) {j : H} (hj : j ≠ m.sender) (b : ℕ)
    (pl : AttemptPlan H R m.sender j)
    (U : Finset CountedMessage) {F : Set (Draw H R)} (hF : MaskInvariant F) :
    P {ω | D ω ∈ F ∧ ∀ x ∈ U, ∃ n l, x.IsFirst (ToldConfig.ofTold m)
          (paramsOfTold m lookahead c u adaptTime) b pl (world ω) la (D ω) n l
        ∧ (D ω).dropped (x.host m.sender j) (x.dest m.sender j)
          (numberAt (adaptiveCodedSolutionOfTold m lookahead c u adaptTime) (world ω) la
            (x.host m.sender j) (x.dest m.sender j) n l) = true}
      ≤ P {ω | D ω ∈ F}
        * ∏ x ∈ U, ENNReal.ofReal (f.lossProbability (x.host m.sender j) (x.dest m.sender j)) := by
  let _ : MeasurableSpace H := ⊤
  have _ : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  have _ : Countable (ℕ ×ₗ ℕ) := inferInstanceAs (Countable (ℕ × ℕ))
  set cfg := ToldConfig.ofTold m with hcfg
  set p := paramsOfTold m lookahead c u adaptTime with hp
  have hσ : CodedMeasurableSolution (adaptiveCodedSolution cfg p) :=
    adaptiveCodedSolutionOfTold_codedMeasurable m lookahead c u adaptTime
  choose φb hφbm hφbe using pl.bound_schedule
  have hae : ∀ᵐ ω ∂P, (∀ n, (adaptiveCodedSolution cfg p).states (world ω) la n
      = codedStatesM (adaptiveCodedSolution cfg p) m f la n (D ω)) ∧ (D ω).Regular f := by
    have h1 : ∀ᵐ ω ∂P, ∀ n, (adaptiveCodedSolution cfg p).states (world ω) la n
        = codedStatesM (adaptiveCodedSolution cfg p) m f la n (D ω) :=
      ae_all_iff.2 fun n => CodedSolution.ae_states_eq m f la n hex hD hB
    filter_upwards [h1, hD.ae_regular] with ω h2 h3
    exact ⟨h2, h3⟩
  have hbound := measure_chosen_sentIn_le hD
    (fun t => knownAt_sentBefore (adaptiveCodedSolution cfg p) m f la t)
    (fun t => measurable_sentBefore hσ t) sentBefore_mono
    (fun y : CountedMessage => (y.rule f φb p.fecK cfg.capBlock b pl.attempts).message hσ m f la
      (CountedMessage.decided_rule f hφbm p.fecK cfg.capBlock b pl.attempts y))
    (fun y y' hyy t => CountedMessage.disjoint_rule f (Ne.symm hj) hφbm p.fecK cfg.capBlock b
      pl.attempts hσ la hyy t)
    (A := {z | z.2 = true}) (measurable_snd (measurableSet_singleton true))
    (p := fun y => ENNReal.ofReal (f.lossProbability (y.host m.sender j) (y.dest m.sender j)))
    (fun y => (drawLaw_dropped f _).le) U hF
  refine (measure_mono_ae ?_).trans hbound
  filter_upwards [hae] with ω hω
  rintro ⟨hωF, hωU⟩
  refine ⟨hωF, fun y hy => ?_⟩
  obtain ⟨n, l, hfst, hdrop⟩ := hωU y hy
  exact CountedMessage.mem_sentIn_of_dropped hω.2 (hB ω).clock hσ hω.1 hφbm
    (fun k => hφbe k (D ω) (hD.split_swap ω)) hfst hdrop

end RunDraws

/-! ## Attempts at fixed offsets from the capture -/

section Offsets

variable {H : Type} {R : ℕ} [DecidableEq H] {m : Told H R} {f : Member m}

/-- **The plan of attempts at fixed offsets from the capture of a block** (`AttemptPlan.ofOffsets`):
attempt `a` of `K` has the window from `Δ (2 a)` to `Δ (2 a + 1)` after the capture of the first
frame of block `b`, and the windows of its message times have length `β` and start at the times of
messages that are sent at the start of its window. -/
def AttemptPlan.ofOffsets (f : Member m) (j : H) (b : ℕ) {K : ℕ} (hK : 0 < K) {Δ : ℕ → ℝ}
    (hΔ : Monotone Δ) {β : ℝ} (hβ : 0 ≤ β) {gap : ℕ → ℝ} (hgap : ∀ s, 0 ≤ gap s) :
    AttemptPlan H R m.sender j where
  attempts := K
  attempts_pos := hK
  bound k d := d.captureAtM f (b * m.devBlockSize none) + Δ k
  bound_schedule k := (onSchedule_captureAtM f m.sender j _).add_const (Δ k)
  bound_mono d _ _ h := add_le_add le_rfl (hΔ h)
  length := β
  length_nonneg := hβ
  round a side d := if side = true
    then streamingMsgTimesM f d m.sender j (d.captureAtM f (b * m.devBlockSize none) + Δ (2 * a))
    else streamingMsgTimesM f d j m.sender (d.captureAtM f (b * m.devBlockSize none) + Δ (2 * a))
  round_schedule a side := by
    cases side
    · exact ((onSchedule_captureAtM f m.sender j _).add_const (Δ (2 * a))).streamingMsgTimesM f j
        m.sender
    · exact ((onSchedule_captureAtM f m.sender j _).add_const (Δ (2 * a))).streamingMsgTimesM f
        m.sender j
  gap := gap
  gap_nonneg := hgap

omit [DecidableEq H] in
/-- **The message times of a message that is sent in a window lie in windows** that start at the
times of a message sent at its start, when the program and the link hold no message longer than `β`
beyond the pauses at the start of the window. -/
theorem inWindow_streamingMsgTimes {d : Draw H R} (hsh : d.Shaped f) {i j : H} {s₀ s β : ℝ}
    (h₀ : s₀ ≤ s) (hleaves : d.leaves i s ≤ d.leaves i s₀ + β)
    (hreleased : d.released i j s ≤ d.released i j s₀ + β) :
    InWindow (streamingMsgTimes f d i j s₀) β (streamingMsgTimes f d i j s) := by
  refine ⟨⟨shaped_released_mono hsh i j h₀, hreleased⟩, ⟨shaped_leaves_mono hsh i h₀, hleaves⟩,
    shaped_channelTime_mono hsh i h₀, ?_⟩
  simp only [streamingMsgTimes, Draw.channelTime]
  linarith

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R}
  {world : Ω → World H R}

/-- The probability that the attempts do not go as planned is at most the sum of the probabilities
that the handovers, the questions, the answers, the message times and the distances of the windows
do not. -/
theorem measure_not_attemptsRegular_le (P : Measure Ω) (D : Ω → Draw H R) (world : Ω → World H R)
    (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) {j : H} (b : ℕ)
    (pl : AttemptPlan H R cfg.sender j) (la : ℕ+) :
    P {ω | ¬ AttemptsRegular f cfg p b pl (world ω) la (D ω)}
      ≤ P {ω | ¬ HandoversRegular cfg p b pl (world ω) la (D ω)}
        + P {ω | ¬ AsksRegular cfg p b pl (world ω) la (D ω)}
        + P {ω | ¬ AnswersRegular cfg p b pl (world ω) la (D ω)}
        + P {ω | ¬ TimesRegular f cfg p b pl (world ω) la (D ω)}
        + P {ω | ¬ SpacedRegular f b pl (D ω)} := by
  refine (measure_mono (t := (((({ω | ¬ HandoversRegular cfg p b pl (world ω) la (D ω)}
    ∪ {ω | ¬ AsksRegular cfg p b pl (world ω) la (D ω)})
    ∪ {ω | ¬ AnswersRegular cfg p b pl (world ω) la (D ω)})
    ∪ {ω | ¬ TimesRegular f cfg p b pl (world ω) la (D ω)})
    ∪ {ω | ¬ SpacedRegular f b pl (D ω)})) fun ω hω => ?_).trans ?_
  · by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
    exact hω ⟨hnot.1.1.1.1, hnot.1.1.1.2, hnot.1.1.2, hnot.1.2, hnot.2⟩
  · exact (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)) le_rfl)) le_rfl)

/-- **A block is missed `L` after its capture** (`streaming_algo_block_not_held_captureAt_le`): the
bound `streaming_algo_block_not_held_le` at the deadline `captureAt f (b * bs) + L`, where `bs` is
the number of frames of a block of the capture device, for attempts at fixed offsets `Δ` from the
capture, with the conditions on the run one by one. -/
theorem streaming_algo_block_not_held_captureAt_le [Fintype H] (hD : Prior m f P D)
    (hB : ∀ ω, Builds m f (D ω) (world ω)) (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    (lookahead : ℕ+) (c : Weights) (u : ℝ) {adaptTime : ℝ} (hadapt : 0 < adaptTime) (la : ℕ+)
    {r : Fin R} (hr : m.host r ≠ m.sender) (b : ℕ)
    (sF : TwoPhaseLinkEpisodes m f m.sender (m.host r))
    (sR : TwoPhaseLinkEpisodes m f (m.host r) m.sender) {E : ℝ → ℝ}
    (hE : ∀ x, 0 ≤ x → Real.exp (-x) ≤ E x) {K : ℕ} (hK : 0 < K) {Δ : ℕ → ℝ} (hΔ : Monotone Δ)
    {β : ℝ} (hβ : 0 ≤ β) {gap : ℕ → ℝ} (hgap : ∀ s, 0 ≤ gap s) {L : ℝ}
    (hL : Δ (2 * K - 1) ≤ L) :
    let p := paramsOfTold m lookahead c u adaptTime
    let cfg := ToldConfig.ofTold m
    let pl : AttemptPlan H R m.sender (m.host r) :=
      AttemptPlan.ofOffsets f (m.host r) b hK hΔ hβ hgap
    P {ω | ¬ (Finset.Ico (b * m.devBlockSize none) ((b + 1) * m.devBlockSize none) : Set ℕ)
        ⊆ heldAt (adaptiveCodedSolutionOfTold m lookahead c u adaptTime) (world ω) la (m.host r)
          ((D ω).captureAt f (b * m.devBlockSize none) + L)}
      ≤ ENNReal.ofReal (attemptsBound K (p.fecK + p.fecParities - 1) p.fecParities
          (f.lossProbability m.sender (m.host r) + f.lossProbability (m.host r) m.sender)
          (roundLoss E (LossProc.episodes sF sR) β gap))
        + P {ω | AnyLate f cfg p b pl (world ω) la (D ω)
            ((D ω).captureAt f (b * m.devBlockSize none) + L)}
        + (P {ω | ¬ HandoversRegular cfg p b pl (world ω) la (D ω)}
          + P {ω | ¬ AsksRegular cfg p b pl (world ω) la (D ω)}
          + P {ω | ¬ AnswersRegular cfg p b pl (world ω) la (D ω)}
          + P {ω | ¬ TimesRegular f cfg p b pl (world ω) la (D ω)}
          + P {ω | ¬ SpacedRegular f b pl (D ω)}) := by
  intro p cfg pl
  have hdead : ∀ᵐ ω ∂P, pl.bound (2 * pl.attempts - 1) (D ω)
      ≤ (D ω).captureAt f (b * m.devBlockSize none) + L := by
    filter_upwards [hD.ae_regular] with ω hd
    have h1 : pl.bound (2 * pl.attempts - 1) (D ω)
        = (D ω).captureAtM f (b * m.devBlockSize none) + Δ (2 * K - 1) := rfl
    rw [h1, Draw.captureAtM_eq hd]
    linarith
  exact (streaming_algo_block_not_held_le hD hB hex lookahead c u hadapt la hr b sF sR hE pl
    (fun ω => (D ω).captureAt f (b * m.devBlockSize none) + L) hdead).trans
    (add_le_add le_rfl (measure_not_attemptsRegular_le P D world cfg p b pl la))

end Offsets

/-! ## When the receiver can ask, and what the lanes hold -/

section Conditions

variable {H : Type} {R : ℕ} [DecidableEq H] {m : Told H R} {f : Member m}

/-- **The timer events of a host on the run of the adaptive algorithm** (`adaptive_timer_at`): in a
world built from a regular draw, a host that has handled an event handles a timer event whenever its
clock reads a multiple `z * p.tick` of the timer period, at the true time `timeOf f h (z * p.tick)`,
which does not depend on the messages. -/
theorem adaptive_timer_at [Fintype H] {d : Draw H R} {w : World H R} (hB : Builds m f d w)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hd : d.Regular f) (lookahead : ℕ+)
    (c : Weights) (u : ℝ) {adaptTime : ℝ} (hadapt : 0 < adaptTime) (la : ℕ+) {h : H} {n₀ : ℕ}
    {obs : Observation H R (Msg H R ℝ × CodedSend)}
    (hat : HandlesAt (adaptiveCodedSolutionOfTold m lookahead c u adaptTime) w la n₀ h obs) {z : ℤ}
    (hz : (adaptiveCodedSolutionOfTold m lookahead c u adaptTime).eventTime w la n₀
      < d.timeOf f h (z * (paramsOfTold m lookahead c u adaptTime).tick)) :
    ∃ n, HandlesAt (adaptiveCodedSolutionOfTold m lookahead c u adaptTime) w la n h .timer
      ∧ (adaptiveCodedSolutionOfTold m lookahead c u adaptTime).eventTime w la n
        = d.timeOf f h (z * (paramsOfTold m lookahead c u adaptTime).tick) := by
  set p := paramsOfTold m lookahead c u adaptTime with hp
  have hread : ∀ a : ℝ, (w.clock h).read (d.timeOf f h a) = a := fun a => by
    rw [hB.clock]
    exact hd.reading_timeOf h a
  have htick : 0 < p.tick := deriveProtocolParams_tick_pos Nat.floor Real.sqrt
    (ToldConfig.ofTold m) lookahead (ObjectiveWeights.ofWeights c) u adaptTime (Real.exp_pos _)
    hadapt
  obtain ⟨n, hn, ht⟩ := timer_on_grid (ToldConfig.ofTold m) p htick w la
    (fun a => ⟨_, hread a⟩) (adaptive_passes hB hex hd lookahead c u hadapt la) hat (z := z)
    (by
      have h1 := (w.clock h).strictMono hz
      rw [hread] at h1
      exact h1)
  refine ⟨n, hn, (w.clock h).strictMono.injective ?_⟩
  rw [hread]
  exact ht

omit [DecidableEq H] in
/-- **The dedicated lanes for a sample rate of 48000, blocks of 512 frames, a capture buffer of
16 blocks, and a budget of 500 messages and 240000 frames per second** (`paramsOfTold_lanes`), for
clock rates of at most `1.002`: groups of four blocks with two parity symbols, sender-paced ARQ
batches of `6`, and per clock second 25 pings, 50 pongs, 25 reports/syncs, 25 timer feedbacks, 178
fresh audio symbols (91136 frames), and 197 ARQ retransmission symbols (148864 frames), with
`tick = exp κ / 23`. -/
theorem paramsOfTold_lanes (hrate : m.rate = 48000) (hblock : m.devBlockSize none = 512)
    (hbuf : m.captureBuffer = 16) (hmsg : m.messages = 500) (hfr : m.frames = 240000)
    (hclock : Real.exp m.clockTolerance ≤ 1002 / 1000) (lookahead : ℕ+) (c : Weights)
    (u adaptTime : ℝ) :
    let p := paramsOfTold m lookahead c u adaptTime
    (p.fecK : ℕ) = 4 ∧ p.fecParities = 2 ∧ p.arqBatchCap = 9
      ∧ p.pingMsgs = 22 ∧ p.pongMsgs = 22 ∧ p.reportMsgs = 22 ∧ p.fbMsgs = 22
      ∧ p.freshMsgs = 169 ∧ p.retxMsgs = 243
      ∧ p.freshFrames = 86528 ∧ p.retxFrames = 153472
      ∧ p.tick = Real.exp m.clockTolerance / 20 := by
  intro p
  have h1 : 1 ≤ Real.exp m.clockTolerance := Real.one_le_exp m.clockTolerance_nonneg
  have hcap : (ToldConfig.ofTold m).capBlock = 512 := (capBlock_ofTold m).trans hblock
  have hfloor : Nat.floor ((ToldConfig.ofTold m).rate / ((ToldConfig.ofTold m).capBlock : ℝ)
      * (ToldConfig.ofTold m).rateBound) = 93 := by
    rw [hcap]
    refine (Nat.floor_eq_iff (by
      refine mul_nonneg (div_nonneg ?_ (Nat.cast_nonneg _)) (Real.exp_pos _).le
      exact m.rate_pos.le)).2 ⟨?_, ?_⟩
    · change ((93 : ℕ) : ℝ) ≤ m.rate / ((512 : ℕ) : ℝ) * Real.exp m.clockTolerance
      rw [hrate]
      push_cast
      linarith
    · change m.rate / ((512 : ℕ) : ℝ) * Real.exp m.clockTolerance < ((93 : ℕ) : ℝ) + 1
      rw [hrate]
      push_cast
      linarith
  have hmsgs : (ToldConfig.ofTold m).messages = 500 := hmsg
  have hframes : (ToldConfig.ofTold m).frames = 240000 := hfr
  have hbufc : (ToldConfig.ofTold m).capBuffer = 16 := hbuf
  have hfloor' := hfloor
  rw [hcap] at hfloor'
  have hping : p.pingMsgs = 22 := by
    simp only [p, paramsOfTold, deriveProtocolParams, hfloor, hmsgs]; norm_num
  have hpong : p.pongMsgs = 22 := by
    simp only [p, paramsOfTold, deriveProtocolParams, hfloor, hmsgs]; norm_num
  have hrep : p.reportMsgs = 22 := by
    simp only [p, paramsOfTold, deriveProtocolParams, hfloor, hmsgs]; norm_num
  have hfb : p.fbMsgs = 22 := by
    simp only [p, paramsOfTold, deriveProtocolParams, hfloor, hmsgs]; norm_num
  have hpar : p.fecParities = 2 := by
    simp only [p, paramsOfTold, deriveProtocolParams, hcap, hfloor', hmsgs, hframes]; norm_num
  have hbatch : p.arqBatchCap = 9 := by
    simp only [p, paramsOfTold, deriveProtocolParams, hcap, hfloor', hmsgs, hframes, hbufc]
    norm_num
  have hfreshM : p.freshMsgs = 169 := by
    simp only [p, paramsOfTold, deriveProtocolParams, hcap, hfloor', hmsgs, hframes, hbufc]
    norm_num
  have hretxM : p.retxMsgs = 243 := by
    simp only [p, paramsOfTold, deriveProtocolParams, hcap, hfloor', hmsgs, hframes, hbufc]
    norm_num
  have hfreshF : p.freshFrames = 86528 := by
    simp only [p, paramsOfTold, deriveProtocolParams, hcap, hfloor', hmsgs, hframes, hbufc]
    norm_num
  have hretxF : p.retxFrames = 153472 := by
    simp only [p, paramsOfTold, deriveProtocolParams, hcap, hfloor', hmsgs, hframes, hbufc]
    norm_num
  refine ⟨rfl, hpar, hbatch, hping, hpong, hrep, hfb, hfreshM, hretxM, hfreshF, hretxF, ?_⟩
  have htick : p.tick = if 2 < p.pingMsgs then (ToldConfig.ofTold m).rateBound
      / ((p.pingMsgs - 2 : ℕ) : ℝ) else adaptTime := rfl
  rw [htick, hping]
  simp only [Nat.reduceLT, ↓reduceIte, Nat.reduceSub, Nat.cast_ofNat]
  rfl

end Conditions

end Unisono.Solutions.Adaptive

end
