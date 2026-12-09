/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.AlgorithmArqRegular
public import Unisono.Solutions.Adaptive.MessageDelays

/-!
# A block is missed, with the delays of the messages as part of the attempts

`streaming_algo_block_not_held_le` (`AlgorithmArqBridge`) bounds the probability that a receiver
does not hold a block at its deadline on the run of the adaptive algorithm by that of failed
attempts, plus the probabilities that a message that counts is late (`AnyLate`) and that the
attempts do not go as planned (`AttemptsRegular`). Here the delays of the messages are part of the
attempts (`MessageDelays`), and so are the wait of the sender's host before a handover and the
message that a question of the receiver needs: the receiver asks for a block only when it knows of a
block from that one on, so every round has a symbol of a later block before it, and whether this
symbol arrives is part of the round.

* `AttemptsKept`: what the algorithm has to do; what is lost or late when it does and a block is
  missed (`attempts_of_missed`).
* `streaming_algo_block_not_held_delay_le`, `streaming_algo_block_not_held_delay_ticks_le`: the
  probability that a block is missed is at most `attemptsBoundBy` plus the probability that the
  algorithm does not do its part.
* `measure_not_handoversReady_le`, `measure_not_laterBlocksReady_le`, `measure_not_canAsk_le`,
  `measure_not_canAnswer_le`: its parts, as conditions at the handovers of the sender, the timer
  events of the receiver and the feedback that the sender handles.

The conditions of `AttemptsRegular` are not needed. `AsksRegular` needs messages to arrive. Where
links or hosts pause at positive rates, for lengths without bound, `TimesRegular` and
`SpacedRegular` do not hold almost surely: a pause that begins in a window moves the releases of the
messages onto the link by more than any fixed length, and a pause that lasts from one window into
the next gives the messages of both the same release. Here such pauses make the attempts fail, at
the price of their probability.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open Unisono.Spec Unisono.Spec.StreamingWorld Unisono.Spec.CodedTransport
open Unisono.Solutions.Optimal.V2

/-! ## What is lost or late when a block is missed -/

section Missed

variable {H : Type} {R : ℕ} [DecidableEq H] {m : Told H R} {f : Member m} {cfg : ToldConfig H R ℝ}
  {p : ProtocolParams ℝ} {w : World H R} {la : ℕ+} {d : Draw H R} {j : H} {b : ℕ}
  {pl pn : AttemptPlan H R cfg.sender j} {tDead : Time} {J : ℝ} {v : DelayWindows}

/-- When the sender handles the handover of block `b` of the capture device, if it is not paused. -/
def readyAtM (f : Member m) (b : ℕ) (d : Draw H R) : Time :=
  fifoMax (fun b' => d.captureAtM f ((b' + 1) * m.devBlockSize none - 1) + d.deviceJitter none b') b

omit [DecidableEq H] in
/-- A handover is handled when it is ready or later. -/
theorem readyAtM_le (hd : d.Shaped f) (b : ℕ) : readyAtM f b d ≤ d.handedAtM f b :=
  le_add_of_nonneg_right (backlogM_nonneg (hd.hostPaused_right _) _)

/-- The symbols of the groups after that of block `b`, for groups of `k` blocks of `bs` frames. -/
def laterSymbols (k : ℕ+) (bs b : ℕ) : Set (Msg H R ℝ × CodedSend) :=
  {x | ∃ g idx, b / (k : ℕ) < g ∧ x.2 = .fec (fecGroup k bs g) idx}

/-- **The sender can send a block** (`CanSend`): when it handles the handover of block `b'`, the
handover brings the frames of the block, and the dedicated `.audioFresh` lane to `j` has room for
a systematic symbol and the parity symbols. -/
def CanSend (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (w : World H R) (la : ℕ+) (j : H)
    (b' : ℕ) : Prop :=
  ∀ n, HandlesAt (adaptiveCodedSolution cfg p) w la n cfg.sender
      (.handed ((w.source.brings b').map fun k => (k, w.target k)) (w.source.reported b')) →
    ((w.source.brings b').map fun k => (k, w.target k)) ≠ []
      ∧ HasRoom cfg p (hostAt cfg p w la n cfg.sender).log
        ((w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)) .audioFresh j
        (p.fecParities + 1) ((p.fecParities + 1) * cfg.capBlock)

/-- **A later block is ready shortly before every round** (`LaterBlocksReady`): at most `σ₀` after
the time `lead` before the window of a later attempt, the handover of a block of a later group is
ready, and the sender can send the block. From its symbol `j` learns that block `b` exists. -/
def LaterBlocksReady (f : Member m) (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) {j : H} (b : ℕ)
    (pl : AttemptPlan H R cfg.sender j) (lead σ₀ : ℝ) (w : World H R) (la : ℕ+)
    (d : Draw H R) : Prop :=
  ∀ a, 1 ≤ a → a < pl.attempts → ∃ b', b / (p.fecK : ℕ) < b' / (p.fecK : ℕ)
    ∧ pl.bound (2 * a) d - lead ≤ readyAtM f b' d
    ∧ readyAtM f b' d ≤ pl.bound (2 * a) d - lead + σ₀ ∧ CanSend cfg p w la j b'

/-- **The receiver can ask** (`CanAsk`): less than `ε` after the start of the window of every later
attempt, `j` handles a timer event; it has kept asking for at least `G` blocks, block `b + G` is not
handed over before `ε` after the start of the window, and the dedicated `.timerFeedback` lane of `j`
to the sender has room for its feedback message. -/
def CanAsk (f : Member m) (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) {j : H} (b : ℕ)
    (pl : AttemptPlan H R cfg.sender j) (ε : ℝ) (w : World H R) (la : ℕ+) (d : Draw H R) : Prop :=
  ∀ a, 1 ≤ a → a < pl.attempts → ∃ n G, HandlesAt (adaptiveCodedSolution cfg p) w la n j .timer
    ∧ pl.bound (2 * a) d ≤ (adaptiveCodedSolution cfg p).eventTime w la n
    ∧ (adaptiveCodedSolution cfg p).eventTime w la n < pl.bound (2 * a) d + ε
    ∧ G ≤ p.cacheCap ∧ GraceAtLeast cfg p w la j G n ∧ pl.bound (2 * a) d + ε ≤ readyAtM f (b + G) d
    ∧ HasRoom cfg p (hostAt cfg p w la n j).log
      ((w.clock j).read ((adaptiveCodedSolution cfg p).eventTime w la n)) .timerFeedback cfg.sender
      1 0

/-- **The sender can answer** (`CanAnswer`): block `b + cacheCap` is not handed over before the end
of the window of a later attempt; and when the sender handles feedback of `j` that lists block `b`
in the window, the estimated capture of the block in its cache is at most `maxLat` before, and fewer
than `arqBatchCap` retransmissions go out before that of the block, for which the dedicated
`.audioRetx` lane to `j` has room. -/
def CanAnswer (f : Member m) (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) {j : H} (b : ℕ)
    (pl : AttemptPlan H R cfg.sender j) (w : World H R) (la : ℕ+) (d : Draw H R) : Prop :=
  ∀ a, 1 ≤ a → a < pl.attempts → pl.bound (2 * a + 1) d ≤ readyAtM f (b + p.cacheCap) d
    ∧ ∀ n epoch missing stats cs brought stamp,
      HandlesAt (adaptiveCodedSolution cfg p) w la n cfg.sender
        (.received j (.feedback epoch missing stats, cs) brought stamp) → b ∈ missing →
      pl.bound (2 * a) d ≤ (adaptiveCodedSolution cfg p).eventTime w la n →
      (adaptiveCodedSolution cfg p).eventTime w la n < pl.bound (2 * a + 1) d →
      let now := (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
      let st := hostAt cfg p w la n cfg.sender
      ∀ e ∈ st.cache, e.1 = b → now - e.2.2.1 ≤ p.maxLat
        ∧ answersBefore cfg p st j now missing b < p.arqBatchCap
        ∧ arqPaced p st j now = true
        ∧ HasRoom cfg p st.log now .audioRetx j (answersBefore cfg p st j now missing b + 1)
          ((answersBefore cfg p st j now missing b + 1) * cfg.capBlock)
        ∧ (onRetxCooldown p.retxCooldown (st.lastRetx j) now b = false
          ∨ ∃ n' < n, pl.bound (2 * a) d ≤ (adaptiveCodedSolution cfg p).eventTime w la n'
            ∧ ∃ msg, (j, msg, .fec (fecGroup p.fecK cfg.capBlock (b / (p.fecK : ℕ)))
                (b % (p.fecK : ℕ))) ∈ sendsAt (adaptiveCodedSolution cfg p) w la n' cfg.sender)

/-- **The handovers are ready as planned** (`HandoversReady`): those of the blocks of the group of
block `b` are ready from the start of the first window on; that of `b` more than `s₀` before the end
of the first window, and all of them more than `s₁` before the end of the last one; and the sender
can send the blocks. -/
structure HandoversReady (f : Member m) (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) {j : H}
    (b : ℕ) (pl : AttemptPlan H R cfg.sender j) (s₀ s₁ : ℝ) (w : World H R) (la : ℕ+)
    (d : Draw H R) : Prop where
  start : ∀ b', b' / (p.fecK : ℕ) = b / (p.fecK : ℕ) → pl.bound 0 d ≤ readyAtM f b' d
  own : readyAtM f b d + s₀ < pl.bound 1 d
  group : ∀ b', b' / (p.fecK : ℕ) = b / (p.fecK : ℕ) →
    readyAtM f b' d + s₁ < pl.bound (2 * pl.attempts - 1) d
  send : ∀ b', b' / (p.fecK : ℕ) = b / (p.fecK : ℕ) → CanSend cfg p w la j b'

/-- **What the algorithm has to do for the attempts of a plan** (`AttemptsKept`): the handovers, the
symbols before the rounds, the questions and the answers go as planned. None of it needs a message
to arrive. What the network changes of it: the room in the lanes, through the feedback and the
retransmissions of the last second; how long the receiver keeps asking, through its levels, at least
`p.grace` blocks (`graceAtLeast_grace`); and the number of retransmissions before that of the block,
which always fits the batch when `arqBatchCap` is at least `cacheCap` (`answersBefore_lt_batch`). -/
structure AttemptsKept (f : Member m) (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) {j : H}
    (b : ℕ) (pl : AttemptPlan H R cfg.sender j) (v₀ v₁ : DelayWindows) (lead σ₀ ε : ℝ)
    (w : World H R) (la : ℕ+) (d : Draw H R) : Prop where
  handover : HandoversReady f cfg p b pl (v₀.limit (.host true)) (v₁.limit (.host true)) w la d
  later : LaterBlocksReady f cfg p b pl lead σ₀ w la d
  asks : CanAsk f cfg p b pl ε w la d
  answers : CanAnswer f cfg p b pl w la d

/-- **A receiver that knows of a block from `b` on asks for `b`** (`asksAt_of_known`) at an event as
in `CanAsk`: the newest block that it knows of is one that has been handed over, so it is less than
`G` blocks newer. -/
theorem asksAt_of_known (hR : RunOfDraw f cfg p w la d) (hj : j ≠ cfg.sender) {n G M : ℕ}
    (hat : HandlesAt (adaptiveCodedSolution cfg p) w la n j .timer) (hG : G ≤ p.cacheCap)
    (hgr : GraceAtLeast cfg p w la j G n)
    (hlt : (adaptiveCodedSolution cfg p).eventTime w la n < readyAtM f (b + G) d)
    (hroom : HasRoom cfg p (hostAt cfg p w la n j).log
      ((w.clock j).read ((adaptiveCodedSolution cfg p).eventTime w la n)) .timerFeedback cfg.sender
      1 0)
    (hM : (hostAt cfg p w la n j).rxMax = some M) (hb : b ≤ M) : AsksAt cfg p w la j b n := by
  refine ⟨hat, ⟨G, M, hG, hgr, hM, hb, not_le.1 fun hle => ?_⟩, hroom⟩
  obtain ⟨n', hn', h1⟩ := rxMax_handed hR.sender hR.first hR.passes hj n M hM
  have h2 := w.source.handed_mono hle
  rw [hR.handed] at h2
  have h3 := CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la hn'.le
  linarith [readyAtM_le (f := f) hR.shaped (b + G)]

/-- The jitter and the drop of a message that is dropped or has a jitter above `J`. -/
def badDraws (J : ℝ) : Set (ℝ × Bool) := {z | z.2 = true ∨ J < z.1}

/-- **The first message of a kind in a window is dropped or has a jitter above `J`** (`FirstBad`):
the first one that the run sends from host `h` to host `dest`, with a content in `C`, from `t₀` to
before `t₁`. -/
def FirstBad (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (w : World H R) (la : ℕ+)
    (d : Draw H R) (J : ℝ) (h dest : H) (C : Set (Msg H R ℝ × CodedSend)) (t₀ t₁ : Time) : Prop :=
  ∃ n l, FirstSent (adaptiveCodedSolution cfg p) w la h dest C t₀ t₁ n l
    ∧ drawOf (h, dest) (numberAt (adaptiveCodedSolution cfg p) w la h dest n l) d ∈ badDraws J

/-- **A message that counts is dropped or has a jitter above `J`** (`BadDraw`): the first one of its
kind in its window. -/
def CountedMessage.BadDraw (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (b : ℕ)
    (pl : AttemptPlan H R cfg.sender j) (w : World H R) (la : ℕ+) (d : Draw H R) (J : ℝ)
    (x : CountedMessage) : Prop :=
  FirstBad cfg p w la d J (x.host cfg.sender j) (x.dest cfg.sender j)
    (x.content p.fecK cfg.capBlock b) (pl.bound x.first d)
    (pl.bound (x.last (b % (p.fecK : ℕ)) pl.attempts) d)

/-- **The symbol before a round is dropped or has a jitter above `J`** (`LaterSymbolBad`): the first
symbol of a later group that the sender sends to `j` in the window of `pn` before round `a + 1`. -/
def LaterSymbolBad (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (b : ℕ)
    (pn : AttemptPlan H R cfg.sender j) (w : World H R) (la : ℕ+) (d : Draw H R) (J : ℝ)
    (a : ℕ) : Prop :=
  FirstBad cfg p w la d J cfg.sender j (laterSymbols p.fecK cfg.capBlock b)
    (pn.bound (2 * (a + 1)) d) (pn.bound (2 * (a + 1) + 1) d)

/-- When the run sends a message of a kind in a window, the first one, if it is not dropped and does
not have a jitter above `J`. -/
theorem first_of_sentIn {h dest : H} {C : Set (Msg H R ℝ × CodedSend)} {t₀ t₁ : Time} {n l : ℕ}
    (hsent : SentIn (adaptiveCodedSolution cfg p) w la h dest C t₀ t₁ n l)
    (hbad : ¬ FirstBad cfg p w la d J h dest C t₀ t₁) :
    ∃ n₁ l₁ s, (sendsAt (adaptiveCodedSolution cfg p) w la n₁ h)[l₁]? = some s ∧ s.1 = dest
      ∧ s.2 ∈ C ∧ n₁ ≤ n ∧ t₀ ≤ (adaptiveCodedSolution cfg p).eventTime w la n₁
      ∧ d.dropped h dest (numberAt (adaptiveCodedSolution cfg p) w la h dest n₁ l₁) = false
      ∧ d.pktJitter h dest (numberAt (adaptiveCodedSolution cfg p) w la h dest n₁ l₁) ≤ J := by
  obtain ⟨n₁, l₁, hfst⟩ := hsent.exists_first
  obtain ⟨s, hs, hd, hC⟩ := hfst.1.1
  have hdraw : ¬ (d.dropped h dest (numberAt (adaptiveCodedSolution cfg p) w la h dest n₁ l₁) = true
      ∨ J < d.pktJitter h dest (numberAt (adaptiveCodedSolution cfg p) w la h dest n₁ l₁)) :=
    fun h' => hbad ⟨n₁, l₁, hfst, h'⟩
  rw [not_or, not_lt, Bool.not_eq_true] at hdraw
  refine ⟨n₁, l₁, s, hs, hd, hC, ?_, hfst.1.2.1, hdraw⟩
  rcases hfst.2 n l hsent with h' | h'
  exacts [h'.le, h'.1.le]

/-- **A message that is not lost is handled** when it is observed. -/
theorem handled_of_not_lost (hR : RunOfDraw f cfg p w la d) {n l : ℕ} {h dest : H}
    {s : H × Msg H R ℝ × CodedSend}
    (hs : (sendsAt (adaptiveCodedSolution cfg p) w la n h)[l]? = some s) (hd : s.1 = dest)
    (hlost : ¬ d.lost f h dest ((adaptiveCodedSolution cfg p).eventTime w la n)
      (numberAt (adaptiveCodedSolution cfg p) w la h dest n l)) :
    ∃ n' cs fr stamp, n < n' ∧ HandlesAt (adaptiveCodedSolution cfg p) w la n' dest
        (.received h (s.2.1, cs) fr stamp)
      ∧ (adaptiveCodedSolution cfg p).eventTime w la n'
        = d.observed f h dest ((adaptiveCodedSolution cfg p).eventTime w la n)
          (numberAt (adaptiveCodedSolution cfg p) w la h dest n l) := by
  subst hd
  obtain ⟨n', q, msg, hn', he, hq, ht, horig, hdest, hcont⟩ :=
    arrives_of_not_lost hR.deliver hR.passes hs hlost
  have hat : HandlesAt (adaptiveCodedSolution cfg p) w la n' s.1 (.received h
      (s.2.1, s.2.2.authorize (((adaptiveCodedSolution cfg p).states w la (n + 1)).held h))
      (((adaptiveCodedSolution cfg p).states w la n').brought msg)
      ((w.clock s.1).read msg.reached)) := by
    obtain ⟨ht', hobs, -⟩ := arrival_step (adaptiveCodedSolution cfg p) w la he hq
    unfold HandlesAt
    rw [hobs, hdest, Function.update_self, horig, hcont, ht']
  exact ⟨n', _, _, _, hn', hat, ht⟩

omit [DecidableEq H] in
/-- The bound of the time until a message reaches the receiver is nonnegative. -/
theorem DelayWindows.Valid.travel_nonneg {i : H} (hv : v.Valid f i j) (hJ : 0 ≤ J) (s : Bool) :
    0 ≤ v.travel f i j J s := by
  have hl := hv.limit_nonneg
  have h₁ := mul_nonneg (f.stormCoupling_nonneg (sideHost i j s) (sideHost i j !s)) (hl (.med s))
  have h₂ := mul_nonneg (f.channelCoupling_nonneg (sideHost i j s) (sideHost i j !s)) (hl .chan)
  have h₃ := (f.roundTrip_pos (sideHost i j s) (sideHost i j !s)).le
  have h₄ := mul_nonneg (maxJitterScale_pos f (sideHost i j s) (sideHost i j !s)).le (hl (.own s))
  unfold DelayWindows.travel
  linarith [hl (.host s), hl (.link s), hl (.tx s)]

omit [DecidableEq H] in
/-- The bound of the delay of a message is nonnegative. -/
theorem DelayWindows.Valid.delay_nonneg {i : H} (hv : v.Valid f i j) (hJ : 0 ≤ J) (s : Bool) :
    0 ≤ v.delay f i j J s :=
  add_nonneg (add_nonneg (hv.travel_nonneg hJ s) (hv.limit_nonneg _)) (hv.limit_nonneg _)

omit [DecidableEq H] in
/-- Shorter windows of sending fit when longer ones do. -/
theorem DelayWindows.Fits.mono {i : H} {σ σ' : ℝ} {s : Bool}
    (h : v.Fits f i j J σ s) (hσ : σ' ≤ σ) : v.Fits f i j J σ' s where
  send := hσ.trans h.send
  leave x hx := by linarith [h.leave x hx]
  release x hx := by linarith [h.release x hx]
  channel := by linarith [h.channel]
  arrive := by linarith [h.arrive]
  reach := by linarith [h.reach]

omit [DecidableEq H] in
/-- When the wait of the sender's host is not above its limit in a window, a handover that is ready
in the window is handled within the limit after. -/
theorem handed_le_of_not_fails (hR : d.Shaped f) (hms : m.sender = cfg.sender) {S : Finset Bool}
    (hS : true ∈ S) {T : Draw H R → Time} (hok : d ∉ v.fails cfg.sender j S T) {b' : ℕ}
    (h₁ : T d ≤ readyAtM f b' d) (h₂ : readyAtM f b' d ≤ T d + v.length (.host true)) :
    d.handedAtM f b' ≤ readyAtM f b' d + v.limit (.host true) := by
  have hwait : GenerativeWorld.backlog (d.hostPaused cfg.sender) (readyAtM f b' d)
      ≤ v.limit (.host true) :=
    DelayProc.backlog_le_of_not_above (x := .host true) (i := cfg.sender) (j := j) hR rfl
      (fun h => hok (Or.inl ⟨.host true, Finset.mem_biUnion.2 ⟨true, hS, by decide⟩, h⟩)) h₁ h₂
  have hhanded : d.handedAtM f b' = readyAtM f b' d
      + GenerativeWorld.backlog (d.hostPaused cfg.sender) (readyAtM f b' d) := by
    rw [backlog_eq_backlogM (hR.hostPaused_monotone _) (hR.hostPaused_right _), ← hms]
    rfl
  linarith

/-- **The receiver knows of a block from `b` on when a round starts** (`known_of_laterBlocks`), and
`b` has been handed over, when a later block is ready shortly before, the processes of the round
stay below their limits, and the draw of the symbol before the round is not bad. -/
theorem known_of_laterBlocks (hR : RunOfDraw f cfg p w la d) (hms : m.sender = cfg.sender)
    (hj : j ∈ cfg.remotes) {lead σ₀ σ : ℝ} (hann : LaterBlocksReady f cfg p b pl lead σ₀ w la d)
    (hfit : v.Fits f cfg.sender j J σ true) (hσ : σ₀ + v.limit (.host true) < σ)
    (hlead : σ + v.delay f cfg.sender j J true ≤ lead) {a : ℕ} (ha : a + 1 < pl.attempts)
    (hpn : pn.bound (2 * (a + 1)) d = pl.bound (2 * (a + 1)) d - lead
      ∧ pn.bound (2 * (a + 1) + 1) d = pl.bound (2 * (a + 1)) d - lead + σ)
    (hv : v.Valid f cfg.sender j)
    (hok : d ∉ v.fails cfg.sender j Finset.univ fun d => pl.bound (2 * (a + 1)) d - lead)
    (hbad : ¬ LaterSymbolBad cfg p b pn w la d J a) {n : ℕ}
    (hn : pl.bound (2 * (a + 1)) d ≤ (adaptiveCodedSolution cfg p).eventTime w la n) :
    (∃ M, (hostAt cfg p w la n j).rxMax = some M ∧ b ≤ M)
      ∧ b < ((adaptiveCodedSolution cfg p).states w la n).handedNext := by
  have hjs : j ≠ cfg.sender := of_decide_eq_true (List.mem_filter.1 hj).2
  obtain ⟨b', hgrp, h0, h1, hsend⟩ := hann (a + 1) (Nat.le_add_left 1 a) ha
  obtain ⟨n₀, hat, ht, hcount⟩ := handover_step cfg p w la hR.sender hR.passes b'
  obtain ⟨hfresh, hroom⟩ := hsend n₀ hat
  have hhand := handed_le_of_not_fails hR.shaped hms (Finset.mem_univ true) hok h0
    (by linarith [hfit.send, hv.limit_nonneg (.host true)])
  have hready := readyAtM_le (f := f) hR.shaped b'
  rw [← hR.handed, ← ht] at hhand hready
  -- the symbol of the later block is sent in the window before the round
  obtain ⟨msg, hmsg⟩ := (handed_symbols_sent hj hfresh hroom).1
  rw [hcount] at hmsg
  obtain ⟨l₀, hl₀⟩ := List.mem_iff_getElem?.1 (mem_sendsAt_of_mem_sends hat hmsg)
  have hsent : SentIn (adaptiveCodedSolution cfg p) w la cfg.sender j
      (laterSymbols p.fecK cfg.capBlock b) (pn.bound (2 * (a + 1)) d)
      (pn.bound (2 * (a + 1) + 1) d) n₀ l₀ :=
    ⟨⟨_, hl₀, rfl, _, _, hgrp, rfl⟩, by rw [hpn.1]; linarith, by rw [hpn.2]; linarith⟩
  obtain ⟨n₁, l₁, s, hs, hd, ⟨g, idx, hg, hc⟩, hn₁, h2, hdrop, hJ⟩ := first_of_sentIn hsent hbad
  have ht₁ := CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la hn₁
  rw [hpn.1] at h2
  obtain ⟨hlost, hobs⟩ := not_lost_and_observed_le hR.shaped hv hfit (Finset.mem_univ true) hok
    (t := (adaptiveCodedSolution cfg p).eventTime w la n₁) h2 (by linarith) hdrop hJ
  obtain ⟨n₂, cs, fr, stamp, -, hat₂, ht₂⟩ := handled_of_not_lost hR hs hd hlost
  have h3 : (adaptiveCodedSolution cfg p).eventTime w la n₂
      ≤ (adaptiveCodedSolution cfg p).eventTime w la n₁ + v.delay f cfg.sender j J true :=
    ht₂.trans_le hobs
  -- it is an audio message of a later block
  obtain ⟨seq, _, _, _, _, _, hseq, hgrp'⟩ :=
    (audio_of_sendsAt hR.sender (List.mem_of_getElem? hs)).1 _ idx hc
  rw [hseq] at hat₂
  have hlt : n₂ < n := by
    by_contra hle
    linarith [CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la (not_lt.1 hle)]
  obtain ⟨M, hM, hle⟩ := le_rxMax_of_audio hjs hat₂ hlt
  rw [fecGroup_injective p.fecK cfg.capBlock hgrp'] at hg
  have hbs : b < seq := not_le.1 fun hsb => absurd (Nat.div_le_div_right hsb) (not_le.2 hg)
  exact ⟨⟨M, hM, hbs.le.trans hle⟩, hbs.trans ((seq_lt_of_handlesAt hR.sender hat₂).trans_le
    (handedNext_mono (adaptiveCodedSolution cfg p) w la hlt.le))⟩

/-- The contents of a symbol of the group of block `b` are first sent at the handover of its block:
not before. -/
theorem symbolBlock_lt_handedNext (hR : RunOfDraw f cfg p w la d) {n idx : ℕ}
    {s : H × Msg H R ℝ × CodedSend}
    (hs : s ∈ sendsAt (adaptiveCodedSolution cfg p) w la n cfg.sender)
    (hc : s.2.2 = .fec (fecGroup p.fecK cfg.capBlock (b / (p.fecK : ℕ))) idx) :
    symbolBlock p.fecK b idx < ((adaptiveCodedSolution cfg p).states w la (n + 1)).handedNext := by
  rcases symbolBefore_of_sendsAt cfg p w la hR.sender n hs with h1 | ⟨g, i, hgi, hsym⟩
  · rw [h1] at hc
    exact absurd hc nofun
  · rw [hgi] at hc
    obtain ⟨hg, rfl⟩ := CodedSend.fec.inj hc
    obtain rfl := fecGroup_injective p.fecK cfg.capBlock hg
    have hk := p.fecK.pos
    unfold symbolBlock
    rcases hsym with ⟨hik, h1⟩ | h1
    · rw [min_eq_left (by omega)]
      exact h1
    · rw [Nat.succ_mul] at h1
      have := min_le_right i ((p.fecK : ℕ) - 1)
      omega

/-- A block that the sender can send comes with its frames. -/
theorem brings_ne_nil_of_canSend (hR : RunOfDraw f cfg p w la d) {b' : ℕ}
    (hsend : CanSend cfg p w la j b') : w.source.brings b' ≠ [] := by
  obtain ⟨n, hat, -, -⟩ := handover_step cfg p w la hR.sender hR.passes b'
  exact fun h => (hsend n hat).1 (by rw [h]; rfl)

/-- The sender sends a symbol of the group of block `b` at the handover of its block, when it can
send the block, the blocks of the group come with their frames, and the cache has room for the
group. -/
theorem symbol_sent (hs : w.sender = cfg.sender) (hj : j ∈ cfg.remotes)
    (hkc : (p.fecK : ℕ) - 1 ≤ p.cacheCap) {idx : ℕ} (hidx : idx < (p.fecK : ℕ) + p.fecParities)
    (hbr : ∀ b', b' / (p.fecK : ℕ) = b / (p.fecK : ℕ) → w.source.brings b' ≠ [])
    (hsend : CanSend cfg p w la j (symbolBlock p.fecK b idx)) {n : ℕ}
    (hat : HandlesAt (adaptiveCodedSolution cfg p) w la n cfg.sender
      (.handed ((w.source.brings (symbolBlock p.fecK b idx)).map fun k => (k, w.target k))
        (w.source.reported (symbolBlock p.fecK b idx))))
    (hcount : (hostAt cfg p w la n cfg.sender).capCount = symbolBlock p.fecK b idx) :
    ∃ (l : ℕ) (s : H × Msg H R ℝ × CodedSend),
      (sendsAt (adaptiveCodedSolution cfg p) w la n cfg.sender)[l]? = some s ∧ s.1 = j
        ∧ s.2 ∈ (CountedMessage.symbol idx).content p.fecK cfg.capBlock b := by
  obtain ⟨hfresh, hroom⟩ := hsend n hat
  have hk := p.fecK.pos
  have hdiv : symbolBlock p.fecK b idx / (p.fecK : ℕ) = b / (p.fecK : ℕ) := symbolBlock_div _ _ _
  have hentry : ∀ {msg : Msg H R ℝ}, (j, msg, some (b / (p.fecK : ℕ), idx))
      ∈ (stepHost Nat.floor Int.floor cfg p cfg.sender (hostAt cfg p w la n cfg.sender)
        ⟨(w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n),
          .handed ((w.source.brings (symbolBlock p.fecK b idx)).map fun k => (k, w.target k))
            (w.source.reported (symbolBlock p.fecK b idx))⟩).2.sends →
      ∃ (l : ℕ) (s : H × Msg H R ℝ × CodedSend),
        (sendsAt (adaptiveCodedSolution cfg p) w la n cfg.sender)[l]? = some s ∧ s.1 = j
          ∧ s.2 ∈ (CountedMessage.symbol idx).content p.fecK cfg.capBlock b := fun hmsg => by
    obtain ⟨l, hl⟩ := List.mem_iff_getElem?.1 (mem_sendsAt_of_mem_sends hat hmsg)
    exact ⟨l, _, hl, rfl, rfl⟩
  by_cases hik : idx < (p.fecK : ℕ)
  · have hmod : symbolBlock p.fecK b idx % (p.fecK : ℕ) = idx := by
      unfold symbolBlock
      rw [min_eq_left (by omega), Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hik]
    obtain ⟨msg, hmsg⟩ := (handed_symbols_sent hj hfresh hroom).1
    rw [hcount, hdiv, hmod] at hmsg
    exact hentry hmsg
  · have hgrp : (symbolBlock p.fecK b idx + 1) % (p.fecK : ℕ) = 0 := by
      unfold symbolBlock
      rw [min_eq_right (by omega), show b / (p.fecK : ℕ) * (p.fecK : ℕ) + ((p.fecK : ℕ) - 1) + 1
        = (b / (p.fecK : ℕ) + 1) * (p.fecK : ℕ) by rw [Nat.succ_mul]; omega]
      exact Nat.mul_mod_left _ _
    have hnext := (hostAt_sender cfg p w la hs n).1
    have hblock : symbolBlock p.fecK b idx = b / (p.fecK : ℕ) * (p.fecK : ℕ) + ((p.fecK : ℕ) - 1) := by
      unfold symbolBlock
      rw [min_eq_right (by omega)]
    have hcached : groupCached ((hostAt cfg p w la n cfg.sender).cache.map Prod.fst)
        (hostAt cfg p w la n cfg.sender).capCount ((p.fecK : ℕ) - 1) = true := by
      rw [hnext]
      rw [hnext, hblock] at hcount
      refine groupCached_of_brought hs hkc (by omega) fun s h₁ h₂ => hbr s ?_
      exact Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)
    obtain ⟨msg, hmsg⟩ := (handed_symbols_sent hj hfresh hroom).2 (by rw [hcount]; exact hgrp)
      hcached (idx - (p.fecK : ℕ)) (by omega)
    rw [hcount, hdiv, Nat.add_sub_cancel' (not_lt.1 hik)] at hmsg
    exact hentry hmsg

/-- **A symbol of the group arrives**, when the handover of its block is ready in time and the
sender can send the blocks of the group, unless its processes may lose or delay it, or its draw is
bad. -/
theorem symbol_arrives_or (hR : RunOfDraw f cfg p w la d) (hms : m.sender = cfg.sender)
    (hj : j ∈ cfg.remotes) (hv : v.Valid f cfg.sender j)
    (hfit : v.Fits f cfg.sender j J (v.limit (.host true)) true) {idx : ℕ}
    (hidx : idx < (p.fecK : ℕ) + p.fecParities)
    (h0 : pl.bound 0 d ≤ readyAtM f (symbolBlock p.fecK b idx) d)
    (h1 : readyAtM f (symbolBlock p.fecK b idx) d + v.limit (.host true)
      < pl.bound ((CountedMessage.symbol idx).last (b % (p.fecK : ℕ)) pl.attempts) d)
    (hsend : ∀ b', b' / (p.fecK : ℕ) = b / (p.fecK : ℕ) → CanSend cfg p w la j b') :
    d ∈ v.fails cfg.sender j {true} (readyAtM f (symbolBlock p.fecK b idx))
      ∨ (CountedMessage.symbol idx).BadDraw cfg p b pl w la d J
      ∨ ∃ n q msg, earliest (((adaptiveCodedSolution cfg p).states w la n).toState.key w)
            ((adaptiveCodedSolution cfg p).states w la n).toState.due = some (.arrival q)
        ∧ ((adaptiveCodedSolution cfg p).states w la n).inFlight[q]? = some msg
        ∧ (adaptiveCodedSolution cfg p).eventTime w la n
          ≤ pl.bound ((CountedMessage.symbol idx).last (b % (p.fecK : ℕ)) pl.attempts) d
            + v.delay f cfg.sender j J true
        ∧ msg.destination = j ∧ msg.contents.2
          = .fec (fecGroup p.fecK cfg.capBlock (b / (p.fecK : ℕ))) idx := by
  by_cases hok : d ∈ v.fails cfg.sender j {true} (readyAtM f (symbolBlock p.fecK b idx))
  · exact Or.inl hok
  by_cases hbad : (CountedMessage.symbol idx).BadDraw cfg p b pl w la d J
  · exact Or.inr (Or.inl hbad)
  have hhand := handed_le_of_not_fails hR.shaped hms (Finset.mem_singleton_self true) hok le_rfl
    (le_add_of_nonneg_right (hv.length_nonneg _))
  have hready := readyAtM_le (f := f) hR.shaped (symbolBlock p.fecK b idx)
  -- the symbol is sent at the handover of its block
  obtain ⟨n₀, hat, ht, hcount⟩ :=
    handover_step cfg p w la hR.sender hR.passes (symbolBlock p.fecK b idx)
  obtain ⟨l₀, s₀, hs₀, hd₀, hc₀⟩ := symbol_sent hR.sender hj hR.cache hidx
    (fun b' hb' => brings_ne_nil_of_canSend hR (hsend b' hb'))
    (hsend _ (symbolBlock_div _ _ _)) hat hcount
  rw [hR.handed] at ht
  obtain ⟨n, l, s, hs, hd, hc, hn, -, hdrop, hJ⟩ := first_of_sentIn (n := n₀) (l := l₀)
    ⟨⟨s₀, hs₀, hd₀, hc₀⟩, by rw [ht]; exact h0.trans hready, by rw [ht]; linarith⟩ hbad
  -- and not before
  have hnext := symbolBlock_lt_handedNext hR (List.mem_of_getElem? hs) hc
  have hle : n₀ ≤ n := by
    by_contra hlt
    have h2 := handedNext_mono (adaptiveCodedSolution cfg p) w la (show n + 1 ≤ n₀ by omega)
    rw [(hostAt_sender cfg p w la hR.sender n₀).1] at hcount
    simp only [hcount] at h2
    omega
  obtain rfl := le_antisymm hn hle
  obtain ⟨hlost, hobs⟩ := not_lost_and_observed_le hR.shaped hv hfit
    (Finset.mem_singleton_self true) hok (t := (adaptiveCodedSolution cfg p).eventTime w la n)
    (by rw [ht]; exact hready) (by rw [ht]; exact hhand) hdrop hJ
  obtain ⟨n', q, msg, he, hq, ht', hdest, hcont⟩ :=
    symbol_arrives hR.sender hR.first hR.deliver hR.passes hs hd hc hlost
  refine Or.inr (Or.inr ⟨n', q, msg, he, hq, ht'.trans_le (hobs.trans ?_), hdest, hcont⟩)
  rw [ht]
  linarith

/-- **The block's own symbol may be lost or late** when the block is missed. -/
theorem own_symbol_of_missed (hR : RunOfDraw f cfg p w la d) (hms : m.sender = cfg.sender)
    (hj : j ∈ cfg.remotes) {s₁ : ℝ}
    (hhand : HandoversReady f cfg p b pl (v.limit (.host true)) s₁ w la d)
    (hv : v.Valid f cfg.sender j) (hfit : v.Fits f cfg.sender j J (v.limit (.host true)) true)
    (hdead : pl.bound 1 d + v.delay f cfg.sender j J true ≤ tDead)
    (hmiss : ¬ (Finset.Ico (b * cfg.capBlock) ((b + 1) * cfg.capBlock) : Set ℕ)
      ⊆ heldAt (adaptiveCodedSolution cfg p) w la j tDead) :
    d ∈ v.fails cfg.sender j {true} (readyAtM f b)
      ∨ (CountedMessage.symbol (b % (p.fecK : ℕ))).BadDraw cfg p b pl w la d J := by
  have hlast : (CountedMessage.symbol (b % (p.fecK : ℕ))).last (b % (p.fecK : ℕ)) pl.attempts = 1 :=
    ite_eq_left rfl
  have hself := symbolBlock_own p.fecK b
  have h := symbol_arrives_or (pl := pl) (b := b) (idx := b % (p.fecK : ℕ)) hR hms hj hv hfit
    (Nat.lt_add_right p.fecParities (Nat.mod_lt b p.fecK.pos))
    (by rw [hself]; exact hhand.start b rfl) (by rw [hself, hlast]; exact hhand.own)
    hhand.send
  rw [hself, hlast] at h
  rcases h with h | h | ⟨n, q, msg, he, hq, ht, hdest, hcont⟩
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd (held_of_own_symbol he hq hdest hcont (ht.trans hdead)) hmiss

/-- **As many other symbols as there are parity symbols may be lost or late** when the block is
missed. -/
theorem symbols_of_missed (hR : RunOfDraw f cfg p w la d) (hms : m.sender = cfg.sender)
    (hj : j ∈ cfg.remotes) {s₀ : ℝ}
    (hhand : HandoversReady f cfg p b pl s₀ (v.limit (.host true)) w la d)
    (hv : v.Valid f cfg.sender j) (hfit : v.Fits f cfg.sender j J (v.limit (.host true)) true)
    (hdead : pl.bound (2 * pl.attempts - 1) d + v.delay f cfg.sender j J true ≤ tDead)
    (hmiss : ¬ (Finset.Ico (b * cfg.capBlock) ((b + 1) * cfg.capBlock) : Set ℕ)
      ⊆ heldAt (adaptiveCodedSolution cfg p) w la j tDead) :
    ∃ S ⊆ (Finset.range ((p.fecK : ℕ) + p.fecParities)).erase (b % (p.fecK : ℕ)),
      S.card = p.fecParities ∧ ∀ idx ∈ S,
        d ∈ v.fails cfg.sender j {true} (readyAtM f (symbolBlock p.fecK b idx))
          ∨ (CountedMessage.symbol idx).BadDraw cfg p b pl w la d J := by
  classical
  set N := (p.fecK : ℕ) + p.fecParities with hN
  set own := b % (p.fecK : ℕ) with hown
  set F : Finset ℕ := (Finset.range N).filter fun idx => idx = own
    ∨ d ∈ v.fails cfg.sender j {true} (readyAtM f (symbolBlock p.fecK b idx))
    ∨ (CountedMessage.symbol idx).BadDraw cfg p b pl w la d J with hF
  have harr : ∀ idx ∈ Finset.range N \ F, ∃ n q msg,
      earliest (((adaptiveCodedSolution cfg p).states w la n).toState.key w)
          ((adaptiveCodedSolution cfg p).states w la n).toState.due = some (.arrival q)
        ∧ ((adaptiveCodedSolution cfg p).states w la n).inFlight[q]? = some msg
        ∧ (adaptiveCodedSolution cfg p).eventTime w la n ≤ tDead
        ∧ msg.destination = j ∧ msg.contents.2
          = .fec (fecGroup p.fecK cfg.capBlock (b / (p.fecK : ℕ))) idx := by
    intro idx hidx
    obtain ⟨hidxN, hidxF⟩ := Finset.mem_sdiff.1 hidx
    have hne : idx ≠ own := fun h => hidxF (Finset.mem_filter.2 ⟨hidxN, Or.inl h⟩)
    have hlast : (CountedMessage.symbol idx).last (b % (p.fecK : ℕ)) pl.attempts
        = 2 * pl.attempts - 1 := ite_eq_right hne
    have hdiv := symbolBlock_div p.fecK b idx
    have h := symbol_arrives_or (pl := pl) (b := b) hR hms hj hv hfit (Finset.mem_range.1 hidxN)
      (hhand.start _ hdiv) (by rw [hlast]; exact hhand.group _ hdiv) hhand.send
    rw [hlast] at h
    rcases h with h | h | ⟨n, q, msg, he, hq, ht, h⟩
    · exact absurd (Finset.mem_filter.2 ⟨hidxN, Or.inr (Or.inl h)⟩) hidxF
    · exact absurd (Finset.mem_filter.2 ⟨hidxN, Or.inr (Or.inr h)⟩) hidxF
    · exact ⟨n, q, msg, he, hq, ht.trans hdead, h⟩
  have hfew : (Finset.range N \ F).card < (p.fecK : ℕ) := by
    by_contra hge
    have hmsg0 : Nonempty (InFlight H (Msg H R ℝ × CodedSend)) := by
      obtain ⟨idx, hidx⟩ := Finset.card_pos.1 (lt_of_lt_of_le p.fecK.pos (not_lt.1 hge))
      obtain ⟨-, -, msg, -⟩ := harr idx hidx
      exact ⟨msg⟩
    choose! n q msg he hq ht hdest hcont using harr
    obtain ⟨idx, hidx, hsub⟩ := block_held_of_arrivals (adaptiveCodedSolution cfg p) w la p.fecK
      cfg.capBlock b (not_lt.1 hge) he hq hdest hcont
    exact hmiss (subset_heldAt (ht idx hidx) hsub)
  obtain ⟨S, hS, hScard⟩ := Finset.exists_subset_card_eq (s := F.erase own)
    (n := p.fecParities) (by
      have h1 := Finset.card_sdiff_add_card_eq_card (show F ⊆ Finset.range N from
        Finset.filter_subset _ _)
      have h2 := Finset.pred_card_le_card_erase (s := F) (a := own)
      rw [Finset.card_range] at h1
      omega)
  refine ⟨S, fun idx hidx => ?_, hScard, fun idx hidx => ?_⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_erase.1 (hS hidx)
    exact Finset.mem_erase.2 ⟨h1, (Finset.mem_filter.1 h2).1⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_erase.1 (hS hidx)
    exact (Finset.mem_filter.1 h2).2.resolve_left h1

/-- A block is not handed over before its handover is ready. -/
theorem handedNext_le_of_lt (hR : RunOfDraw f cfg p w la d) {n s : ℕ}
    (ht : (adaptiveCodedSolution cfg p).eventTime w la n < readyAtM f s d) :
    ((adaptiveCodedSolution cfg p).states w la n).handedNext ≤ s := by
  by_contra hlt
  rw [not_le] at hlt
  cases n with
  | zero => exact absurd hlt (Nat.not_lt_zero s)
  | succ n =>
    have h1 := handed_le_eventTime hR.sender hR.passes hlt
    have h2 := CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la (Nat.le_succ n)
    rw [hR.handed] at h1
    linarith [readyAtM_le (f := f) hR.shaped s]

/-- **The request of a later attempt is handled in its window**, when the block is missed, the
receiver knows of a block from `b` on when the window starts, the processes of the round stay below
their limits and the draw of the request is not bad. -/
theorem request_handled (hR : RunOfDraw f cfg p w la d) (hjs : j ≠ cfg.sender) {lead ε δ : ℝ}
    (hlead : 0 ≤ lead) (hasks : CanAsk f cfg p b pl ε w la d) (hv : v.Valid f cfg.sender j)
    (hJ : 0 ≤ J) (hreq : v.Fits f cfg.sender j J (lead + ε) false)
    (hδ : ε + v.delay f cfg.sender j J false ≤ δ) {a : ℕ} (ha : a + 1 < pl.attempts)
    (hwin : pl.bound (2 * (a + 1) + 1) d = pl.bound (2 * (a + 1)) d + δ)
    (hnot : ∀ n, (adaptiveCodedSolution cfg p).eventTime w la n < pl.bound (2 * (a + 1) + 1) d →
      ¬ Finset.Ico (b * cfg.capBlock) ((b + 1) * cfg.capBlock)
        ⊆ ((adaptiveCodedSolution cfg p).states w la n).held j)
    (hknow : ∀ n, pl.bound (2 * (a + 1)) d ≤ (adaptiveCodedSolution cfg p).eventTime w la n →
      ∃ M, (hostAt cfg p w la n j).rxMax = some M ∧ b ≤ M)
    (hok : d ∉ v.fails cfg.sender j Finset.univ fun d => pl.bound (2 * (a + 1)) d - lead)
    (hbad : ¬ (CountedMessage.request a).BadDraw cfg p b pl w la d J) :
    ∃ n epoch missing stats cs brought stamp,
      HandlesAt (adaptiveCodedSolution cfg p) w la n cfg.sender
        (.received j (.feedback epoch missing stats, cs) brought stamp) ∧ b ∈ missing
      ∧ pl.bound (2 * (a + 1)) d ≤ (adaptiveCodedSolution cfg p).eventTime w la n
      ∧ (adaptiveCodedSolution cfg p).eventTime w la n < pl.bound (2 * (a + 1) + 1) d := by
  have hD := hv.delay_nonneg (f := f) (i := cfg.sender) hJ false
  obtain ⟨n₀, G, hat₀, h0, h1, hG, hgr, hGt, hroom⟩ := hasks (a + 1) (Nat.le_add_left 1 a) ha
  have h1' : (adaptiveCodedSolution cfg p).eventTime w la n₀ < pl.bound (2 * (a + 1) + 1) d := by
    linarith
  obtain ⟨M, hM, hbM⟩ := hknow n₀ h0
  obtain ⟨s₀, hs₀, hd₀, hc₀⟩ := request_sent_of_asksAt hjs
    (asksAt_of_known hR hjs hat₀ hG hgr (by linarith) hroom hM hbM) (hnot n₀ h1')
  obtain ⟨l₀, hl₀⟩ := List.mem_iff_getElem?.1 hs₀
  have hsent : SentIn (adaptiveCodedSolution cfg p) w la j cfg.sender
      ((CountedMessage.request a).content p.fecK cfg.capBlock b) (pl.bound (2 * (a + 1)) d)
      (pl.bound (2 * (a + 1) + 1) d) n₀ l₀ := ⟨⟨s₀, hl₀, hd₀, hc₀⟩, h0, h1'⟩
  obtain ⟨n₁, l₁, s₁, hs₁, hd₁, ⟨epoch, missing, stats, hc₁, hb₁⟩, hn₁, h2, hdrop, hJ₁⟩ :=
    first_of_sentIn hsent hbad
  have ht₁ := CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la hn₁
  obtain ⟨hlost, hobs⟩ := not_lost_and_observed_le hR.shaped hv hreq (Finset.mem_univ false) hok
    (t := (adaptiveCodedSolution cfg p).eventTime w la n₁) (by linarith) (by linarith) hdrop hJ₁
  obtain ⟨n₂, cs, fr, stamp, hn₂, hat₂, ht₂⟩ := handled_of_not_lost hR hs₁ hd₁ hlost
  rw [hc₁] at hat₂
  have h3 : (adaptiveCodedSolution cfg p).eventTime w la n₂
      ≤ (adaptiveCodedSolution cfg p).eventTime w la n₁ + v.delay f cfg.sender j J false :=
    ht₂.trans_le hobs
  exact ⟨n₂, epoch, missing, stats, cs, fr, stamp, hat₂, hb₁,
    h2.trans (CodedSolution.eventTime_mono _ w la hn₂.le), by linarith⟩

/-- **The symbol before every later attempt, its request or its retransmission may be lost or late**
when the block is missed. -/
theorem round_of_missed (hR : RunOfDraw f cfg p w la d) (hms : m.sender = cfg.sender)
    (hj : j ∈ cfg.remotes) (hbr : w.source.brings b ≠ []) {lead σ₀ σ ε δ : ℝ}
    (hlater : LaterBlocksReady f cfg p b pl lead σ₀ w la d) (hasks : CanAsk f cfg p b pl ε w la d)
    (hanswers : CanAnswer f cfg p b pl w la d) (hv : v.Valid f cfg.sender j) (hJ : 0 ≤ J)
    (hσ₀ : 0 ≤ σ₀) (hσ : σ₀ + v.limit (.host true) < σ)
    (hlead : σ + v.delay f cfg.sender j J true ≤ lead)
    (hreq : v.Fits f cfg.sender j J (lead + ε) false)
    (hret : v.Fits f cfg.sender j J (lead + δ) true) (hδ : ε + v.delay f cfg.sender j J false ≤ δ)
    (hδ0 : 0 ≤ δ) (hdead : pl.bound (2 * pl.attempts - 1) d + v.delay f cfg.sender j J true ≤ tDead)
    (hmiss : ¬ (Finset.Ico (b * cfg.capBlock) ((b + 1) * cfg.capBlock) : Set ℕ)
      ⊆ heldAt (adaptiveCodedSolution cfg p) w la j tDead) {a : ℕ} (ha : a + 1 < pl.attempts)
    (hwin : pl.bound (2 * (a + 1) + 1) d = pl.bound (2 * (a + 1)) d + δ)
    (hpn : pn.bound (2 * (a + 1)) d = pl.bound (2 * (a + 1)) d - lead
      ∧ pn.bound (2 * (a + 1) + 1) d = pl.bound (2 * (a + 1)) d - lead + σ) :
    (d ∈ v.fails cfg.sender j Finset.univ fun d => pl.bound (2 * (a + 1)) d - lead)
      ∨ LaterSymbolBad cfg p b pn w la d J a
      ∨ (CountedMessage.request a).BadDraw cfg p b pl w la d J
      ∨ (CountedMessage.retransmission a).BadDraw cfg p b pl w la d J := by
  by_contra hall
  simp only [not_or] at hall
  obtain ⟨hok, hbad₀, hbad₁, hbad₂⟩ := hall
  have hjs : j ≠ cfg.sender := of_decide_eq_true (List.mem_filter.1 hj).2
  have hD := hv.delay_nonneg (f := f) (i := cfg.sender) hJ true
  have hlim := hv.limit_nonneg (.host true)
  have hlast := pl.bound_mono d (show 2 * (a + 1) + 1 ≤ 2 * pl.attempts - 1 by omega)
  have hnot : ∀ n, (adaptiveCodedSolution cfg p).eventTime w la n < pl.bound (2 * (a + 1) + 1) d →
      ¬ Finset.Ico (b * cfg.capBlock) ((b + 1) * cfg.capBlock)
        ⊆ ((adaptiveCodedSolution cfg p).states w la n).held j := fun n hn hsub =>
    hmiss (subset_heldAt (by linarith) (hsub.trans
      (codedSolution_held_mono (adaptiveCodedSolution cfg p) w la j (Nat.le_succ n))))
  have hknow : ∀ n, pl.bound (2 * (a + 1)) d ≤ (adaptiveCodedSolution cfg p).eventTime w la n →
      (∃ M, (hostAt cfg p w la n j).rxMax = some M ∧ b ≤ M)
        ∧ b < ((adaptiveCodedSolution cfg p).states w la n).handedNext := fun n hn =>
    known_of_laterBlocks hR hms hj hlater (hret.mono (by linarith)) hσ hlead ha hpn hv hok hbad₀ hn
  -- the sender answers
  obtain ⟨n₂, epoch, missing, stats, cs, brought, stamp, hat, hb₁, hfrom, hin⟩ :=
    request_handled hR hjs (by linarith) hasks hv hJ hreq hδ ha hwin hnot
      (fun n hn => (hknow n hn).1) hok hbad₁
  obtain ⟨hlim', hans⟩ := hanswers (a + 1) (Nat.le_add_left 1 a) ha
  obtain ⟨e, he, heb⟩ := mem_cache hR.sender (hknow n₂ hfrom).2
    (handedNext_le_of_lt hR (hin.trans_le hlim')) hbr
  obtain ⟨hfresh, hcap, hpaced, hroom, hcool⟩ :=
    hans n₂ epoch missing stats _ _ _ hat hb₁ hfrom hin e he heb
  have hsent₃ : ∃ n₃ l₃, n₃ ≤ n₂ ∧ SentIn (adaptiveCodedSolution cfg p) w la cfg.sender j
      ((CountedMessage.retransmission a).content p.fecK cfg.capBlock b) (pl.bound (2 * (a + 1)) d)
      (pl.bound (2 * (a + 1) + 1) d) n₃ l₃ := by
    rcases hcool with hnc | ⟨n', hn', hlo', msg', hsend'⟩
    · obtain ⟨rmsg, hrmsg⟩ := retransmission_sent (cfg := cfg) (p := p) (epoch := epoch)
        (stats := stats) (brought := brought.sort (· ≤ ·)) (stamp := stamp) hb₁
        ⟨e, he, heb, hfresh⟩ hnc hpaced hcap hroom
      obtain ⟨l₃, hl₃⟩ := List.mem_iff_getElem?.1 (mem_sendsAt_of_mem_sends hat hrmsg)
      exact ⟨n₂, l₃, le_rfl, ⟨_, hl₃, rfl, rfl⟩, hfrom, hin⟩
    · obtain ⟨l₃, hl₃⟩ := List.mem_iff_getElem?.1 hsend'
      have hlt' : (adaptiveCodedSolution cfg p).eventTime w la n'
          < pl.bound (2 * (a + 1) + 1) d :=
        (CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la hn'.le).trans_lt hin
      exact ⟨n', l₃, hn'.le, ⟨_, hl₃, rfl, rfl⟩, hlo', hlt'⟩
  obtain ⟨n₃, l₃, hn₃, hsent₃'⟩ := hsent₃
  obtain ⟨n₄, l₄, s₄, hs₄, hd₄, hc₄, hn₄, h4, hdrop, hJ₄⟩ := first_of_sentIn hsent₃' hbad₂
  have ht₄ := (CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la
    (hn₄.trans hn₃)).trans_lt hin
  rw [hwin] at ht₄
  obtain ⟨hlost, hobs⟩ := not_lost_and_observed_le hR.shaped hv hret (Finset.mem_univ true) hok
    (t := (adaptiveCodedSolution cfg p).eventTime w la n₄) (by linarith) (by linarith) hdrop hJ₄
  obtain ⟨n', q, msg, he, hq, ht', hdest, hcont⟩ :=
    symbol_arrives hR.sender hR.first hR.deliver hR.passes hs₄ hd₄ hc₄ hlost
  refine hmiss (held_of_own_symbol he hq hdest hcont (ht'.trans_le ?_))
  have h5 : d.observed f cfg.sender j ((adaptiveCodedSolution cfg p).eventTime w la n₄)
      (numberAt (adaptiveCodedSolution cfg p) w la cfg.sender j n₄ l₄)
      ≤ (adaptiveCodedSolution cfg p).eventTime w la n₄ + v.delay f cfg.sender j J true := hobs
  linarith

end Missed

/-! ## The probability that a block is missed -/

section MainBound

open scoped Unisono.Spec.StreamingWorld.RunMeasurable

variable {H : Type} {R : ℕ} [DecidableEq H] {m : Told H R} {f : Member m}

omit [DecidableEq H] in
/-- **The probability of a bad draw** is at most the drop probability of the link plus a bound `ρ`
of the probability of a jitter above `J`. -/
theorem drawLaw_badDraws_le (f : Member m) (ℓ : H × H) {J ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : f.pktJitterLaw ℓ.1 ℓ.2 (Set.Ioi J) ≤ ENNReal.ofReal ρ) :
    drawLaw f ℓ (badDraws J) ≤ ENNReal.ofReal (f.lossProbability ℓ.1 ℓ.2 + ρ) := by
  have _ := dropLaw_prob (f.lossProbability_nonneg ℓ.1 ℓ.2) (f.lossProbability_lt_one ℓ.1 ℓ.2).le
  have hsub : badDraws J ⊆ {z | z.2 = true} ∪ Set.Ioi J ×ˢ Set.univ := by
    rintro z (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨h, trivial⟩
  have hlate : drawLaw f ℓ (Set.Ioi J ×ˢ Set.univ) ≤ ENNReal.ofReal ρ := by
    rw [drawLaw, Measure.prod_prod, measure_univ, mul_one]
    exact hρ
  rw [ENNReal.ofReal_add (f.lossProbability_nonneg _ _) hρ0, ← drawLaw_dropped f ℓ]
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl hlate))

/-- **A first message of a kind with a bad draw, as read from the draw** (`FirstBad.mem_sentIn`):
the message that the run chooses by the rule is sent and has a bad draw. -/
theorem FirstBad.mem_sentIn [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    {cfg : ToldConfig H R ℝ} {p : ProtocolParams ℝ} {w : World H R} {la : ℕ+} {d : Draw H R}
    (hR : RunOfDraw f cfg p w la d)
    (hσ : CodedMeasurableSolution (adaptiveCodedSolution cfg p)) {r : SendRule H R (Msg H R ℝ)}
    (hr : r.Decided) {t₀ t₁ : Time} (h₀ : r.start d = (w.clock r.host).read t₀)
    (h₁ : r.stop d = (w.clock r.host).read t₁) {J : ℝ}
    (hx : FirstBad cfg p w la d J r.host r.dest r.content t₀ t₁) :
    d ∈ (r.message hσ m f la hr).sentIn Set.univ (badDraws J) := by
  obtain ⟨n, l, hfst, hz⟩ := hx
  refine ⟨toLex (n, l), Set.mem_univ _, (r.mem_isAt_iff hσ hR.states hr h₀ h₁ n l).2 hfst, ?_⟩
  change drawOf (r.host, r.dest) (sentBefore (adaptiveCodedSolution cfg p) m f la (toLex (n, l)) d
    (r.host, r.dest)) d ∈ badDraws J
  rw [sentBefore_eq_numberAt hR.states n l r.host r.dest]
  exact hz

/-- The reading of a clock at a boundary of a plan. -/
theorem boundary_read {cfg : ToldConfig H R ℝ} {p : ProtocolParams ℝ} {w : World H R} {la : ℕ+}
    {d : Draw H R} {j : H} {pl : AttemptPlan H R cfg.sender j} (hR : RunOfDraw f cfg p w la d)
    {φ : ℕ → ((p : scheduleParts (R := R) cfg.sender j) → p.1.Val) → Time}
    (hφe : ∀ k, pl.bound k d = φ k (scheduleOf cfg.sender j d)) (h : H) (k : ℕ) :
    boundaryReading f φ h k d = (w.clock h).read (pl.bound k d) := by
  rw [boundaryReading_eq hR.regular (fun a a' haa => by
    simp only [← hφe]
    exact pl.bound_mono d haa), ← hφe, hR.clock]

/-! ### The messages of the attempts, with the symbols before the rounds -/

/-- **The rule by which the run chooses the symbol before round `a + 1`**: the first symbol of a
later group in its window. -/
def laterSymbolRule (f : Member m) {i j : H}
    (φ : ℕ → ((p : scheduleParts (R := R) i j) → p.1.Val) → Time) (k : ℕ+) (bs b a : ℕ) :
    SendRule H R (Msg H R ℝ) where
  host := i
  dest := j
  content := laterSymbols k bs b
  start := boundaryReading f φ i (2 * (a + 1))
  stop := boundaryReading f φ i (2 * (a + 1) + 1)

/-- The rules of the messages that count (`Sum.inl`) and of the symbols before the rounds
(`Sum.inr`), for boundaries `φ` of the attempts and `φ'` of the symbols before the rounds. -/
def messageRule (f : Member m) {i j : H}
    (φ φ' : ℕ → ((p : scheduleParts (R := R) i j) → p.1.Val) → Time) (k : ℕ+) (bs b K : ℕ) :
    CountedMessage ⊕ ℕ → SendRule H R (Msg H R ℝ) :=
  Sum.elim (fun y => y.rule f φ k bs b K) (laterSymbolRule f φ' k bs b)

omit [DecidableEq H] in
/-- The rules can be decided along the run. -/
theorem decided_messageRule [MeasurableSpace H] (f : Member m) {i j : H}
    {φ φ' : ℕ → ((p : scheduleParts (R := R) i j) → p.1.Val) → Time} (hφ : ∀ k, Measurable (φ k))
    (hφ' : ∀ k, Measurable (φ' k)) (k : ℕ+) (bs b K : ℕ) (y : CountedMessage ⊕ ℕ) :
    (messageRule f φ φ' k bs b K y).Decided := by
  cases y with
  | inl y => exact CountedMessage.decided_rule f hφ k bs b K y
  | inr a =>
    refine ⟨?_, measurable_boundaryReading f hφ' _ _, measurable_boundaryReading f hφ' _ _,
      boundaryReading_maskDraw f φ' _ _, boundaryReading_maskDraw f φ' _ _⟩
    exact measurable_snd (MeasurableSet.of_discrete
      (s := {s : CodedSend | ∃ g idx, b / (k : ℕ) < g ∧ s = .fec (fecGroup k bs g) idx}))

/-- Different rules choose different messages of the run. -/
theorem disjoint_messageRule [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    (f : Member m) {i j : H} (hij : i ≠ j)
    {φ φ' : ℕ → ((p : scheduleParts (R := R) i j) → p.1.Val) → Time} (hφ : ∀ k, Measurable (φ k))
    (hφ' : ∀ k, Measurable (φ' k)) (k : ℕ+) (bs b K : ℕ) {σ : CodedSolution H R (Msg H R ℝ)}
    (hσ : CodedMeasurableSolution σ) (la : ℕ+) {x y : CountedMessage ⊕ ℕ} (hxy : x ≠ y)
    (t : ℕ ×ₗ ℕ) :
    Disjoint (((messageRule f φ φ' k bs b K x).message hσ m f la
        (decided_messageRule f hφ hφ' k bs b K x)).isAt t)
      (((messageRule f φ φ' k bs b K y).message hσ m f la
        (decided_messageRule f hφ hφ' k bs b K y)).isAt t) := by
  have hlater : ∀ idx : ℕ, Disjoint {x : Msg H R ℝ × CodedSend | x.2 = .fec (fecGroup k bs (b / k))
      idx} (laterSymbols k bs b) := fun idx => Set.disjoint_left.2 fun x hx ⟨g, idx', hg, hx'⟩ => by
    rw [fecGroup_injective k bs (CodedSend.fec.inj (hx.symm.trans hx')).1] at hg
    exact lt_irrefl _ hg
  have hcross : ∀ (y : CountedMessage) (a : ℕ), Disjoint (((messageRule f φ φ' k bs b K
      (.inl y)).message hσ m f la (decided_messageRule f hφ hφ' k bs b K (.inl y))).isAt t)
      (((messageRule f φ φ' k bs b K (.inr a)).message hσ m f la
        (decided_messageRule f hφ hφ' k bs b K (.inr a))).isAt t) := fun y a => by
    refine SendRule.disjoint_message hσ _ _ ?_ t
    cases y with
    | symbol idx => exact Or.inr (Or.inr (Or.inl (hlater idx)))
    | request a' => exact Or.inl hij.symm
    | retransmission a' => exact Or.inr (Or.inr (Or.inl (hlater _)))
  rcases x with x | a <;> rcases y with y | a'
  · exact CountedMessage.disjoint_rule f hij hφ k bs b K hσ la (fun h => hxy (congrArg _ h)) t
  · exact hcross x a'
  · exact (hcross y a).symm
  · refine SendRule.disjoint_message hσ _ _ ?_ t
    refine Or.inr (Or.inr (Or.inr ⟨rfl, ?_⟩))
    have hmono : ∀ d : Draw H R, Monotone fun k' => boundaryReading f φ' i k' d :=
      fun d => fifoMax_mono _
    rcases lt_or_gt_of_ne (fun h : a = a' => hxy (congrArg _ h)) with h | h
    · exact Or.inl fun d => hmono d (show 2 * (a + 1) + 1 ≤ 2 * (a' + 1) by omega)
    · exact Or.inr fun d => hmono d (show 2 * (a' + 1) + 1 ≤ 2 * (a + 1) by omega)

/-- The messages of attempt `a`, for the own symbol `own` of the block: the own symbol, or the
symbol before the round, the request and the retransmission. -/
def roundMessages (own : ℕ) : ℕ → Finset (CountedMessage ⊕ ℕ)
  | 0 => (CountedMessage.attempt own 0).disjSum ∅
  | a + 1 => (CountedMessage.attempt own (a + 1)).disjSum {a}

/-- The messages of different attempts are different. -/
theorem disjoint_roundMessages (own : ℕ) {a a' : ℕ} (hne : a ≠ a') :
    Disjoint (roundMessages own a) (roundMessages own a') := by
  refine Finset.disjoint_left.2 fun y hy hy' => ?_
  rcases y with y | x
  · have h : ∀ a, Sum.inl y ∈ roundMessages own a → y ∈ CountedMessage.attempt own a := fun a => by
      cases a <;> exact Finset.inl_mem_disjSum.1
    exact Finset.disjoint_left.1 (CountedMessage.disjoint_attempt own hne) (h a hy) (h a' hy')
  · have h : ∀ a, Sum.inr x ∈ roundMessages own a → a = x + 1 := fun a hx => by
      cases a with
      | zero => exact absurd (Finset.inr_mem_disjSum.1 hx) (Finset.notMem_empty _)
      | succ a => rw [Finset.mem_singleton.1 (Finset.inr_mem_disjSum.1 hx)]
    exact hne ((h a hy).trans (h a' hy').symm)

/-- The messages of an attempt are not other symbols of the group. -/
theorem disjoint_roundMessages_others (N own a : ℕ) :
    Disjoint (roundMessages own a) ((CountedMessage.others N own).disjSum ∅) := by
  refine Finset.disjoint_left.2 fun y hy hy' => ?_
  rcases y with y | x
  · have h : y ∈ CountedMessage.attempt own a := by
      cases a <;> exact Finset.inl_mem_disjSum.1 hy
    exact Finset.disjoint_left.1 (CountedMessage.disjoint_attempt_others N own a) h
      (Finset.inl_mem_disjSum.1 hy')
  · exact absurd (Finset.inr_mem_disjSum.1 hy') (Finset.notMem_empty _)

/-- **Admissible windows for the attempts of a plan** (`AttemptWindows`): the windows `v₀` hold the
message times of a first transmission, sent when the wait of the sender's host is over; the windows
`v₁`, which start `lead` before a round, those of the symbol before the round, of requests that are
sent less than `ε`, and of retransmissions that are sent less than `δ` after the start of the round,
for jitters of the messages of at most `J`. The symbol before the round is ready at most `σ₀` after
the start of the windows, sent less than `σ` after it, and handled before the round; a request is
handled within `δ`; and `ρ` bounds the probabilities of jitters above `J` on the two links. -/
structure AttemptWindows (f : Member m) (i j : H) (v₀ v₁ : DelayWindows) (J lead σ₀ σ ε δ : ℝ)
    (ρ : Bool → ℝ) : Prop where
  valid₀ : v₀.Valid f i j
  valid₁ : v₁.Valid f i j
  jitter_nonneg : 0 ≤ J
  ready_nonneg : 0 ≤ σ₀
  soon_nonneg : 0 ≤ ε
  first : v₀.Fits f i j J (v₀.limit (.host true)) true
  handed : σ₀ + v₁.limit (.host true) < σ
  known : σ + v₁.delay f i j J true ≤ lead
  request : v₁.Fits f i j J (lead + ε) false
  retransmission : v₁.Fits f i j J (lead + δ) true
  answer : ε + v₁.delay f i j J false ≤ δ
  tail_nonneg : ∀ s, 0 ≤ ρ s
  tail_le : ∀ s, f.pktJitterLaw (sideHost i j s) (sideHost i j !s) (Set.Ioi J)
    ≤ ENNReal.ofReal (ρ s)

/-- **The times of a plan in a draw** (`PlanTimes`): the windows of the later attempts have length
`δ`, and those of `pn` start `lead` before and have length `σ`; messages that are sent at the end of
the first window, or of the last one, with the delays of `v₀`, or of `v₁`, are handled by `tDead`;
and the windows of a process `x` in attempts `s` apart are at least `gap₀ s x` apart, if the first
one is the first transmission, or `gap₁ s x`, where these are nonnegative. -/
structure PlanTimes {i j : H} (pl pn : AttemptPlan H R i j) (f : Member m) (v₀ v₁ : DelayWindows)
    (J lead σ δ : ℝ) (gap₀ gap₁ : ℕ → DelayProc → ℝ) (d : Draw H R) (tDead : Time) : Prop where
  window : ∀ a, 1 ≤ a → a < pl.attempts → pl.bound (2 * a + 1) d = pl.bound (2 * a) d + δ
  before : ∀ a, 1 ≤ a → a < pl.attempts → pn.bound (2 * a) d = pl.bound (2 * a) d - lead
    ∧ pn.bound (2 * a + 1) d = pl.bound (2 * a) d - lead + σ
  first : pl.bound 1 d + v₀.delay f i j J true ≤ tDead
  last : pl.bound (2 * pl.attempts - 1) d + v₁.delay f i j J true ≤ tDead
  spaced_first : ∀ s, 1 ≤ s → s < pl.attempts → ∀ x, 0 ≤ gap₀ s x →
    pl.bound 1 d + v₀.length x + gap₀ s x ≤ pl.bound (2 * s) d - lead
  spaced : ∀ a s, 1 ≤ a → 1 ≤ s → a + s < pl.attempts → ∀ x, 0 ≤ gap₁ s x →
    pl.bound (2 * a) d + v₁.length x + gap₁ s x ≤ pl.bound (2 * (a + s)) d

/-- The probability that a message of an attempt has a bad draw: the first transmission, or the
symbol before a later attempt, its request or its retransmission, with bounds `ρ` of the tails of
the jitters. -/
def attemptDraw (f : Member m) (i j : H) (ρ : Bool → ℝ) (a : ℕ) : ℝ :=
  if a = 0 then f.lossProbability i j + ρ true
  else 2 * (f.lossProbability i j + ρ true) + (f.lossProbability j i + ρ false)

/-- The probability that a message that counts (`Sum.inl`), or the symbol before a round
(`Sum.inr`), has a bad draw. -/
def messageDraw (f : Member m) (i j : H) (ρ : Bool → ℝ) : CountedMessage ⊕ ℕ → ℝ≥0∞ :=
  Sum.elim (fun y => ENNReal.ofReal (f.lossProbability (y.host i j) (y.dest i j) + ρ y.side))
    fun _ => ENNReal.ofReal (f.lossProbability i j + ρ true)

/-- **The bound of the probability that attempts `a` and `a + s` may be lost or late**
(`attemptLoss`): the first transmission, with the limits and windows `v₀` on the link, and rounds of
a request and a retransmission, with those of `v₁` on both links; for `s = 0`, that attempt `a`
may. -/
def attemptLoss {i j : H} (e : DelayEpisodes m f i j) (E : ℝ → ℝ) (v₀ v₁ : DelayWindows)
    (gap₀ gap₁ : ℕ → DelayProc → ℝ) (a s : ℕ) : ℝ :=
  if s = 0 then if a = 0 then v₀.failBound e E {true} else v₁.failBound e E Finset.univ
  else if a = 0 then v₀.pairBound e E {true} v₁ Finset.univ (gap₀ s)
  else v₁.pairBound e E Finset.univ v₁ Finset.univ (gap₁ s)

omit [DecidableEq H] in
/-- The probabilities of the bad draws of the messages of an attempt sum to at most that of the
attempt. -/
theorem sum_messageDraw_le (f : Member m) (i j : H) {ρ : Bool → ℝ} (hρ : ∀ s, 0 ≤ ρ s)
    (own a : ℕ) : ∑ y ∈ roundMessages own a, messageDraw f i j ρ y
      ≤ ENNReal.ofReal (attemptDraw f i j ρ a) := by
  have h₁ := add_nonneg (f.lossProbability_nonneg i j) (hρ true)
  have h₂ := add_nonneg (f.lossProbability_nonneg j i) (hρ false)
  cases a with
  | zero =>
    rw [roundMessages, Finset.sum_disjSum, Finset.sum_empty, add_zero, CountedMessage.attempt,
      Finset.sum_singleton]
    exact le_rfl
  | succ a =>
    rw [roundMessages, Finset.sum_disjSum, Finset.sum_singleton, CountedMessage.attempt,
      Finset.sum_pair (a := CountedMessage.request a) (b := .retransmission a) fun h => by cases h]
    simp only [messageDraw, Sum.elim_inl, Sum.elim_inr, attemptDraw, Nat.succ_ne_zero, ↓reduceIte]
    change ENNReal.ofReal (f.lossProbability j i + ρ false)
      + ENNReal.ofReal (f.lossProbability i j + ρ true)
      + ENNReal.ofReal (f.lossProbability i j + ρ true) ≤ _
    rw [← ENNReal.ofReal_add h₂ h₁, ← ENNReal.ofReal_add (add_nonneg h₂ h₁) h₁]
    exact ENNReal.ofReal_le_ofReal (by linarith)

omit [DecidableEq H] in
/-- The probability of a bad draw of an attempt is nonnegative. -/
theorem attemptDraw_nonneg (f : Member m) (i j : H) {ρ : Bool → ℝ} (hρ : ∀ s, 0 ≤ ρ s) (a : ℕ) :
    0 ≤ attemptDraw f i j ρ a := by
  have h₁ := add_nonneg (f.lossProbability_nonneg i j) (hρ true)
  have h₂ := add_nonneg (f.lossProbability_nonneg j i) (hρ false)
  unfold attemptDraw
  split_ifs <;> linarith

omit [DecidableEq H] in
/-- `attemptLoss` is nonnegative. -/
theorem attemptLoss_nonneg {i j : H} (e : DelayEpisodes m f i j) {E : ℝ → ℝ}
    (hE : ∀ x, 0 ≤ x → Real.exp (-x) ≤ E x) {v₀ v₁ : DelayWindows} (hv₀ : v₀.Valid f i j)
    (hv₁ : v₁.Valid f i j) (gap₀ gap₁ : ℕ → DelayProc → ℝ) (a s : ℕ) :
    0 ≤ attemptLoss e E v₀ v₁ gap₀ gap₁ a s := by
  unfold attemptLoss
  split_ifs
  exacts [hv₀.failBound_nonneg e hE _, hv₁.failBound_nonneg e hE _,
    hv₀.pairBound_nonneg e hE hv₁ _ _ _, hv₁.pairBound_nonneg e hE hv₁ _ _ _]

omit [DecidableEq H] in
/-- The time at which a handover is ready does not depend on the network. -/
theorem onBase_readyAtM (f : Member m) (b : ℕ) : OnBase (readyAtM f b) :=
  ⟨Finset.measurable_range_sup'' fun b' _ => (measurable_captureAtM f _).add
    ((measurable_pi_apply b').comp ((measurable_pi_apply none).comp measurable_draw_deviceJitter)),
    fun _ => rfl⟩

omit [DecidableEq H] in
/-- A shifted time does not depend on the network if the time does not. -/
theorem OnBase.add_const {t : Draw H R → Time} (ht : OnBase t) (a : ℝ) :
    OnBase fun d => t d + a :=
  ⟨ht.1.add_const a, fun d => congrArg (· + a) (ht.2 d)⟩

/-- **An attempt of a plan may be lost or late**: the first transmission of block `b`, or a round
with the symbol before it. -/
def attemptFails {i j : H} (f : Member m) (b : ℕ) (pl : AttemptPlan H R i j) (lead : ℝ)
    (v₀ v₁ : DelayWindows) : ℕ → Set (Draw H R)
  | 0 => v₀.fails i j {true} (readyAtM f b)
  | a + 1 => v₁.fails i j Finset.univ fun d => pl.bound (2 * (a + 1)) d - lead

/-- The draws in which the windows of the attempts of a plan are as far apart as planned. -/
def spacedDraws {i j : H} (f : Member m) (b : ℕ) (pl : AttemptPlan H R i j) (lead : ℝ)
    (v₀ v₁ : DelayWindows) (gap₀ gap₁ : ℕ → DelayProc → ℝ) : Set (Draw H R) :=
  {d | (∀ s, 1 ≤ s → s < pl.attempts → ∀ x, 0 ≤ gap₀ s x →
      readyAtM f b d + v₀.length x + gap₀ s x ≤ pl.bound (2 * s) d - lead)
    ∧ ∀ a s, 1 ≤ a → 1 ≤ s → a + s < pl.attempts → ∀ x, 0 ≤ gap₁ s x →
      pl.bound (2 * a) d - lead + v₁.length x + gap₁ s x ≤ pl.bound (2 * (a + s)) d - lead}

omit [DecidableEq H] in
/-- A time that does not depend on the network does not depend on the jitters and drops. -/
theorem OnBase.maskDraw [DecidableEq H] {t : Draw H R → Time} (ht : OnBase t) (c : H × H → ℕ)
    (d : Draw H R) :
    t (Adaptive.maskDraw c d) = t d := by
  rw [← ht.2 (Adaptive.maskDraw c d), ← ht.2 d]
  rfl

/-- The distances of the windows do not depend on the jitters and drops of the messages. -/
theorem maskInvariant_spacedDraws {i j : H} (b : ℕ) {pl : AttemptPlan H R i j}
    (hbase : ∀ k, OnBase (pl.bound k)) (lead : ℝ) (v₀ v₁ : DelayWindows)
    (gap₀ gap₁ : ℕ → DelayProc → ℝ) :
    MaskInvariant (spacedDraws f b pl lead v₀ v₁ gap₀ gap₁) := by
  refine ⟨?_, fun c d => by
    simp only [spacedDraws, Set.mem_ofPred_eq, (onBase_readyAtM f b).maskDraw, (hbase _).maskDraw]⟩
  have hset : spacedDraws f b pl lead v₀ v₁ gap₀ gap₁ = (⋂ s : ℕ, ⋂ (_ : 1 ≤ s),
        ⋂ (_ : s < pl.attempts), ⋂ x : DelayProc, ⋂ (_ : 0 ≤ gap₀ s x),
          {d | readyAtM f b d + v₀.length x + gap₀ s x ≤ pl.bound (2 * s) d - lead})
      ∩ ⋂ a : ℕ, ⋂ s : ℕ, ⋂ (_ : 1 ≤ a), ⋂ (_ : 1 ≤ s), ⋂ (_ : a + s < pl.attempts),
        ⋂ x : DelayProc, ⋂ (_ : 0 ≤ gap₁ s x),
          {d | pl.bound (2 * a) d - lead + v₁.length x + gap₁ s x
            ≤ pl.bound (2 * (a + s)) d - lead} := by
    ext d
    simp only [spacedDraws, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff]
  rw [hset]
  exact (MeasurableSet.iInter fun s => .iInter fun _ => .iInter fun _ => .iInter fun x =>
    .iInter fun _ => measurableSet_le (((onBase_readyAtM f b).1.add_const _).add_const _)
      ((hbase _).1.sub_const _)).inter (.iInter fun a => .iInter fun s => .iInter fun _ =>
        .iInter fun _ => .iInter fun _ => .iInter fun x => .iInter fun _ =>
          measurableSet_le ((((hbase _).1.sub_const _).add_const _).add_const _)
            ((hbase _).1.sub_const _))

/-- That an attempt may be lost or late does not depend on the jitters and drops of the messages. -/
theorem maskInvariant_attemptFails {i j : H} (b : ℕ) {pl : AttemptPlan H R i j}
    (hbase : ∀ k, OnBase (pl.bound k)) (lead : ℝ) (v₀ v₁ : DelayWindows) (a : ℕ) :
    MaskInvariant (attemptFails f b pl lead v₀ v₁ a) := by
  cases a
  · exact maskInvariant_fails v₀ i j _ (onBase_readyAtM f b)
  · exact maskInvariant_fails v₁ i j _ ((hbase _).add_const (-lead))

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R}
  {world : Ω → World H R}

/-- **Two attempts of a plan may be lost or late with probability at most `attemptLoss`**, when
their windows are as far apart as planned. -/
theorem measure_two_attemptFails_le [Countable H] (hD : Prior m f P D) {i j : H} (hij : i ≠ j)
    (e : DelayEpisodes m f i j) {E : ℝ → ℝ} (hE : ∀ x, 0 ≤ x → Real.exp (-x) ≤ E x) (b : ℕ)
    {pl : AttemptPlan H R i j} (hbase : ∀ k, OnBase (pl.bound k)) (lead : ℝ) {v₀ v₁ : DelayWindows}
    (hv₀ : v₀.Valid f i j) (hv₁ : v₁.Valid f i j) (gap₀ gap₁ : ℕ → DelayProc → ℝ) {a s : ℕ}
    (has : a + s < pl.attempts) :
    P {ω | D ω ∈ (attemptFails f b pl lead v₀ v₁ a ∩ spacedDraws f b pl lead v₀ v₁ gap₀ gap₁)
        ∩ (attemptFails f b pl lead v₀ v₁ (a + s) ∩ spacedDraws f b pl lead v₀ v₁ gap₀ gap₁)}
      ≤ ENNReal.ofReal (attemptLoss e E v₀ v₁ gap₀ gap₁ a s) := by
  have hbase' : ∀ k, OnBase fun d => pl.bound k d - lead := fun k => (hbase k).add_const (-lead)
  unfold attemptLoss
  rcases s with _ | s
  · rw [ite_eq_left rfl]
    refine (measure_mono (t := {ω | D ω ∈ attemptFails f b pl lead v₀ v₁ a}) ?_).trans ?_
    · exact fun ω hω => hω.1.1
    · cases a
      · exact measure_fails_le hD hv₀ e hE hij _ (onBase_readyAtM f b)
      · exact measure_fails_le hD hv₁ e hE hij _ (hbase' _)
  · rw [ite_eq_right (Nat.succ_ne_zero s)]
    rcases a with _ | a
    · refine (measure_mono ?_).trans (measure_two_fails_le hD hv₀ e hE hij hv₁ (gap₀ (s + 1)) {true}
        Finset.univ (onBase_readyAtM f b) (hbase' (2 * (s + 1))))
      intro ω hω
      rw [zero_add] at hω has
      exact ⟨⟨hω.1.1, hω.2.1⟩, hω.1.2.1 (s + 1) (Nat.le_add_left 1 s) has⟩
    · refine (measure_mono ?_).trans (measure_two_fails_le hD hv₁ e hE hij hv₁ (gap₁ (s + 1))
        Finset.univ Finset.univ (hbase' (2 * (a + 1))) (hbase' (2 * (a + 1 + (s + 1)))))
      exact fun ω hω => ⟨⟨hω.1.1, hω.2.1⟩, hω.1.2.2 (a + 1) (s + 1) (Nat.le_add_left 1 a)
        (Nat.le_add_left 1 s) has⟩

/-- **A message that counts (`Sum.inl`), or the symbol before a round (`Sum.inr`), has a bad
draw.** -/
def MessageBad {cfg : ToldConfig H R ℝ} (p : ProtocolParams ℝ) {j : H} (b : ℕ)
    (pl pn : AttemptPlan H R cfg.sender j) (w : World H R) (la : ℕ+) (d : Draw H R) (J : ℝ) :
    CountedMessage ⊕ ℕ → Prop :=
  Sum.elim (fun y => y.BadDraw cfg p b pl w la d J) (LaterSymbolBad cfg p b pn w la d J)

/-- **What may be lost or late when a block is missed**, in a run in which the handovers, the
symbols before the rounds, the questions and the answers go as planned: every attempt, and as many
other symbols as there are parity symbols. -/
theorem attempts_of_missed {cfg : ToldConfig H R ℝ} {p : ProtocolParams ℝ} {w : World H R} {la : ℕ+}
    {d : Draw H R} {j : H} {b : ℕ} {pl pn : AttemptPlan H R cfg.sender j} {tDead : Time}
    (hR : RunOfDraw f cfg p w la d) (hms : m.sender = cfg.sender) (hj : j ∈ cfg.remotes)
    {v₀ v₁ : DelayWindows} {J lead σ₀ σ ε δ : ℝ} {ρ : Bool → ℝ}
    (hs : AttemptWindows f cfg.sender j v₀ v₁ J lead σ₀ σ ε δ ρ) {gap₀ gap₁ : ℕ → DelayProc → ℝ}
    (htimes : PlanTimes pl pn f v₀ v₁ J lead σ δ gap₀ gap₁ d tDead)
    (hkept : AttemptsKept f cfg p b pl v₀ v₁ lead σ₀ ε w la d)
    (hmiss : ¬ (Finset.Ico (b * cfg.capBlock) ((b + 1) * cfg.capBlock) : Set ℕ)
      ⊆ heldAt (adaptiveCodedSolution cfg p) w la j tDead) :
    d ∈ spacedDraws f b pl lead v₀ v₁ gap₀ gap₁
      ∧ (∀ a < pl.attempts, d ∈ attemptFails f b pl lead v₀ v₁ a
        ∨ ∃ y ∈ roundMessages (b % (p.fecK : ℕ)) a, MessageBad p b pl pn w la d J y)
      ∧ ∃ Z ⊆ (CountedMessage.others ((p.fecK : ℕ) + p.fecParities) (b % (p.fecK : ℕ))).disjSum ∅,
        Z.card = p.fecParities ∧ ∀ y ∈ Z, (∃ idx, y = .inl (.symbol idx)
          ∧ d ∈ v₁.fails cfg.sender j {true} (readyAtM f (symbolBlock p.fecK b idx)))
            ∨ MessageBad p b pl pn w la d J y := by
  have hD₁ := hs.valid₁.delay_nonneg (f := f) hs.jitter_nonneg true
  have hD₀ := hs.valid₁.delay_nonneg (f := f) hs.jitter_nonneg false
  have hlim := hs.valid₁.limit_nonneg (.host true)
  have hδ : 0 ≤ δ := by linarith [hs.answer, hs.soon_nonneg]
  have hlate : v₁.limit (.host true) ≤ lead + δ := by
    linarith [hs.handed, hs.known, hs.ready_nonneg]
  refine ⟨⟨fun s hs' hsK x hx => ?_, fun a s ha hs' has x hx => ?_⟩, fun a ha => ?_, ?_⟩
  · have h1 := htimes.spaced_first s hs' hsK x hx
    linarith [hkept.handover.own, hs.valid₀.limit_nonneg (.host true)]
  · linarith [htimes.spaced a s ha hs' has x hx]
  · rcases a with _ | a
    · exact (own_symbol_of_missed hR hms hj hkept.handover hs.valid₀ hs.first htimes.first
        hmiss).imp_right fun h =>
          ⟨_, Finset.inl_mem_disjSum.2 (Finset.mem_singleton_self _), h⟩
    · rcases round_of_missed hR hms hj
        (brings_ne_nil_of_canSend hR (hkept.handover.send b rfl)) hkept.later hkept.asks
        hkept.answers hs.valid₁
        hs.jitter_nonneg hs.ready_nonneg hs.handed hs.known hs.request hs.retransmission hs.answer
        hδ htimes.last hmiss ha
        (htimes.window (a + 1) (Nat.le_add_left 1 a) ha)
        (htimes.before (a + 1) (Nat.le_add_left 1 a) ha) with h | h | h | h
      · exact Or.inl h
      · exact Or.inr ⟨_, Finset.inr_mem_disjSum.2 (Finset.mem_singleton_self _), h⟩
      · exact Or.inr ⟨_, Finset.inl_mem_disjSum.2 (Finset.mem_insert_self _ _), h⟩
      · exact Or.inr ⟨_, Finset.inl_mem_disjSum.2
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), h⟩
  · obtain ⟨Z, hZ, hZc, hZf⟩ := symbols_of_missed hR hms hj hkept.handover hs.valid₁
      (hs.retransmission.mono hlate) htimes.last hmiss
    refine ⟨(Z.image CountedMessage.symbol).disjSum ∅,
      Finset.disjSum_mono (Finset.image_subset_image hZ) le_rfl, ?_, fun y hy => ?_⟩
    · rw [Finset.card_disjSum, Finset.card_empty, add_zero,
        Finset.card_image_of_injective _ fun a a' h => CountedMessage.symbol.inj h, hZc]
    · rcases y with y | x
      · obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.1 (Finset.inl_mem_disjSum.1 hy)
        exact (hZf idx hidx).imp_left fun h => ⟨idx, rfl, h⟩
      · exact absurd (Finset.inr_mem_disjSum.1 hy) (Finset.notMem_empty _)

/-- The symbol of another block of the group may be lost or late. -/
def otherFails {i j : H} (f : Member m) (k : ℕ+) (b : ℕ) (v₁ : DelayWindows) :
    CountedMessage ⊕ ℕ → Set (Draw H R)
  | .inl (.symbol idx) => v₁.fails i j {true} (readyAtM f (symbolBlock k b idx))
  | _ => ∅

/-- **All attempts and as many other symbols as there are parity symbols may be lost or late**, with
the messages that the run chooses by the rules, with probability at most `attemptsBoundBy`. -/
private theorem measure_attempts_le [Finite H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    {σs : CodedSolution H R (Msg H R ℝ)} (hσ : CodedMeasurableSolution σs) (la : ℕ+)
    (hD : Prior m f P D) {i j : H} (hij : i ≠ j) (k : ℕ+) (bs parities b : ℕ)
    (e : DelayEpisodes m f i j) {E : ℝ → ℝ} (hE : ∀ x, 0 ≤ x → Real.exp (-x) ≤ E x)
    {pl : AttemptPlan H R i j} (hbase : ∀ k, OnBase (pl.bound k))
    {φ φ' : ℕ → ((p : scheduleParts (R := R) i j) → p.1.Val) → Time} (hφ : ∀ k, Measurable (φ k))
    (hφ' : ∀ k, Measurable (φ' k)) {v₀ v₁ : DelayWindows} {J lead σ₀ σ ε δ : ℝ} {ρ : Bool → ℝ}
    (hs : AttemptWindows f i j v₀ v₁ J lead σ₀ σ ε δ ρ) (gap₀ gap₁ : ℕ → DelayProc → ℝ) :
    P {ω | (∀ a < pl.attempts, D ω ∈ attemptFails f b pl lead v₀ v₁ a
          ∩ spacedDraws f b pl lead v₀ v₁ gap₀ gap₁
        ∨ ∃ y ∈ roundMessages (b % (k : ℕ)) a, D ω ∈ ((messageRule f φ φ' k bs b pl.attempts
          y).message hσ m f la (decided_messageRule f hφ hφ' k bs b pl.attempts y)).sentIn Set.univ
            (badDraws J))
        ∧ ∃ Z ⊆ (CountedMessage.others ((k : ℕ) + parities) (b % (k : ℕ))).disjSum ∅,
          Z.card = parities ∧ ∀ y ∈ Z, D ω ∈ otherFails (i := i) (j := j) f k b v₁ y
            ∨ D ω ∈ ((messageRule f φ φ' k bs b pl.attempts y).message hσ m f la
              (decided_messageRule f hφ hφ' k bs b pl.attempts y)).sentIn Set.univ (badDraws J)}
      ≤ ENNReal.ofReal (attemptsBoundBy pl.attempts (k + parities - 1) parities
          (attemptDraw f i j ρ) (f.lossProbability i j + ρ true) (v₁.failBound e E {true})
          (attemptLoss e E v₀ v₁ gap₀ gap₁)) := by
  have _ : Countable (ℕ ×ₗ ℕ) := inferInstanceAs (Countable (ℕ × ℕ))
  have hO : ∀ y ∈ (CountedMessage.others ((k : ℕ) + parities) (b % (k : ℕ))).disjSum
      (∅ : Finset ℕ), ∃ idx, y = .inl (.symbol idx) := fun y hy => by
    rcases y with y | x
    · obtain ⟨idx, -, rfl⟩ := Finset.mem_image.1 (Finset.inl_mem_disjSum.1 hy)
      exact ⟨idx, rfl⟩
    · exact absurd (Finset.inr_mem_disjSum.1 hy) (Finset.notMem_empty _)
  have hTO : ∀ y, MaskInvariant (otherFails (i := i) (j := j) f k b v₁ y) := fun y => by
    rcases y with (idx | a | a) | x
    · exact maskInvariant_fails v₁ _ j {true} (onBase_readyAtM f _)
    all_goals exact ⟨.empty, fun _ _ => Iff.rfl⟩
  have hTA : ∀ a, MaskInvariant (attemptFails f b pl lead v₀ v₁ a
      ∩ spacedDraws f b pl lead v₀ v₁ gap₀ gap₁) := fun a => by
    have h₁ := maskInvariant_attemptFails (f := f) b hbase lead v₀ v₁ a
    have h₂ := maskInvariant_spacedDraws (f := f) b hbase lead v₀ v₁ gap₀ gap₁
    exact ⟨h₁.1.inter h₂.1, fun c d => and_congr (h₁.2 c d) (h₂.2 c d)⟩
  have hA : MeasurableSet (badDraws J) :=
    (measurable_snd (measurableSet_singleton true)).union (measurable_fst measurableSet_Ioi)
  have hpm : ∀ y : CountedMessage ⊕ ℕ, drawLaw f ((messageRule f φ φ' k bs b pl.attempts y).host,
      (messageRule f φ φ' k bs b pl.attempts y).dest) (badDraws J) ≤ messageDraw f i j ρ y := by
    rintro ((idx | a | a) | x)
    exacts [drawLaw_badDraws_le f _ (hs.tail_nonneg _) (hs.tail_le true),
      drawLaw_badDraws_le f _ (hs.tail_nonneg _) (hs.tail_le false),
      drawLaw_badDraws_le f _ (hs.tail_nonneg _) (hs.tail_le true),
      drawLaw_badDraws_le f _ (hs.tail_nonneg _) (hs.tail_le true)]
  have hmain := chosen_attempts_fail_by_le hD (fun t => knownAt_sentBefore σs m f la t)
    (fun t => measurable_sentBefore hσ t) sentBefore_mono
    (fun y => (messageRule f φ φ' k bs b pl.attempts y).message hσ m f la
      (decided_messageRule f hφ hφ' k bs b pl.attempts y))
    (fun y y' hyy t => disjoint_messageRule f hij hφ hφ' k bs b pl.attempts hσ la hyy t) hA
    (pm := messageDraw f i j ρ) hpm (K := pl.attempts) (r := parities)
    (M := roundMessages (b % (k : ℕ)))
    (O := (CountedMessage.others ((k : ℕ) + parities) (b % (k : ℕ))).disjSum ∅)
    (fun a _ a' _ hne => disjoint_roundMessages _ hne)
    (fun a _ => disjoint_roundMessages_others _ _ a) hTA hTO
    (p := attemptDraw f i j ρ) (attemptDraw_nonneg f i j hs.tail_nonneg)
    (pO := f.lossProbability i j + ρ true)
    (add_nonneg (f.lossProbability_nonneg _ _) (hs.tail_nonneg _))
    (fun a _ => sum_messageDraw_le f i j hs.tail_nonneg _ a)
    (fun y hy => by
      obtain ⟨idx, rfl⟩ := hO y hy
      exact le_rfl)
    (dO := v₁.failBound e E {true}) (hs.valid₁.failBound_nonneg e hE _)
    (d := attemptLoss e E v₀ v₁ gap₀ gap₁)
    (attemptLoss_nonneg e hE hs.valid₀ hs.valid₁ gap₀ gap₁)
    (fun a s has => measure_two_attemptFails_le hD hij e hE b hbase lead hs.valid₀ hs.valid₁ gap₀
      gap₁ has)
    (fun y hy => by
      obtain ⟨idx, rfl⟩ := hO y hy
      exact measure_fails_le hD hs.valid₁ e hE hij {true} (onBase_readyAtM f _))
  rwa [Finset.card_disjSum, Finset.card_empty, add_zero, CountedMessage.card_others
    ((Nat.mod_lt b k.pos).trans_le (Nat.le_add_right _ _))] at hmain

/-- The bound `streaming_algo_block_not_held_delay_le` for a remote host `j`. -/
private theorem block_not_held_delay_le_aux [Finite H] {cfg : ToldConfig H R ℝ}
    {p : ProtocolParams ℝ} (hms : m.sender = cfg.sender) (hD : Prior m f P D) {la : ℕ+}
    (hσ : ∀ [MeasurableSpace H] [DiscreteMeasurableSpace H],
      CodedMeasurableSolution (adaptiveCodedSolution cfg p))
    {j : H} (hjr : j ∈ cfg.remotes) (b : ℕ) (e : DelayEpisodes m f cfg.sender j) {E : ℝ → ℝ}
    (hE : ∀ x, 0 ≤ x → Real.exp (-x) ≤ E x) (pl pn : AttemptPlan H R cfg.sender j)
    (hbase : ∀ k, OnBase (pl.bound k)) {v₀ v₁ : DelayWindows} {J lead σ₀ σ ε δ : ℝ} {ρ : Bool → ℝ}
    (hs : AttemptWindows f cfg.sender j v₀ v₁ J lead σ₀ σ ε δ ρ) (gap₀ gap₁ : ℕ → DelayProc → ℝ)
    {tDead : Ω → Time}
    (hfacts : ∀ᵐ ω ∂P, RunOfDraw f cfg p (world ω) la (D ω)
      ∧ PlanTimes pl pn f v₀ v₁ J lead σ δ gap₀ gap₁ (D ω) (tDead ω)) :
    P {ω | ¬ (Finset.Ico (b * cfg.capBlock) ((b + 1) * cfg.capBlock) : Set ℕ)
        ⊆ heldAt (adaptiveCodedSolution cfg p) (world ω) la j (tDead ω)}
      ≤ ENNReal.ofReal (attemptsBoundBy pl.attempts (p.fecK + p.fecParities - 1) p.fecParities
          (attemptDraw f cfg.sender j ρ) (f.lossProbability cfg.sender j + ρ true)
          (v₁.failBound e E {true}) (attemptLoss e E v₀ v₁ gap₀ gap₁))
        + P {ω | ¬ AttemptsKept f cfg p b pl v₀ v₁ lead σ₀ ε (world ω) la (D ω)} := by
  let _ : MeasurableSpace H := ⊤
  have _ : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  have hij : cfg.sender ≠ j := Ne.symm (of_decide_eq_true (List.mem_filter.1 hjr).2)
  choose φ hφm hφe using pl.bound_schedule
  choose φ' hφm' hφe' using pn.bound_schedule
  have hmain := measure_attempts_le hσ la hD hij p.fecK cfg.capBlock p.fecParities b e hE hbase hφm
    hφm' hs gap₀ gap₁
  refine (measure_mono_ae ?_).trans ((measure_union_le
    {ω | ¬ AttemptsKept f cfg p b pl v₀ v₁ lead σ₀ ε (world ω) la (D ω)} _).trans
      ((add_le_add le_rfl hmain).trans_eq (add_comm _ _)))
  filter_upwards [hfacts] with ω ⟨hR, htimes⟩ hmiss
  by_cases hkept : AttemptsKept f cfg p b pl v₀ v₁ lead σ₀ ε (world ω) la (D ω)
  swap
  · exact Or.inl hkept
  have hsent : ∀ y, MessageBad p b pl pn (world ω) la (D ω) J y →
      D ω ∈ ((messageRule f φ φ' p.fecK cfg.capBlock b pl.attempts y).message hσ m f la
        (decided_messageRule f hφm hφm' p.fecK cfg.capBlock b pl.attempts y)).sentIn Set.univ
          (badDraws J) := fun y hy => by
    have h₁ := boundary_read hR fun k => hφe k (D ω) (hD.split_swap ω)
    have h₂ := boundary_read hR fun k => hφe' k (D ω) (hD.split_swap ω)
    rcases y with y | x
    · exact FirstBad.mem_sentIn hR hσ _ (h₁ _ _) (h₁ _ _) hy
    · exact FirstBad.mem_sentIn hR hσ _ (h₂ _ _) (h₂ _ _) hy
  obtain ⟨hsp, hall, Z, hZ, hZc, hZf⟩ := attempts_of_missed hR hms hjr hs htimes hkept hmiss
  refine Or.inr ⟨fun a ha => (hall a ha).imp (fun h => ⟨h, hsp⟩) fun ⟨y, hy, h⟩ =>
    ⟨y, hy, hsent y h⟩, Z, hZ, hZc, fun y hy => ?_⟩
  rcases hZf y hy with ⟨idx, rfl, h⟩ | h
  · exact Or.inl h
  · exact Or.inr (hsent y h)

/-- **A block is missed on the run of the adaptive algorithm, with the delays of the messages as
part of the attempts** (`streaming_algo_block_not_held_delay_le`). In a member `f` of the model, let
the worlds be built from draws of the prior, and let `adaptiveCodedSolutionOfTold` run in them. Let
`j = m.host r` be the host of a speaker other than the sender `i = m.sender`, and `pl` a plan of
attempts at block `b` whose boundaries do not depend on the network (`OnBase`), with admissible
windows (`AttemptWindows`) and, almost surely, with the times of `PlanTimes` for the deadline
`tDead`. The probability that `j` does not hold all frames of block `b` at `tDead` is at most the
sum of:

* `attemptsBoundBy` for the `pl.attempts` attempts and the group of `p.fecK` systematic and
  `p.fecParities` parity symbols: a message is dropped or has a jitter above `J` with probability at
  most that of a drop plus `ρ` (`attemptDraw`), and attempts are lost or late through episodes and
  shared jitters with probability at most `attemptLoss`. An attempt is the first transmission, or a
  round of a symbol of a later block, from which `j` learns that `b` exists, a request, and a
  retransmission;
* the probability that the algorithm does not do its part (`AttemptsKept`): that a handover comes
  late, is of a block that looks too old, or finds its lane full; that `j` has stopped asking or
  finds its lane full; or that the sender does not have the block, or finds its lane full.

No message has to arrive, in time or in a window, outside the first term. -/
theorem streaming_algo_block_not_held_delay_le [Fintype H] (hD : Prior m f P D)
    (hB : ∀ ω, Builds m f (D ω) (world ω)) (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    (lookahead : ℕ+) (c : Weights) (u : ℝ) {adaptTime : ℝ} (hadapt : 0 < adaptTime) (la : ℕ+)
    {r : Fin R} (hr : m.host r ≠ m.sender) (b : ℕ) (e : DelayEpisodes m f m.sender (m.host r))
    {E : ℝ → ℝ} (hE : ∀ x, 0 ≤ x → Real.exp (-x) ≤ E x)
    (pl pn : AttemptPlan H R m.sender (m.host r)) (hbase : ∀ k, OnBase (pl.bound k))
    {v₀ v₁ : DelayWindows} {J lead σ₀ σ ε δ : ℝ} {ρ : Bool → ℝ}
    (hs : AttemptWindows f m.sender (m.host r) v₀ v₁ J lead σ₀ σ ε δ ρ)
    (gap₀ gap₁ : ℕ → DelayProc → ℝ) (tDead : Ω → Time)
    (htimes : ∀ᵐ ω ∂P, PlanTimes pl pn f v₀ v₁ J lead σ δ gap₀ gap₁ (D ω) (tDead ω)) :
    P {ω | ¬ (Finset.Ico (b * m.devBlockSize none) ((b + 1) * m.devBlockSize none) : Set ℕ)
        ⊆ heldAt (adaptiveCodedSolutionOfTold m lookahead c u adaptTime) (world ω) la (m.host r)
          (tDead ω)}
      ≤ ENNReal.ofReal (attemptsBoundBy pl.attempts
          ((paramsOfTold m lookahead c u adaptTime).fecK
            + (paramsOfTold m lookahead c u adaptTime).fecParities - 1)
          (paramsOfTold m lookahead c u adaptTime).fecParities
          (attemptDraw f m.sender (m.host r) ρ) (f.lossProbability m.sender (m.host r) + ρ true)
          (v₁.failBound e E {true}) (attemptLoss e E v₀ v₁ gap₀ gap₁))
        + P {ω | ¬ AttemptsKept f (ToldConfig.ofTold m) (paramsOfTold m lookahead c u adaptTime) b
            pl v₀ v₁ lead σ₀ ε (world ω) la (D ω)} := by
  rw [← capBlock_ofTold m]
  refine block_not_held_delay_le_aux (cfg := ToldConfig.ofTold m)
    (p := paramsOfTold m lookahead c u adaptTime) rfl hD
    (fun {_ _} => adaptiveCodedSolutionOfTold_codedMeasurable m lookahead c u adaptTime)
    (host_mem_remotes hr) b e hE pl pn hbase hs gap₀ gap₁ ?_
  filter_upwards [ae_runOfDraw hD hB hex lookahead c u hadapt la, htimes] with ω h1 h2
  exact ⟨h1, h2⟩

end MainBound

/-! ## Attempts at the timer events of the receiver -/

section Ticks

variable {H : Type} {R : ℕ}

/-- The capture of a frame does not depend on the network. -/
theorem onBase_captureAtM {m : Told H R} (f : Member m) (n : ℕ) :
    OnBase fun d : Draw H R => d.captureAtM f n :=
  ⟨measurable_captureAtM f n, fun _ => rfl⟩

/-- The times of the multiples of `tick` on a clock do not depend on the network if the time after
which they are counted does not. -/
theorem onBase_multipleTime {m : Told H R} (f : Member m) (tick : ℝ) (h : H)
    {t₀ : Draw H R → Time} (ht : OnBase t₀) (a : ℕ) : OnBase (multipleTime f tick h t₀ a) := by
  have hg : Measurable fun x : ℝ => ((⌊x / tick⌋ + (a : ℤ) : ℤ) : ℝ) * tick :=
    ((Measurable.of_discrete (f := fun k : ℤ => ((k + (a : ℤ) : ℤ) : ℝ))).comp
      (Int.measurable_floor.comp (measurable_id.div_const tick))).mul_const tick
  refine ⟨measurable_timeOfM f h (hg.comp (measurable_readingAtM f h ht.1)), fun d => ?_⟩
  simp only [multipleTime, ht.2]
  rfl

variable {m : Told H R}

/-- The boundaries of the windows of attempts at the timer events of host `j` after `start`: the
first transmission from `lo` to before `hi`, and attempt `a ≥ 1` for a duration `δ` from the `a`-th
multiple of `tick` that the clock of `j` reads after `start`. -/
def tickBoundAfter (f : Member m) (tick : ℝ) (j : H) (lo hi start : Draw H R → Time) (δ : ℝ) :
    ℕ → Draw H R → Time :=
  Function.update (tickBound f tick j lo start δ) 1 hi

variable {f : Member m} {tick δ : ℝ} {j : H} {lo hi start : Draw H R → Time} {d : Draw H R}

/-- The boundaries of the later attempts. -/
theorem tickBoundAfter_later {a : ℕ} (ha : 1 ≤ a) :
    tickBoundAfter f tick j lo hi start δ (2 * a) d = multipleTime f tick j start a d
      ∧ tickBoundAfter f tick j lo hi start δ (2 * a + 1) d
        = multipleTime f tick j start a d + δ := by
  unfold tickBoundAfter
  rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  exact ⟨tickBound_even f tick j lo start δ ha d, tickBound_odd f tick j lo start δ ha d⟩

/-- On a regular draw, the boundaries are in order. -/
theorem tickBoundAfter_mono (hd : d.Regular f) (htick : 0 < tick) (hδ : 0 ≤ δ)
    (hδtick : Real.exp m.clockTolerance * δ ≤ tick) (hlo : lo d ≤ hi d) (hhi : hi d ≤ start d) :
    Monotone fun k => tickBoundAfter f tick j lo hi start δ k d := by
  have hmono := tickBound_mono hd htick hδ hδtick j (hlo.trans hhi)
  refine monotone_nat_of_le_succ fun k => ?_
  match k with
  | 0 => exact hlo
  | 1 =>
    exact hhi.trans ((lt_multipleTime hd htick j start (le_refl 1)).le.trans_eq
      (tickBoundAfter_later (lo := lo) (hi := hi) (δ := δ) (le_refl 1)).1.symm)
  | k + 2 => exact hmono (Nat.le_succ (k + 2))

/-- The last boundary is at most `e^clockTolerance · (K - 1) · tick + δ` after `start`. -/
theorem tickBoundAfter_last_le (hd : d.Regular f) (htick : 0 < tick) (hδ : 0 ≤ δ)
    (hhi : hi d ≤ start d) {K : ℕ} (hK : 0 < K) :
    tickBoundAfter f tick j lo hi start δ (2 * K - 1) d
      ≤ start d + Real.exp m.clockTolerance * ((K - 1 : ℕ) * tick) + δ := by
  have htol : 0 ≤ Real.exp m.clockTolerance * ((K - 1 : ℕ) * tick) :=
    mul_nonneg (Real.exp_pos _).le (mul_nonneg (Nat.cast_nonneg _) htick.le)
  rcases Nat.lt_or_eq_of_le (show 1 ≤ K from hK) with h | rfl
  · rw [show 2 * K - 1 = 2 * (K - 1) + 1 by omega, (tickBoundAfter_later (by omega)).2]
    linarith [multipleTime_le hd htick j start (show 1 ≤ K - 1 by omega)]
  · have h1 : tickBoundAfter f tick j lo hi start δ (2 * 1 - 1) d = hi d := rfl
    rw [h1]
    linarith

/-- The multiples are read at least `η` apart from each other, when a clock advances by at most
`tick` in `η`. -/
theorem multipleTime_add_mul_le (hd : d.Regular f) {η : ℝ} (htick : 0 < tick) (hη : 0 ≤ η)
    (hηtick : Real.exp m.clockTolerance * η ≤ tick) (h : H) (t₀ : Draw H R → Time) (a s : ℕ) :
    multipleTime f tick h t₀ a d + s * η ≤ multipleTime f tick h t₀ (a + s) d := by
  induction s with
  | zero => simp
  | succ s ih =>
    have := multipleTime_add_le hd htick hη hηtick h t₀ (a + s)
    rw [← add_assoc]
    push_cast
    linarith

variable [DecidableEq H]

/-- **The plan of attempts at the timer events of the receiver after `start`**
(`AttemptPlan.ofTicksAfter`): as `AttemptPlan.ofTicks`, with a first window that ends at `hi`. -/
def AttemptPlan.ofTicksAfter (f : Member m) (j : H) (tick : ℝ) {K : ℕ} (hK : 0 < K)
    {lo hi start : Draw H R → Time} (hlo : OnSchedule m.sender j lo)
    (hhi : OnSchedule m.sender j hi) (hstart : OnSchedule m.sender j start) (δ : ℝ) :
    AttemptPlan H R m.sender j :=
  { AttemptPlan.ofTicks f j tick hK hlo hstart δ le_rfl (gap := fun _ => 0) fun _ => le_rfl with
    bound := fun k d => fifoMax (fun k' => tickBoundAfter f tick j lo hi start δ k' d) k
    bound_schedule := fun k => OnSchedule.fifoMax (fun k' => by
      match k' with
      | 0 => exact hlo
      | 1 => exact hhi
      | k' + 2 => exact onSchedule_tickBound f tick hlo hstart δ (k' + 2)) k
    bound_mono := fun _ => fifoMax_mono _ }

/-- The boundaries of the plan do not depend on the network. -/
theorem onBase_ofTicksAfter {K : ℕ} (hK : 0 < K) (hlo : OnSchedule m.sender j lo)
    (hhi : OnSchedule m.sender j hi) (hstart : OnSchedule m.sender j start) (hlo' : OnBase lo)
    (hhi' : OnBase hi) (hstart' : OnBase start) (k : ℕ) :
    OnBase ((AttemptPlan.ofTicksAfter f j tick hK hlo hhi hstart δ).bound k) := by
  have h : ∀ k', OnBase (tickBoundAfter f tick j lo hi start δ k') := fun k' => by
    match k' with
    | 0 => exact hlo'
    | 1 => exact hhi'
    | k' + 2 => exact (onBase_multipleTime f tick j hstart' (k' / 2 + 1)).add_const _
  exact ⟨Finset.measurable_range_sup'' fun k' _ => (h k').1, fun d => by
    simp only [AttemptPlan.ofTicksAfter, (h _).2]⟩

/-- **The windows before the rounds of a plan** (`AttemptPlan.before`): they start `lead` before the
windows of the later attempts and have length `σ`, when the windows of the attempts are at least `σ`
apart (`before_bound`). -/
def AttemptPlan.before {i j : H} (pl : AttemptPlan H R i j) (lead σ : ℝ) : AttemptPlan H R i j :=
  { pl with
    bound := fun k d => fifoMax (fun k' => pl.bound (2 * max 1 (k' / 2)) d
      + if k' < 2 ∨ k' % 2 = 0 then -lead else σ - lead) k
    bound_schedule := fun k => OnSchedule.fifoMax (fun _ =>
      (pl.bound_schedule _).add_const _) k
    bound_mono := fun _ => fifoMax_mono _ }

omit [DecidableEq H] in
/-- The boundaries of the windows before the rounds. -/
theorem AttemptPlan.before_bound {i j : H} (pl : AttemptPlan H R i j) {lead σ : ℝ} (hσ : 0 ≤ σ)
    (hsp : ∀ a, 1 ≤ a → pl.bound (2 * a) d + σ ≤ pl.bound (2 * (a + 1)) d) {a : ℕ} (ha : 1 ≤ a) :
    (pl.before lead σ).bound (2 * a) d = pl.bound (2 * a) d - lead
      ∧ (pl.before lead σ).bound (2 * a + 1) d = pl.bound (2 * a) d - lead + σ := by
  have hmono : Monotone fun k' => pl.bound (2 * max 1 (k' / 2)) d
      + if k' < 2 ∨ k' % 2 = 0 then -lead else σ - lead := by
    refine monotone_nat_of_le_succ fun k => ?_
    rcases Nat.lt_or_ge k 2 with hk | hk
    · have h1 : max 1 (k / 2) = 1 := by omega
      have h2 : max 1 ((k + 1) / 2) = 1 := by omega
      rw [h1, h2, ite_eq_left (Or.inl hk), ite_eq_left (by omega)]
    · obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' k
      · have h1 : max 1 (2 * n / 2) = n := by omega
        have h2 : max 1 ((2 * n + 1) / 2) = n := by omega
        rw [h1, h2, ite_eq_left (by omega), ite_eq_right (by omega)]
        linarith
      · have h1 : max 1 ((2 * n + 1) / 2) = n := by omega
        have h2 : max 1 ((2 * n + 1 + 1) / 2) = n + 1 := by omega
        rw [h1, h2, ite_eq_right (by omega), ite_eq_left (by omega)]
        linarith [hsp n (by omega)]
  have hb := fifoMax_eq_of_mono hmono
  refine ⟨(hb (2 * a)).trans ?_, (hb (2 * a + 1)).trans ?_⟩
  · simp only [show max 1 (2 * a / 2) = a by omega,
      show 2 * a < 2 ∨ 2 * a % 2 = 0 by omega, ↓reduceIte]
    ring
  · simp only [show max 1 ((2 * a + 1) / 2) = a by omega,
      show ¬ (2 * a + 1 < 2 ∨ (2 * a + 1) % 2 = 0) by omega, ↓reduceIte]
    ring

omit [DecidableEq H] in
/-- The handover of a block is ready after the capture of its last frame, and that is as long after
the capture of an earlier frame as the rate of the device allows. -/
theorem captureAt_add_le_readyAtM (hd : d.Regular f) (hsh : d.Shaped f) {b n : ℕ}
    (hn : n ≤ (b + 1) * m.devBlockSize none - 1) :
    d.captureAt f n + Real.exp (-m.clockTolerance)
      * ((((b + 1) * m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate - (n : ℝ) / m.rate)
        ≤ readyAtM f b d := by
  have h1 := (hd.deviceTime_sub_bounds none (d.timeOf f m.sender f.captureStart)
    (div_le_div_of_nonneg_right (Nat.cast_le.2 hn) m.rate_pos.le)).1
  have h2 := le_fifoMax (fun b' => d.captureAtM f ((b' + 1) * m.devBlockSize none - 1)
    + d.deviceJitter none b') b
  have h3 := hsh.deviceJitter_nonneg none b
  simp only [Draw.captureAtM_eq hd] at h2
  have h4 : d.captureAt f ((b + 1) * m.devBlockSize none - 1) ≤ readyAtM f b d := by
    simp only [readyAtM, Draw.captureAtM_eq hd]
    linarith
  unfold Draw.captureAt at h4 ⊢
  linarith

omit [DecidableEq H] in
/-- The handover of the block `Gb` blocks after `b` is ready as long after the capture of block `b`
as the rate of the device allows. -/
theorem captureAt_block_add_le_readyAtM (hd : d.Regular f) (hsh : d.Shaped f) (b Gb : ℕ) :
    d.captureAt f (b * m.devBlockSize none) + Real.exp (-m.clockTolerance)
      * (((Gb + 1) * m.devBlockSize none - 1 : ℕ) / m.rate) ≤ readyAtM f (b + Gb) d := by
  have hbs := m.devBlockSize_pos none
  have h2 : (b + Gb + 1) * m.devBlockSize none - 1
      = b * m.devBlockSize none + ((Gb + 1) * m.devBlockSize none - 1) := by
    have h3 : (b + Gb + 1) * m.devBlockSize none
        = b * m.devBlockSize none + (Gb + 1) * m.devBlockSize none := by ring
    have h4 : m.devBlockSize none ≤ (Gb + 1) * m.devBlockSize none :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos Gb)
    omega
  have h1 := captureAt_add_le_readyAtM hd hsh (b := b + Gb) (n := b * m.devBlockSize none)
    (by rw [h2]; exact Nat.le_add_right _ _)
  rwa [h2, Nat.cast_add, add_div, add_sub_cancel_left] at h1

omit [DecidableEq H] in
/-- A frame at most `N` frames after the first frame of block `b` is captured at most as long after
it as the rate of the device allows. -/
theorem captureAt_le_block_add (hd : d.Regular f) {b n N : ℕ}
    (hn : n ≤ b * m.devBlockSize none + N) :
    d.captureAt f n ≤ d.captureAt f (b * m.devBlockSize none)
      + Real.exp m.clockTolerance * (N / m.rate) := by
  have h2 := (hd.deviceTime_strict none (d.timeOf f m.sender f.captureStart)).monotone
    (div_le_div_of_nonneg_right (Nat.cast_le.2 hn) m.rate_pos.le)
  have h3 := (hd.deviceTime_sub_bounds none (d.timeOf f m.sender f.captureStart)
    (div_le_div_of_nonneg_right (Nat.cast_le.2 (Nat.le_add_right (b * m.devBlockSize none) N))
      m.rate_pos.le)).2
  rw [Nat.cast_add, add_div, add_sub_cancel_left] at h3
  rw [Nat.cast_add, add_div] at h2
  unfold Draw.captureAt
  linarith

omit [DecidableEq H] in
/-- The blocks of the group of block `b` are captured within the time of `k` blocks from the start
of `b` on. -/
theorem captureAt_group_le (hd : d.Regular f) (k : ℕ+) {b b' : ℕ}
    (hb' : b' / (k : ℕ) = b / (k : ℕ)) :
    d.captureAt f ((b' + 1) * m.devBlockSize none - 1) ≤ d.captureAt f (b * m.devBlockSize none)
      + Real.exp m.clockTolerance * (((k : ℕ) * m.devBlockSize none : ℕ) / m.rate) := by
  refine captureAt_le_block_add hd ?_
  rw [← Nat.add_mul]
  refine (Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ ?_)
  have h1 := Nat.div_add_mod' b' (k : ℕ)
  have h2 := Nat.mod_lt b' k.pos
  have h3 := Nat.div_mul_le_self b (k : ℕ)
  rw [hb'] at h1
  omega

omit [DecidableEq H] in
/-- **A block of a later group is captured soon** after any time after the end of the group of block
`b`: its last frame within the capture of one block. -/
theorem exists_later_capture (hd : d.Regular f) (k : ℕ+) (b : ℕ) {S : Time}
    (hS : d.captureAt f ((b / (k : ℕ) + 1) * k * m.devBlockSize none - 1) < S) :
    ∃ b', b / (k : ℕ) < b' / (k : ℕ) ∧ S ≤ d.captureAt f ((b' + 1) * m.devBlockSize none - 1)
      ∧ d.captureAt f ((b' + 1) * m.devBlockSize none - 1)
        ≤ S + Real.exp m.clockTolerance * (m.devBlockSize none / m.rate) := by
  classical
  have hbs := m.devBlockSize_pos none
  have hk := k.pos
  have hmono : ∀ {n n' : ℕ}, n ≤ n' → d.captureAt f n ≤ d.captureAt f n' := fun h =>
    (hd.deviceTime_strict none _).monotone
      (div_le_div_of_nonneg_right (Nat.cast_le.2 h) m.rate_pos.le)
  have hex : ∃ b', S ≤ d.captureAt f ((b' + 1) * m.devBlockSize none - 1) := by
    obtain ⟨n, hn⟩ := hd.capture_unbounded S
    refine ⟨n, hn.trans (hmono ?_)⟩
    have := Nat.le_mul_of_pos_right (n + 1) hbs
    omega
  set b' := Nat.find hex with hb'
  have hlt : (b / (k : ℕ) + 1) * k ≤ b' := by
    by_contra hlt
    have h1 := (Nat.find_spec hex).trans (hmono (n' := (b / (k : ℕ) + 1) * k * m.devBlockSize none
      - 1) (Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (not_le.1 hlt)) 1))
    linarith
  refine ⟨b', (Nat.le_div_iff_mul_le hk).2 hlt, Nat.find_spec hex, ?_⟩
  have hpos : 0 < b' := lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos _) hk) hlt
  have hprev := not_le.1 (Nat.find_min hex (show b' - 1 < b' by omega))
  have hidx : (b' - 1 + 1) * m.devBlockSize none - 1 + m.devBlockSize none
      = (b' + 1) * m.devBlockSize none - 1 := by
    have := Nat.le_mul_of_pos_left (m.devBlockSize none) hpos
    rw [Nat.sub_add_cancel hpos, Nat.succ_mul]
    omega
  have h2 := (hd.deviceTime_sub_bounds none (d.timeOf f m.sender f.captureStart)
    (div_le_div_of_nonneg_right (Nat.cast_le.2 (Nat.le.intro hidx)) m.rate_pos.le)).2
  rw [← sub_div, ← Nat.cast_sub (Nat.le.intro hidx), show (b' + 1) * m.devBlockSize none - 1
    - ((b' - 1 + 1) * m.devBlockSize none - 1) = m.devBlockSize none by omega] at h2
  unfold Draw.captureAt at hprev ⊢
  linarith

/-- **The sender can send a block soon** (`CanSendSoon`): the handover of block `b'` is ready at
most `τ` after the capture of its last frame, and the sender can send the block. -/
def CanSendSoon (f : Member m) (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (w : World H R)
    (la : ℕ+) (j : H) (τ : ℝ) (d : Draw H R) (b' : ℕ) : Prop :=
  readyAtM f b' d ≤ d.captureAt f ((b' + 1) * m.devBlockSize none - 1) + τ
    ∧ CanSend cfg p w la j b'

/-- **The blocks captured shortly before the rounds can be sent soon** (`CapturesCanSend`): those of
a later group whose last frame is captured within one block after `lead` before a round. -/
def CapturesCanSend (f : Member m) (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) {j : H} (b : ℕ)
    (pl : AttemptPlan H R cfg.sender j) (lead τ : ℝ) (w : World H R) (la : ℕ+)
    (d : Draw H R) : Prop :=
  ∀ a b', 1 ≤ a → a < pl.attempts → b / (p.fecK : ℕ) < b' / (p.fecK : ℕ) →
    pl.bound (2 * a) d - lead ≤ d.captureAt f ((b' + 1) * m.devBlockSize none - 1) →
    d.captureAt f ((b' + 1) * m.devBlockSize none - 1) ≤ pl.bound (2 * a) d - lead
      + Real.exp m.clockTolerance * (m.devBlockSize none / m.rate) →
    CanSendSoon f cfg p w la j τ d b'

/-- **A later block is ready shortly before every round** (`laterBlocksReady_of_captures`), when the
windows before the rounds start after the capture of the group of block `b` and the blocks captured
at their start can be sent: the capture of one takes place in every draw. -/
theorem laterBlocksReady_of_captures (hd : d.Regular f) (hsh : d.Shaped f) {cfg : ToldConfig H R ℝ}
    {p : ProtocolParams ℝ} {w : World H R} {la : ℕ+} {j : H} {b : ℕ}
    {pl : AttemptPlan H R cfg.sender j} {lead σ₀ τ : ℝ}
    (hσ₀ : Real.exp m.clockTolerance * (m.devBlockSize none / m.rate) + τ ≤ σ₀)
    (hgrp : ∀ a, 1 ≤ a → a < pl.attempts →
      d.captureAt f ((b / (p.fecK : ℕ) + 1) * p.fecK * m.devBlockSize none - 1)
        < pl.bound (2 * a) d - lead)
    (hcan : CapturesCanSend f cfg p b pl lead τ w la d) :
    LaterBlocksReady f cfg p b pl lead σ₀ w la d := by
  intro a ha haK
  obtain ⟨b', hb', h0, h1⟩ := exists_later_capture hd p.fecK b (hgrp a ha haK)
  obtain ⟨h2, hsend⟩ := hcan a b' ha haK hb' h0 h1
  refine ⟨b', hb', h0.trans ?_, by linarith, hsend⟩
  have h3 := captureAt_add_le_readyAtM hd hsh (b := b') le_rfl
  rwa [sub_self, mul_zero, add_zero] at h3

/-- **The answers have room and clear cooldown** (`AnswersHaveRoom`): when the sender handles
feedback of `j` that lists block `b` in the window of a later attempt, the estimated capture of the
block in its cache is at most `maxLat` before, the audio lane to `j` has room for the
retransmissions up to that of the block, and either `b` is off cooldown or `b` was already
retransmitted inside the same attempt window. -/
def AnswersHaveRoom (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) {j : H} (b : ℕ)
    (pl : AttemptPlan H R cfg.sender j) (w : World H R) (la : ℕ+) (d : Draw H R) : Prop :=
  ∀ a, 1 ≤ a → a < pl.attempts → ∀ n epoch missing stats cs brought stamp,
    HandlesAt (adaptiveCodedSolution cfg p) w la n cfg.sender
      (.received j (.feedback epoch missing stats, cs) brought stamp) → b ∈ missing →
    pl.bound (2 * a) d ≤ (adaptiveCodedSolution cfg p).eventTime w la n →
    (adaptiveCodedSolution cfg p).eventTime w la n < pl.bound (2 * a + 1) d →
    let now := (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
    let st := hostAt cfg p w la n cfg.sender
    ∀ e ∈ st.cache, e.1 = b → now - e.2.2.1 ≤ p.maxLat
      ∧ arqPaced p st j now = true
      ∧ HasRoom cfg p st.log now .audioRetx j (answersBefore cfg p st j now missing b + 1)
        ((answersBefore cfg p st j now missing b + 1) * cfg.capBlock)
      ∧ (onRetxCooldown p.retxCooldown (st.lastRetx j) now b = false
        ∨ ∃ n' < n, pl.bound (2 * a) d ≤ (adaptiveCodedSolution cfg p).eventTime w la n'
          ∧ ∃ msg, (j, msg, .fec (fecGroup p.fecK cfg.capBlock (b / (p.fecK : ℕ)))
              (b % (p.fecK : ℕ))) ∈ sendsAt (adaptiveCodedSolution cfg p) w la n' cfg.sender)

/-- **The sender can answer when the answers have room** (`canAnswer_of_room`), when `arqBatchCap`
is at least `cacheCap` and block `b + cacheCap` is not handed over before the last window ends. -/
theorem canAnswer_of_room {cfg : ToldConfig H R ℝ} {p : ProtocolParams ℝ}
    (hcap : p.cacheCap ≤ p.arqBatchCap) {w : World H R} (hs : w.sender = cfg.sender) {la : ℕ+}
    {j : H} {b : ℕ} {pl : AttemptPlan H R cfg.sender j}
    (hlast : pl.bound (2 * pl.attempts - 1) d ≤ readyAtM f (b + p.cacheCap) d)
    (hroom : AnswersHaveRoom cfg p b pl w la d) : CanAnswer f cfg p b pl w la d := fun a ha haK =>
  ⟨(pl.bound_mono d (by omega)).trans hlast, fun n epoch missing stats cs brought stamp hat hb h0 h1
    e he heb =>
    let ⟨hlat, hp, hr, hcd⟩ :=
      hroom a ha haK n epoch missing stats cs brought stamp hat hb h0 h1 e he heb
    ⟨hlat, answersBefore_lt_batch hs hcap ⟨e, he, heb⟩, hp, hr, hcd⟩⟩

/-- **The times of the plan at the timer events** (`planTimes_ofTicksAfter`): on a regular draw, for
a first transmission until `hi` and requests from `G` after `hi` on, the plan, with the windows
before its rounds, fits a deadline that leaves time for the last multiple and for the delays of the
messages, with the gaps that the period of the timer leaves between the windows. -/
theorem planTimes_ofTicksAfter (hd : d.Regular f) (htick : 0 < tick) (hδ : 0 ≤ δ) {η : ℝ}
    (hδη : δ ≤ η) (hηtick : Real.exp m.clockTolerance * η ≤ tick) (hlo : lo d ≤ hi d) {G : ℝ}
    (hG : 0 ≤ G) (hstartd : start d = hi d + G) {K : ℕ} (hK : 0 < K)
    (hlo' : OnSchedule m.sender j lo) (hhi' : OnSchedule m.sender j hi)
    (hstart : OnSchedule m.sender j start) {v₀ v₁ : DelayWindows} {J lead σ : ℝ} (hσ : 0 ≤ σ)
    (hση : σ ≤ η) {tDead : Time} (hfirst : hi d + v₀.delay f m.sender j J true ≤ tDead)
    (hlast : hi d + G + Real.exp m.clockTolerance * ((K - 1 : ℕ) * tick) + δ
      + v₁.delay f m.sender j J true ≤ tDead) :
    PlanTimes (AttemptPlan.ofTicksAfter f j tick hK hlo' hhi' hstart δ)
      ((AttemptPlan.ofTicksAfter f j tick hK hlo' hhi' hstart δ).before lead σ) f v₀ v₁ J lead σ δ
      (fun s x => G + (s - 1 : ℕ) * η - lead - v₀.length x) (fun s x => s * η - v₁.length x) d
      tDead := by
  have hη := hδ.trans hδη
  have hhi : hi d ≤ start d := by linarith
  have hδtick : Real.exp m.clockTolerance * δ ≤ tick :=
    (mul_le_mul_of_nonneg_left hδη (Real.exp_pos _).le).trans hηtick
  have hbound := fifoMax_eq_of_mono (tickBoundAfter_mono (j := j) hd htick hδ hδtick hlo hhi)
  have h1 : (AttemptPlan.ofTicksAfter f j tick hK hlo' hhi' hstart δ).bound 1 d = hi d := hbound 1
  have heven : ∀ {a : ℕ}, 1 ≤ a →
      (AttemptPlan.ofTicksAfter f j tick hK hlo' hhi' hstart δ).bound (2 * a) d
        = multipleTime f tick j start a d := fun ha =>
    (hbound _).trans (tickBoundAfter_later ha).1
  have hodd : ∀ {a : ℕ}, 1 ≤ a →
      (AttemptPlan.ofTicksAfter f j tick hK hlo' hhi' hstart δ).bound (2 * a + 1) d
        = multipleTime f tick j start a d + δ := fun ha =>
    (hbound _).trans (tickBoundAfter_later ha).2
  refine ⟨fun a ha _ => by rw [hodd ha, heven ha], fun a ha _ =>
    AttemptPlan.before_bound _ hσ (fun a ha => ?_) ha, by rw [h1]; exact hfirst, ?_,
    fun s hs _ x _ => ?_, fun a s ha hs _ x _ => ?_⟩
  · rw [heven ha, heven (show 1 ≤ a + 1 by omega)]
    linarith [multipleTime_add_le hd htick hη hηtick j start a]
  · have h2 := tickBoundAfter_last_le (j := j) (lo := lo) hd htick hδ hhi hK
    rw [show (AttemptPlan.ofTicksAfter f j tick hK hlo' hhi' hstart δ).bound
      (2 * (AttemptPlan.ofTicksAfter f j tick hK hlo' hhi' hstart δ).attempts - 1) d
        = tickBoundAfter f tick j lo hi start δ (2 * K - 1) d from hbound _]
    linarith
  · rw [h1, heven hs]
    have h2 := multipleTime_add_mul_le hd htick hη hηtick j start 1 (s - 1)
    rw [show 1 + (s - 1) = s by omega] at h2
    linarith [lt_multipleTime hd htick j start (le_refl 1)]
  · rw [heven ha, heven (show 1 ≤ a + s by omega)]
    linarith [multipleTime_add_mul_le hd htick hη hηtick j start a s]

/-- **The receiver can ask at its timer events** (`TimersCanAsk`): it has handled an event by `t₀`,
and at each of its timer events at the times `t 1`, …, `t (K - 1)` it has kept asking for at least
`G` blocks and its dedicated `.timerFeedback` lane to the sender has room for its feedback. -/
def TimersCanAsk (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (w : World H R) (la : ℕ+) (j : H)
    (G K : ℕ) (t : ℕ → Time) (t₀ : Time) : Prop :=
  (∃ n obs, HandlesAt (adaptiveCodedSolution cfg p) w la n j obs
      ∧ (adaptiveCodedSolution cfg p).eventTime w la n ≤ t₀)
    ∧ ∀ a, 1 ≤ a → a < K → ∀ n, HandlesAt (adaptiveCodedSolution cfg p) w la n j .timer →
      (adaptiveCodedSolution cfg p).eventTime w la n = t a →
      GraceAtLeast cfg p w la j G n ∧ HasRoom cfg p (hostAt cfg p w la n j).log
        ((w.clock j).read ((adaptiveCodedSolution cfg p).eventTime w la n)) .timerFeedback
        cfg.sender 1 0

/-- **The receiver can ask as planned when it can at its timer events** (`canAsk_ofTicksAfter`), on
the run of the adaptive algorithm in a world built from a regular draw, when the last request is
sent before block `b + G` is handed over. The timer events themselves take place in every run. -/
theorem canAsk_ofTicksAfter [Fintype H] {w : World H R} (hB : Builds m f d w)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hd : d.Regular f) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) {adaptTime : ℝ} (hadapt : 0 < adaptTime) (la : ℕ+) (b : ℕ) {K : ℕ} (hK : 0 < K)
    (hlo' : OnSchedule m.sender j lo) (hhi' : OnSchedule m.sender j hi)
    (hstart : OnSchedule m.sender j start) (hlo : lo d ≤ hi d) (hhi : hi d ≤ start d) (hδ : 0 ≤ δ)
    (hδtick : Real.exp m.clockTolerance * δ ≤ (paramsOfTold m lookahead c u adaptTime).tick)
    {ε : ℝ} (hε : 0 < ε) {G : ℕ} (hG : G ≤ (paramsOfTold m lookahead c u adaptTime).cacheCap)
    (hlast : start d + Real.exp m.clockTolerance
      * ((K - 1 : ℕ) * (paramsOfTold m lookahead c u adaptTime).tick) + ε ≤ readyAtM f (b + G) d)
    (hcan : TimersCanAsk (ToldConfig.ofTold m) (paramsOfTold m lookahead c u adaptTime) w la j G K
      (fun a => multipleTime f (paramsOfTold m lookahead c u adaptTime).tick j start a d)
      (start d)) :
    CanAsk f (ToldConfig.ofTold m) (paramsOfTold m lookahead c u adaptTime) b
      (AttemptPlan.ofTicksAfter f j (paramsOfTold m lookahead c u adaptTime).tick hK hlo' hhi'
        hstart δ) ε w la d := by
  set p := paramsOfTold m lookahead c u adaptTime with hp
  have htick : 0 < p.tick := deriveProtocolParams_tick_pos Nat.floor Real.sqrt
    (ToldConfig.ofTold m) lookahead (ObjectiveWeights.ofWeights c) u adaptTime (Real.exp_pos _)
    hadapt
  have hbound := fifoMax_eq_of_mono (tickBoundAfter_mono (j := j) hd htick hδ hδtick hlo hhi)
  obtain ⟨⟨n₀, obs, hat, hn₀⟩, hlocal⟩ := hcan
  intro a ha haK
  have heven : (AttemptPlan.ofTicksAfter f j p.tick hK hlo' hhi' hstart δ).bound (2 * a) d
      = multipleTime f p.tick j start a d := (hbound _).trans (tickBoundAfter_later ha).1
  have htt : multipleTime f p.tick j start a d = d.timeOf f j
      (((⌊d.readingAtM f j (start d) / p.tick⌋ + (a : ℤ) : ℤ) : ℝ) * p.tick) :=
    Draw.timeOfM_eq hd j _
  obtain ⟨n, hn, ht⟩ := adaptive_timer_at hB hex hd lookahead c u hadapt la hat
    (z := ⌊d.readingAtM f j (start d) / p.tick⌋ + (a : ℤ))
    (by rw [← hp, ← htt]; exact hn₀.trans_lt (lt_multipleTime hd htick j start ha))
  rw [← hp, ← htt] at ht
  obtain ⟨hgr, hroom⟩ := hlocal a ha haK n hn ht
  refine ⟨n, G, hn, (heven.trans ht.symm).le, ?_, hG, hgr, ?_, hroom⟩
  · rw [heven]
    exact ht.trans_lt (by linarith)
  · rw [heven]
    have h1 := multipleTime_le hd htick j start ha
    have haK' : a ≤ K - 1 := Nat.le_sub_one_of_lt haK
    have h2 : (a : ℝ) * p.tick ≤ (K - 1 : ℕ) * p.tick :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.2 haK') htick.le
    linarith [mul_le_mul_of_nonneg_left h2 (Real.exp_pos m.clockTolerance).le]

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R}
  {world : Ω → World H R}

/-- **The plan of attempts after the capture of block `b`** (`AttemptPlan.ofCapture`), for groups of
`k` blocks: the first transmission is sent from the capture of the group's first frame until `Δ`
after the capture of block `b`, and `K - 1` rounds follow, each in the window of length `δ` from one
of the next multiples of `tick` that the clock of `j` reads from `G` after that on. -/
def AttemptPlan.ofCapture (f : Member m) (j : H) (tick : ℝ) {K : ℕ} (hK : 0 < K) (k : ℕ+) (b : ℕ)
    (Δ G δ : ℝ) : AttemptPlan H R m.sender j :=
  AttemptPlan.ofTicksAfter f j tick hK
    (onSchedule_captureAtM f m.sender j (b / (k : ℕ) * k * m.devBlockSize none))
    ((onSchedule_captureAtM f m.sender j (b * m.devBlockSize none)).add_const Δ)
    ((onSchedule_captureAtM f m.sender j (b * m.devBlockSize none)).add_const (Δ + G)) δ

omit [DecidableEq H] in
/-- The group of a block starts before the first transmission of the block ends. -/
theorem captureAtM_group_le (hd : d.Regular f) (k : ℕ+) (b : ℕ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    d.captureAtM f (b / (k : ℕ) * k * m.devBlockSize none)
      ≤ d.captureAtM f (b * m.devBlockSize none) + Δ := by
  rw [Draw.captureAtM_eq hd, Draw.captureAtM_eq hd]
  have hmono : d.captureAt f (b / (k : ℕ) * k * m.devBlockSize none)
      ≤ d.captureAt f (b * m.devBlockSize none) :=
    (hd.deviceTime_strict none _).monotone (div_le_div_of_nonneg_right
      (Nat.cast_le.2 (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _))) m.rate_pos.le)
  linarith

/-- **A block is missed `L` after its capture, with requests at the timer events of the receiver and
the delays of the messages as part of the attempts**
(`streaming_algo_block_not_held_delay_ticks_le`): the bound `streaming_algo_block_not_held_delay_le`
at the deadline `captureAt f (b * bs) + L`, where `bs` is the number of frames of a block of the
capture device, for the plan `AttemptPlan.ofCapture` at the multiples of `p.tick`, with requests
sent less than `ε` and retransmissions less than `δ` after the multiple, and a symbol of a later
block sent before it, in the window of length `σ` that starts `lead` before. The windows of a
process in attempts `s` apart are as far apart as `η`, a lower bound of the distance of two
multiples, and `G` allow. What remains are the probabilities that the handovers
(`HandoversReady`), the symbols before the rounds (`LaterBlocksReady`), the questions (`CanAsk`)
or the answers (`CanAnswer`) do not go as planned. -/
theorem streaming_algo_block_not_held_delay_ticks_le [Fintype H] (hD : Prior m f P D)
    (hB : ∀ ω, Builds m f (D ω) (world ω)) (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    (lookahead : ℕ+) (c : Weights) (u : ℝ) {adaptTime : ℝ} (hadapt : 0 < adaptTime) (la : ℕ+)
    {r : Fin R} (hr : m.host r ≠ m.sender) (b : ℕ) (e : DelayEpisodes m f m.sender (m.host r))
    {E : ℝ → ℝ} (hE : ∀ x, 0 ≤ x → Real.exp (-x) ≤ E x) {K : ℕ} (hK : 0 < K)
    {v₀ v₁ : DelayWindows} {J lead σ₀ σ ε δ Δ G η L : ℝ} {ρ : Bool → ℝ}
    (hs : AttemptWindows f m.sender (m.host r) v₀ v₁ J lead σ₀ σ ε δ ρ) (hΔ : 0 ≤ Δ) (hG : 0 ≤ G)
    (hδη : δ ≤ η) (hση : σ ≤ η)
    (hη : Real.exp m.clockTolerance * η ≤ (paramsOfTold m lookahead c u adaptTime).tick)
    (hL₀ : Δ + v₀.delay f m.sender (m.host r) J true ≤ L)
    (hL : Δ + G + Real.exp m.clockTolerance
      * ((K - 1 : ℕ) * (paramsOfTold m lookahead c u adaptTime).tick) + δ
      + v₁.delay f m.sender (m.host r) J true ≤ L) :
    let p := paramsOfTold m lookahead c u adaptTime
    let cfg := ToldConfig.ofTold m
    let pl : AttemptPlan H R m.sender (m.host r) :=
      AttemptPlan.ofCapture f (m.host r) p.tick hK p.fecK b Δ G δ
    P {ω | ¬ (Finset.Ico (b * m.devBlockSize none) ((b + 1) * m.devBlockSize none) : Set ℕ)
        ⊆ heldAt (adaptiveCodedSolutionOfTold m lookahead c u adaptTime) (world ω) la (m.host r)
          ((D ω).captureAt f (b * m.devBlockSize none) + L)}
      ≤ ENNReal.ofReal (attemptsBoundBy K (p.fecK + p.fecParities - 1) p.fecParities
          (attemptDraw f m.sender (m.host r) ρ) (f.lossProbability m.sender (m.host r) + ρ true)
          (v₁.failBound e E {true}) (attemptLoss e E v₀ v₁
            (fun s x => G + (s - 1 : ℕ) * η - lead - v₀.length x)
            fun s x => s * η - v₁.length x))
        + (P {ω | ¬ HandoversReady f cfg p b pl (v₀.limit (.host true)) (v₁.limit (.host true))
            (world ω) la (D ω)}
          + P {ω | ¬ LaterBlocksReady f cfg p b pl lead σ₀ (world ω) la (D ω)}
          + P {ω | ¬ CanAsk f cfg p b pl ε (world ω) la (D ω)}
          + P {ω | ¬ CanAnswer f cfg p b pl (world ω) la (D ω)}) := by
  intro p cfg pl
  have htick : 0 < p.tick := deriveProtocolParams_tick_pos Nat.floor Real.sqrt
    (ToldConfig.ofTold m) lookahead (ObjectiveWeights.ofWeights c) u adaptTime (Real.exp_pos _)
    hadapt
  have hdelay := hs.valid₁.delay_nonneg (f := f) hs.jitter_nonneg false
  have hlim := hs.valid₁.limit_nonneg (.host true)
  have hδ0 : 0 ≤ δ := (add_nonneg hs.soon_nonneg hdelay).trans hs.answer
  have hσ0 : 0 ≤ σ := by linarith [hs.handed, hs.ready_nonneg]
  have hmain := streaming_algo_block_not_held_delay_le hD hB hex lookahead c u hadapt la hr b e hE
    pl (pl.before lead σ) (onBase_ofTicksAfter hK _ _ _ (onBase_captureAtM f _)
      ((onBase_captureAtM f _).add_const Δ) ((onBase_captureAtM f _).add_const (Δ + G)))
    hs _ _
    (fun ω => (D ω).captureAt f (b * m.devBlockSize none) + L) (by
      filter_upwards [hD.ae_regular] with ω hd
      have hcap := Draw.captureAtM_eq hd (b * m.devBlockSize none)
      exact planTimes_ofTicksAfter hd htick hδ0 hδη hη (captureAtM_group_le hd p.fecK b hΔ) hG
        (add_assoc _ _ _).symm hK _ _ _ hσ0 hση (by rw [hcap]; linarith) (by rw [hcap]; linarith))
  refine hmain.trans (add_le_add le_rfl ?_)
  refine (measure_mono (t := (({ω | ¬ HandoversReady f cfg p b pl (v₀.limit (.host true))
      (v₁.limit (.host true)) (world ω) la (D ω)}
    ∪ {ω | ¬ LaterBlocksReady f cfg p b pl lead σ₀ (world ω) la (D ω)})
    ∪ {ω | ¬ CanAsk f cfg p b pl ε (world ω) la (D ω)})
    ∪ {ω | ¬ CanAnswer f cfg p b pl (world ω) la (D ω)}) fun ω hω => ?_).trans
      ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
        (add_le_add (measure_union_le _ _) le_rfl)) le_rfl))
  by_contra hnot
  change ¬ (((¬ _ ∨ ¬ _) ∨ ¬ _) ∨ ¬ _) at hnot
  simp only [not_or, not_not] at hnot
  exact hω ⟨hnot.1.1.1, hnot.1.1.2, hnot.1.2, hnot.2⟩

/-- **The probability that the handovers are not ready as planned**
(`measure_not_handoversReady_le`) is at most that the blocks of the group cannot be sent soon, for
the plan `AttemptPlan.ofCapture`, when the first window leaves time for the capture of a block and
the last one for that of a group. -/
theorem measure_not_handoversReady_le [Countable H] (hD : Prior m f P D) (p : ProtocolParams ℝ)
    (la : ℕ+) {tick : ℝ} (htick : 0 < tick) (b : ℕ) {K : ℕ} (hK : 0 < K) {Δ G δ τ s₀ s₁ : ℝ}
    (hΔ : 0 ≤ Δ) (hG : 0 ≤ G) (hδ : 0 ≤ δ) (hδtick : Real.exp m.clockTolerance * δ ≤ tick)
    (hown : Real.exp m.clockTolerance * (m.devBlockSize none / m.rate) + τ + s₀ < Δ)
    (hgrp : Real.exp m.clockTolerance * (((p.fecK : ℕ) * m.devBlockSize none : ℕ) / m.rate) + τ + s₁
      < Δ + if K = 1 then 0 else G) :
    let cfg := ToldConfig.ofTold m
    let pl : AttemptPlan H R m.sender j := AttemptPlan.ofCapture f j tick hK p.fecK b Δ G δ
    P {ω | ¬ HandoversReady f cfg p b pl s₀ s₁ (world ω) la (D ω)}
      ≤ P {ω | ¬ ∀ b', b' / (p.fecK : ℕ) = b / (p.fecK : ℕ) →
        CanSendSoon f cfg p (world ω) la j τ (D ω) b'} := by
  intro cfg pl
  refine measure_mono_ae ?_
  filter_upwards [hD.ae_regular] with ω hd hω hcan
  have hbs := m.devBlockSize_pos none
  have hbound : ∀ k, pl.bound k (D ω) = tickBoundAfter f tick j
      (fun d => d.captureAtM f (b / (p.fecK : ℕ) * p.fecK * m.devBlockSize none))
      (fun d => d.captureAtM f (b * m.devBlockSize none) + Δ)
      (fun d => d.captureAtM f (b * m.devBlockSize none) + (Δ + G)) δ k (D ω) :=
    fifoMax_eq_of_mono (tickBoundAfter_mono (j := j) hd htick hδ hδtick
      (captureAtM_group_le hd p.fecK b hΔ) (by linarith))
  have h1 : pl.bound 1 (D ω) = (D ω).captureAt f (b * m.devBlockSize none) + Δ :=
    (hbound 1).trans (by rw [← Draw.captureAtM_eq hd]; rfl)
  have hlast : (D ω).captureAt f (b * m.devBlockSize none) + (Δ + if K = 1 then 0 else G)
      ≤ pl.bound (2 * pl.attempts - 1) (D ω) := by
    change _ ≤ pl.bound (2 * K - 1) (D ω)
    split_ifs with hK1
    · subst hK1
      rw [add_zero]
      exact h1.ge
    · rw [show 2 * K - 1 = 2 * (K - 1) + 1 by omega, hbound,
        (tickBoundAfter_later (show 1 ≤ K - 1 by omega)).2, ← Draw.captureAtM_eq hd]
      linarith [lt_multipleTime hd htick j
        (fun d => d.captureAtM f (b * m.devBlockSize none) + (Δ + G)) (show 1 ≤ K - 1 by omega)]
  refine hω ⟨fun b' hb' => ?_, ?_, fun b' hb' => ?_, fun b' hb' => (hcan b' hb').2⟩
  · have h0 : pl.bound 0 (D ω) = (D ω).captureAtM f
        (b / (p.fecK : ℕ) * p.fecK * m.devBlockSize none) := hbound 0
    rw [h0, Draw.captureAtM_eq hd]
    have hle : b / (p.fecK : ℕ) * p.fecK * m.devBlockSize none ≤ b' * m.devBlockSize none :=
      Nat.mul_le_mul_right _ (hb' ▸ Nat.div_mul_le_self b' _)
    have h2 := captureAt_add_le_readyAtM hd (hD.shaped ω) (b := b')
      (n := b / (p.fecK : ℕ) * p.fecK * m.devBlockSize none) (by
        rw [Nat.succ_mul]
        omega)
    have h3 : (0 : ℝ) ≤ Real.exp (-m.clockTolerance)
        * ((((b' + 1) * m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate
          - ((b / (p.fecK : ℕ) * p.fecK * m.devBlockSize none : ℕ) : ℝ) / m.rate) :=
      mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 (div_le_div_of_nonneg_right (Nat.cast_le.2 (by
        rw [Nat.succ_mul]
        omega)) m.rate_pos.le))
    linarith
  · rw [h1]
    have h2 := captureAt_le_block_add (b := b) hd (n := (b + 1) * m.devBlockSize none - 1)
      (N := m.devBlockSize none) (by rw [Nat.succ_mul]; omega)
    linarith [(hcan b rfl).1]
  · linarith [(hcan b' hb').1, captureAt_group_le hd p.fecK hb']

/-- **The probability that the receiver cannot ask as planned** (`measure_not_canAsk_le`) is at most
that it cannot at its timer events, for the plan `AttemptPlan.ofCapture`, when the last request is
sent before block `b + Gb` can be captured. -/
theorem measure_not_canAsk_le [Fintype H] (hD : Prior m f P D)
    (hB : ∀ ω, Builds m f (D ω) (world ω)) (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    (lookahead : ℕ+) (c : Weights) (u : ℝ) {adaptTime : ℝ} (hadapt : 0 < adaptTime) (la : ℕ+)
    {r : Fin R} (b : ℕ) {K : ℕ} (hK : 0 < K) {Δ G δ ε : ℝ} (hΔ : 0 ≤ Δ) (hG : 0 ≤ G) (hδ : 0 ≤ δ)
    (hδtick : Real.exp m.clockTolerance * δ ≤ (paramsOfTold m lookahead c u adaptTime).tick)
    (hε : 0 < ε) {Gb : ℕ} (hGb : Gb ≤ (paramsOfTold m lookahead c u adaptTime).cacheCap)
    (hlast : Δ + G + Real.exp m.clockTolerance
      * ((K - 1 : ℕ) * (paramsOfTold m lookahead c u adaptTime).tick) + ε
        ≤ Real.exp (-m.clockTolerance) * (((Gb + 1) * m.devBlockSize none - 1 : ℕ) / m.rate)) :
    let p := paramsOfTold m lookahead c u adaptTime
    let cfg := ToldConfig.ofTold m
    P {ω | ¬ CanAsk f cfg p b (AttemptPlan.ofCapture f (m.host r) p.tick hK p.fecK b Δ G δ) ε
        (world ω) la (D ω)}
      ≤ P {ω | ¬ TimersCanAsk cfg p (world ω) la (m.host r) Gb K
        (fun a => multipleTime f p.tick (m.host r)
          (fun d => d.captureAtM f (b * m.devBlockSize none) + (Δ + G)) a (D ω))
        ((D ω).captureAtM f (b * m.devBlockSize none) + (Δ + G))} := by
  intro p cfg
  refine measure_mono_ae ?_
  filter_upwards [hD.ae_regular] with ω hd hω hcan
  refine hω (canAsk_ofTicksAfter (hB ω) hex hd lookahead c u hadapt la b hK _ _ _
    (captureAtM_group_le hd p.fecK b hΔ) (by linarith) hδ hδtick hε hGb ?_ hcan)
  have h1 := captureAt_block_add_le_readyAtM hd (hD.shaped ω) b Gb
  rw [Draw.captureAtM_eq hd]
  linarith

/-- **The probability that no later block is ready shortly before some round**
(`measure_not_laterBlocksReady_le`) is at most that the blocks captured then cannot be sent, for the
plan `AttemptPlan.ofCapture`, when the first round is at least `lead` after the capture of a group.
-/
theorem measure_not_laterBlocksReady_le [Countable H] (hD : Prior m f P D) (p : ProtocolParams ℝ)
    (la : ℕ+) {tick : ℝ} (htick : 0 < tick) (b : ℕ) {K : ℕ} (hK : 0 < K) {Δ G δ lead σ₀ τ : ℝ}
    (hΔ : 0 ≤ Δ) (hG : 0 ≤ G) (hδ : 0 ≤ δ) (hδtick : Real.exp m.clockTolerance * δ ≤ tick)
    (hσ₀ : Real.exp m.clockTolerance * (m.devBlockSize none / m.rate) + τ ≤ σ₀)
    (hgrp : Real.exp m.clockTolerance * (((p.fecK : ℕ) * m.devBlockSize none : ℕ) / m.rate) + lead
      ≤ Δ + G) :
    let cfg := ToldConfig.ofTold m
    let pl : AttemptPlan H R m.sender j := AttemptPlan.ofCapture f j tick hK p.fecK b Δ G δ
    P {ω | ¬ LaterBlocksReady f cfg p b pl lead σ₀ (world ω) la (D ω)}
      ≤ P {ω | ¬ CapturesCanSend f cfg p b pl lead τ (world ω) la (D ω)} := by
  intro cfg pl
  refine measure_mono_ae ?_
  filter_upwards [hD.ae_regular] with ω hd hω hcan
  refine hω (laterBlocksReady_of_captures hd (hD.shaped ω) hσ₀ (fun a ha _ => ?_) hcan)
  have hk := p.fecK.pos
  have hbound : pl.bound (2 * a) (D ω) = multipleTime f tick j
      (fun d => d.captureAtM f (b * m.devBlockSize none) + (Δ + G)) a (D ω) :=
    (fifoMax_eq_of_mono (tickBoundAfter_mono (j := j) hd htick hδ hδtick
      (captureAtM_group_le hd p.fecK b hΔ) (by linarith)) _).trans (tickBoundAfter_later ha).1
  have h1 := lt_multipleTime hd htick j
    (fun d => d.captureAtM f (b * m.devBlockSize none) + (Δ + G)) ha
  rw [← hbound, Draw.captureAtM_eq hd] at h1
  have hend : (b / (p.fecK : ℕ) + 1) * (p.fecK : ℕ) - 1 = symbolBlock p.fecK b p.fecK := by
    unfold symbolBlock
    rw [min_eq_right (Nat.sub_le _ _), Nat.succ_mul]
    omega
  have h2 := captureAt_group_le hd p.fecK (symbolBlock_div p.fecK b p.fecK)
  rw [← hend, Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) hk)] at h2
  linarith

/-- **The probability that the sender cannot answer as planned** (`measure_not_canAnswer_le`) is at
most that the answers do not have room, for the plan `AttemptPlan.ofCapture`, when `arqBatchCap` is
at least `cacheCap` and the last window ends before block `b + cacheCap` can be captured. -/
theorem measure_not_canAnswer_le [Countable H] (hD : Prior m f P D)
    (hB : ∀ ω, Builds m f (D ω) (world ω)) {p : ProtocolParams ℝ}
    (hcap : p.cacheCap ≤ p.arqBatchCap) (la : ℕ+) {tick : ℝ} (htick : 0 < tick) (b : ℕ) {K : ℕ}
    (hK : 0 < K) {Δ G δ : ℝ} (hΔ : 0 ≤ Δ) (hG : 0 ≤ G) (hδ : 0 ≤ δ)
    (hδtick : Real.exp m.clockTolerance * δ ≤ tick)
    (hlast : Δ + G + Real.exp m.clockTolerance * ((K - 1 : ℕ) * tick) + δ
      ≤ Real.exp (-m.clockTolerance)
        * (((p.cacheCap + 1) * m.devBlockSize none - 1 : ℕ) / m.rate)) :
    let cfg := ToldConfig.ofTold m
    let pl : AttemptPlan H R m.sender j := AttemptPlan.ofCapture f j tick hK p.fecK b Δ G δ
    P {ω | ¬ CanAnswer f cfg p b pl (world ω) la (D ω)}
      ≤ P {ω | ¬ AnswersHaveRoom cfg p b pl (world ω) la (D ω)} := by
  intro cfg pl
  refine measure_mono_ae ?_
  filter_upwards [hD.ae_regular] with ω hd hω hroom
  refine hω (canAnswer_of_room hcap (hB ω).sender_eq ?_ hroom)
  have hbound : pl.bound (2 * pl.attempts - 1) (D ω) = tickBoundAfter f tick j
      (fun d => d.captureAtM f (b / (p.fecK : ℕ) * p.fecK * m.devBlockSize none))
      (fun d => d.captureAtM f (b * m.devBlockSize none) + Δ)
      (fun d => d.captureAtM f (b * m.devBlockSize none) + (Δ + G)) δ (2 * K - 1) (D ω) :=
    fifoMax_eq_of_mono (tickBoundAfter_mono (j := j) hd htick hδ hδtick
      (captureAtM_group_le hd p.fecK b hΔ) (by linarith)) _
  have h1 := captureAt_block_add_le_readyAtM hd (hD.shaped ω) b p.cacheCap
  have h2 := tickBoundAfter_last_le (j := j)
    (lo := fun d => d.captureAtM f (b / (p.fecK : ℕ) * p.fecK * m.devBlockSize none))
    (hi := fun d => d.captureAtM f (b * m.devBlockSize none) + Δ)
    (start := fun d => d.captureAtM f (b * m.devBlockSize none) + (Δ + G)) hd htick hδ
    (by linarith) hK
  rw [← hbound, Draw.captureAtM_eq hd] at h2
  linarith

end Ticks

end Unisono.Solutions.Adaptive

end
