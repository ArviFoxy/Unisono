/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Optimal.SpanFilteredProbeV2
public import Unisono.Spec.Models.StreamingMeasurable

/-!
# The ping-pong clock estimator

Host `i` sends a ping to host `j`; host `j`'s program handles it and sends a pong back at once.
A `PingPongSample` holds the four stamps: `t1`, `i`'s clock when it sends the ping; `t2`, `j`'s
kernel stamp of the ping; `t3`, `j`'s clock when it sends the pong; `t4`, `i`'s kernel stamp of
the pong. The reply lag `t3 - t2` is `j`'s own measurement of how long it held the ping, so a
sample that a pause of `j`'s program delayed is recognised from its stamps and dropped, and no
bound on the span of an exchange has to be guessed.

## Main results

Clocks have rates within `κ` of one that change by at most `L` per second (`RateBounds`). For an
exchange (`ProbeExchange`), `fwd` and `bwd` are the true one-way delays, `bF ≤ fwd` and `bB ≤ bwd`
the least delays of the two directions, and the hold is the true time from the ping's arrival at
`j` to the pong's departure.

* `pingPong_offsetEst_error_le`: for every exchange, the offset estimate
  `((t2 - t1) - (t4 - t3)) / 2` is within `κ (|fwd| + |bwd|) / 2 + κ |sendJ - sendI|` of
  `C_j - C_i` at the ping's send time plus `(fwd - bwd) / 2`.
  `pingPong_offsetEst_error_le_of_least` measures it against the asymmetry `asymOffset bF bB` of
  the least delays instead, which adds half the excess delay `((fwd - bF) + (bwd - bB)) / 2`.
* `measRtt_mem`: the measured round-trip time `(t4 - t1) - (t3 - t2)` lies within
  `(1 ∓ κ) (fwd + bwd) ∓ 2 κ hold`; `replyLag_mem`: the reply lag lies within `(1 ∓ κ) hold`.
* `selectMinRttPingPong_good`, `minRttPingPong_error_le`: among the samples whose reply lag lies in
  `[0, maxLag]`, one of least measured round-trip time comes from an exchange that is well formed
  with span `pingPongSpan` and has excess delay at most `pingPongExcess`, as soon as the window
  holds one exchange of excess delay at most `ε` and reply lag in `[0, maxLag]`; its offset error
  is `ε / 2 + O(κ (bF + bB + ε + maxLag))`. No exchange needs a bounded span.
* `twoWindowPingPong_error_le`, `twoWindowPingPong_error_le_general`: the two-window extrapolation
  from the samples selected in an older and a newer window is within
  `3 ε* + 3 κ |bF - bB| + 3 L δ² + (21/5) L W²` for windows `[t - 2 W, ·]` and `[t - W, t]`, where
  `ε* = pingPongExcess` and `δ = pingPongSpan`; for a newer window of length `W_win` that starts
  `W_sep` after the older window's exchanges end, the factor on the per-sample error is
  `1 + 2 (1 + κ) W_win / ((1 - κ) W_sep)`.
* `measure_twoWindowPingPong_fail_le`: on any probability space, the estimate is missing or
  outside that bound with probability at most the sum of the probabilities that a window holds no
  clean sample.

## Ping-pong exchanges of the streaming model

* `Draw.pingPongExchange`: the exchange in a draw of `Unisono.Spec.Models.StreamingWorld`;
  `Draw.pingPong_pingPongExchange`: on the clocks of a world built from the draw, its stamps are
  the model's clock readings and kernel stamps (`Draw.stamp`); `Draw.pingPongExchange_hold`: `j`
  holds the ping for exactly the pause backlog of its host when the ping reaches `j`'s kernel.
* `Draw.reaches_eq_add_excessDelay`: every message takes the least delay `Draw.leastDelay` of its
  direction plus `Draw.excessDelay`, the backlogs and jitters it meets.
* `Draw.pingPongExchange_clean_of_quiet`: an exchange sent at the start of an interval in which
  the nine pause, outage, shared-medium storm and channel storm processes of the two hosts and two
  links have no backlog and the six shared jitters stay at most `ε / 8`, whose messages have own
  jitter at most `ε / 8` and are not dropped (`Draw.QuietExchange`), is delivered with no reply lag
  and excess delay at most `ε`. The interval has to contain the exchange and the times at which its
  two messages access the wireless channel (`Draw.channelTime`).
* `Draw.twoWindowPingPong_error_le_of_quiet`: in a world built from a shaped draw, the two-window
  ping-pong estimate exists and is within the bound of `twoWindowPingPong_error_le`, with
  `κ = exp m.clockTolerance - 1` and `L = exp m.clockTolerance * m.driftBound`, as soon as each
  window holds an exchange sent at the start of such an interval.

## How often a slot is quiet

Slots are `(a₀ + 2 k Δ, a₀ + 2 k Δ + 2 Δ]` for `k < K`; the ping of slot `k` is sent at its
midpoint. A slot is quiet (`Draw.QuietSlot`) when the nine pause, outage, and storm processes have
backlog at most `Δ` at its start and do not grow on it, the six jitter counts (`pairCount`) do not
grow on its second half, the six jitter levels shown there (`pairLevel`) and the two messages' own
jitters are at most `ε / 8`, and neither message is dropped; then its exchange is quiet
(`Draw.quietExchange_of_quietSlot`, for `T ≤ Δ`).

* `streaming_no_quiet_pingPong_tail_le`: if every part of a draw is almost everywhere measurable
  and the pause, outage, and storm lengths are sub-exponential with `rate (M - 1) ≤ θ`, no slot is
  quiet with probability at most `quietTail`: a backlog above `β` at `a₀` or more than `S` of
  episode time over the window (`exp (-θ β)` and `exp (λ 2 K Δ (M - 1) - θ S)` per episode
  process), fewer than `r + 1` slots among `n` with small Lindley backlog in which no pause,
  outage, or storm begins, every jitter is redrawn on the first half and none on the second
  (`(1 - slotProb / 2) ^ n 2 ^ r`), and bad fresh draws on `r + 1` such slots
  (`(1 - freshProb) ^ (r + 1)`). The jitter levels of such slots sit at distinct indices of their
  i.i.d. sequences, so conditionally on the episode and count processes their failures are
  independent (`measure_iInter_compl_freshOK_eq`).
* `streaming_twoWindowPingPong_fail_le`: two-window ping-pong tracking on the delivered exchanges
  of two windows of slots (`Draw.pingPongWindow`) misses its bound with probability at most
  `2 quietTail`.

## Jitters that need no redraw, and pings on host `i`'s timer

A slot `(a, a + 2 Δ]` is quiet on its second half (`Draw.QuietWindow`) for a choice `redraw` of
the jitters that must be redrawn when: the nine pause, outage, and storm processes have backlog at
most `Δ` at `a` and do not grow on the slot; each jitter `c` with `redraw c` is not redrawn on the
second half and shows a level at most `ε / 8` there; and every level of each other jitter is at
most `ε / 8`. Then every exchange that starts in the second half, ends by `a + 2 Δ` and has good
messages (`Draw.GoodMessages`: own jitters at most `ε / 8`, neither dropped) is quiet
(`Draw.quietExchange_of_quietWindow`).

* `streaming_no_quiet_window_tail_le`: when every jitter `c` with `redraw c = false` has its level
  law on `(-∞, ε / 8]`, no slot is quiet on its second half with good messages with probability
  at most `quietTailOn`, which is `quietTail` with `slotProbOn` in place of `slotProb`. In
  `slotProbOn` such a jitter has the factor `1`. In `slotProb` it has the factor
  `(1 - exp (-μ Δ)) exp (-μ Δ)` for its redraw rate `μ`, which is `0` when `μ = 0`. So the bound
  also decays for links with a transmit or receive jitter that is never redrawn but always small.
  The message numbers of slot `k` may be any measurable function of host `i`'s clock values
  (offset, log-rate, wander bands) that is injective in `k`, because host `i`'s clock parts are
  independent of the jitter levels, the message jitters and the drops.
* `streaming_no_quiet_clockSched_tail_le`: host `i` pings whenever its clock reads `c₀ + n Ptick`
  for an integer `n`, and numbers the ping and the pong of tick `n` as messages `qI n` and `qJ n`.
  For `κ = exp m.clockTolerance - 1` and `Ptick ≤ (1 - κ) 2 Δ`, the first ticks after the slots'
  midpoints are distinct (`clockMsg_injective`). With probability at least `1 - quietTailOn`, some
  slot gives a quiet interval `[s, s + T]` to every start `s` in its second half with `s + T` at
  most the slot's end, for the messages of its first tick.
* `streaming_twoWindowPingPong_clockSched_fail_le`: two-window ping-pong tracking on the delivered
  exchanges of the ticks whose readings of host `i`'s clock lie in two windows
  (`Draw.tickWindow`) misses the bound of `Draw.twoWindowPingPong_error_le_of_quiet` with
  probability at most `2 quietTailOn`. The first tick after true time `A` fires by
  `A + Ptick / (1 - κ)` (`tickTime_mem`), so its exchange lies in the quiet half when the exchange
  time is `Δ - Ptick / (1 - κ)`.

## A pause-gated median filter of device timestamps

* `pauseGatedMedianEst`: the median of the report residuals over the blocks that the sliding
  envelope gate `pauseGateAccepts` keeps: the residual of a block's handing time exceeds the least
  residual over the last `Wenv + 1` blocks by at most `τ`.
* `backlog_le_of_pauseGate`: for handing times `fifoMax (trueEnd + jit) + backlog`, an accepted
  block has host backlog at most `pauseGateBacklogBound` as soon as a block among its `Wenv`
  predecessors had no backlog and a handing delay at most `δf`.
* `slidingPauseGateMedian_error_le`: for reports biased by `bias * backlog`, the median is within
  `drift + G + Q / 2 + bias * pauseGateBacklogBound` of the target when fewer than half of the
  accepted blocks carry an outlier; `measure_slidingPauseGateMedian_fail_le` bounds the
  probability of failure by that of the deterministic hypotheses plus `C(M, h) p ^ h`.
-/

@[expose] public section

namespace Unisono.Solutions.Optimal.V2

open Unisono.Spec Unisono.Spec.StreamingWorld MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ## Ping-pong samples -/

/-- The four stamps of a ping-pong exchange between hosts `i` and `j`. -/
structure PingPongSample (α : Type*) where
  /-- The send stamp of the ping, on `i`'s clock. -/
  t1 : α
  /-- The kernel arrival stamp of the ping, on `j`'s clock. -/
  t2 : α
  /-- The send stamp of the pong, on `j`'s clock. -/
  t3 : α
  /-- The kernel arrival stamp of the pong, on `i`'s clock. -/
  t4 : α

namespace PingPongSample

variable {α : Type*} [Field α]

/-- How long `j` held the ping before sending the pong, on `j`'s clock: `t3 - t2`. -/
def replyLag (x : PingPongSample α) : α := x.t3 - x.t2

/-- The measured round-trip time: how long `i` waited for the pong minus how long `j` held the
ping, `(t4 - t1) - (t3 - t2)`. -/
def measRtt (x : PingPongSample α) : α := (x.t4 - x.t1) - (x.t3 - x.t2)

/-- The offset estimate of `C_j - C_i`: `((t2 - t1) - (t4 - t3)) / 2`. -/
def offsetEst (x : PingPongSample α) : α := ((x.t2 - x.t1) - (x.t4 - x.t3)) / 2

/-- The midpoint of `i`'s two stamps, on `i`'s clock: `(t1 + t4) / 2`. -/
def midTime (x : PingPongSample α) : α := (x.t1 + x.t4) / 2

/-- The same four stamps as an `ExchangeStamps`. -/
def toStamps (x : PingPongSample α) : ExchangeStamps α := ⟨x.t1, x.t2, x.t3, x.t4⟩

/-- The offset estimate is the offset sample of the stamps. -/
theorem offsetEst_eq (x : PingPongSample α) : x.offsetEst = x.toStamps.offset := by
  simp only [offsetEst, toStamps, ExchangeStamps.offset]
  ring

/-- The measured round-trip time is that of the stamps. -/
theorem measRtt_eq (x : PingPongSample α) : x.measRtt = x.toStamps.rtt := rfl

/-- The midpoint is the time tag of the stamps. -/
theorem midTime_eq (x : PingPongSample α) : x.midTime = x.toStamps.tag := rfl

end PingPongSample

/-! ## The selection and the two-window estimator -/

section Select

variable {α : Type*} [Field α] [LinearOrder α]

/-- Whether a sample's reply lag lies in `[0, maxReplyLag]`. -/
def replyLagOk (maxReplyLag : α) (x : PingPongSample α) : Bool :=
  decide (0 ≤ x.replyLag ∧ x.replyLag ≤ maxReplyLag)

/-- **The ping-pong selection** (`selectMinRttPingPong`): among the samples whose reply lag lies
in `[0, maxReplyLag]`, one of least measured round-trip time; `none` when there is none. -/
def selectMinRttPingPong (maxReplyLag : α) (xs : List (PingPongSample α)) :
    Option (PingPongSample α) :=
  (xs.filter (replyLagOk maxReplyLag)).argmin PingPongSample.measRtt

/-- The selected sample is a sample of the list with an admissible reply lag and the least
measured round-trip time among those. -/
theorem selectMinRttPingPong_spec {maxReplyLag : α} {xs : List (PingPongSample α)}
    {x : PingPongSample α} (h : x ∈ selectMinRttPingPong maxReplyLag xs) :
    x ∈ xs ∧ replyLagOk maxReplyLag x = true
      ∧ ∀ y ∈ xs, replyLagOk maxReplyLag y = true → x.measRtt ≤ y.measRtt := by
  have hmem := List.argmin_mem h
  refine ⟨List.mem_of_mem_filter hmem, (List.mem_filter.1 hmem).2, fun y hy hok => ?_⟩
  exact not_lt.1 (List.not_lt_of_mem_argmin (List.mem_filter.2 ⟨hy, hok⟩) h)

/-- A list with a sample of admissible reply lag has a selected sample. -/
theorem selectMinRttPingPong_isSome {maxReplyLag : α} {xs : List (PingPongSample α)}
    {c : PingPongSample α} (hc : c ∈ xs) (hok : replyLagOk maxReplyLag c = true) :
    ∃ x, selectMinRttPingPong maxReplyLag xs = some x := by
  unfold selectMinRttPingPong
  cases h : (xs.filter (replyLagOk maxReplyLag)).argmin PingPongSample.measRtt with
  | none =>
    exact absurd (List.argmin_eq_none.1 h)
      (List.ne_nil_of_mem (List.mem_filter.2 ⟨hc, hok⟩))
  | some x => exact ⟨x, rfl⟩

/-- **The two-window ping-pong estimator** (`twoWindowPingPongEst`): the offset of `C_j - C_i`
at the reading `now` of `i`'s clock, extrapolated linearly from the samples that
`selectMinRttPingPong` keeps from an older and a newer window; `none` when either window has no
sample of admissible reply lag. -/
def twoWindowPingPongEst (maxReplyLag : α) (oldWindow newWindow : List (PingPongSample α))
    (now : α) : Option α :=
  match selectMinRttPingPong maxReplyLag oldWindow,
    selectMinRttPingPong maxReplyLag newWindow with
  | some o, some n => some (twoWindowOffsetEst o.toStamps n.toStamps now)
  | _, _ => none

/-- Two windows that each hold a sample of admissible reply lag give an estimate. -/
theorem twoWindowPingPongEst_isSome {maxReplyLag : α}
    {oldWindow newWindow : List (PingPongSample α)} {c₁ c₂ : PingPongSample α}
    (hc₁ : c₁ ∈ oldWindow) (hok₁ : replyLagOk maxReplyLag c₁ = true) (hc₂ : c₂ ∈ newWindow)
    (hok₂ : replyLagOk maxReplyLag c₂ = true) (now : α) :
    ∃ v, twoWindowPingPongEst maxReplyLag oldWindow newWindow now = some v := by
  obtain ⟨o, ho⟩ := selectMinRttPingPong_isSome hc₁ hok₁
  obtain ⟨n, hn⟩ := selectMinRttPingPong_isSome hc₂ hok₂
  refine ⟨twoWindowOffsetEst o.toStamps n.toStamps now, ?_⟩
  unfold twoWindowPingPongEst
  rw [ho, hn]

end Select

/-! ## Ping-pong exchanges in true time -/

/-- The ping-pong sample of an exchange in true time, on the clocks `Ci` of `i` and `Cj` of
`j`. -/
def ProbeExchange.pingPong (Ci Cj : Clock) (x : ProbeExchange) : PingPongSample ℝ :=
  ⟨Ci.read x.sendI, Cj.read (x.sendI + x.fwd), Cj.read x.sendJ, Ci.read (x.sendJ + x.bwd)⟩

/-- The ping-pong sample of an exchange carries its stamps. -/
theorem ProbeExchange.toStamps_pingPong (Ci Cj : Clock) (x : ProbeExchange) :
    (x.pingPong Ci Cj).toStamps = x.stamps Ci Cj := rfl

section Bounds

variable {Ci Cj : Clock} {ρi ρj : ℝ → ℝ} {κ L : ℝ}

/-- A clock with rate within `κ` of one advances over `[y, x]` by at least `(1 - κ) (x - y)` and
at most `(1 + κ) (x - y)`. -/
theorem RateBounds.read_sub_mem {C : Clock} {ρ : ℝ → ℝ} (h : RateBounds C ρ κ L) {x y : ℝ}
    (hxy : y ≤ x) :
    (1 - κ) * (x - y) ≤ C.read x - C.read y ∧ C.read x - C.read y ≤ (1 + κ) * (x - y) := by
  have h1 := h.abs_read_sub_sub_le x y
  rw [abs_of_nonneg (sub_nonneg.2 hxy)] at h1
  have h2 := abs_le.1 h1
  constructor <;> nlinarith [h2.1, h2.2]

/-- **The reply lag measures `j`'s hold** (`replyLag_mem`): with `j`'s rate within `κ` of one,
`j`'s reply lag lies between `1 - κ` and `1 + κ` times the true time `j` held the ping. -/
theorem replyLag_mem (hj : RateBounds Cj ρj κ L) {x : ProbeExchange}
    (hhold : x.sendI + x.fwd ≤ x.sendJ) :
    (1 - κ) * (x.sendJ - (x.sendI + x.fwd)) ≤ (x.pingPong Ci Cj).replyLag
      ∧ (x.pingPong Ci Cj).replyLag ≤ (1 + κ) * (x.sendJ - (x.sendI + x.fwd)) :=
  hj.read_sub_mem hhold

/-- A nonnegative reply lag means `j` replied after the ping arrived. -/
theorem hold_nonneg_of_replyLag {x : ProbeExchange} (h : 0 ≤ (x.pingPong Ci Cj).replyLag) :
    x.sendI + x.fwd ≤ x.sendJ := by
  have h' : Cj.read (x.sendI + x.fwd) ≤ Cj.read x.sendJ := by
    have : 0 ≤ Cj.read x.sendJ - Cj.read (x.sendI + x.fwd) := h
    linarith
  exact Cj.strictMono.le_iff_le.1 h'

/-- **The measured round-trip time** (`measRtt_mem`): with both rates within `κ` of one, for an
exchange with nonnegative delays in which `j` holds the ping for `hold ≥ 0`, the measured
round-trip time lies within `(1 ∓ κ) (fwd + bwd) ∓ 2 κ hold`. -/
theorem measRtt_mem (hi : RateBounds Ci ρi κ L) (hj : RateBounds Cj ρj κ L)
    {x : ProbeExchange} (hf : 0 ≤ x.fwd) (hb : 0 ≤ x.bwd) (hhold : x.sendI + x.fwd ≤ x.sendJ) :
    (1 - κ) * (x.fwd + x.bwd) - 2 * κ * (x.sendJ - (x.sendI + x.fwd))
        ≤ (x.pingPong Ci Cj).measRtt
      ∧ (x.pingPong Ci Cj).measRtt
        ≤ (1 + κ) * (x.fwd + x.bwd) + 2 * κ * (x.sendJ - (x.sendI + x.fwd)) := by
  have hI := hi.read_sub_mem (x := x.sendJ + x.bwd) (y := x.sendI) (by linarith)
  have hJ := hj.read_sub_mem hhold
  simp only [ProbeExchange.pingPong, PingPongSample.measRtt]
  constructor <;> nlinarith [hI.1, hI.2, hJ.1, hJ.2]

/-- **The error of one ping-pong sample** (`pingPong_offsetEst_error_le`): with both rates within
`κ` of one, the offset estimate of any exchange misses `C_j - C_i` at the ping's send time plus
half the difference of the one-way delays by at most `κ (|fwd| + |bwd|) / 2 + κ |sendJ - sendI|`.
No condition on the exchange is needed. -/
theorem pingPong_offsetEst_error_le (hi : RateBounds Ci ρi κ L) (hj : RateBounds Cj ρj κ L)
    (x : ProbeExchange) :
    |(x.pingPong Ci Cj).offsetEst - (Cj.read x.sendI - Ci.read x.sendI) - (x.fwd - x.bwd) / 2|
      ≤ κ * (|x.fwd| + |x.bwd|) / 2 + κ * |x.sendJ - x.sendI| := by
  have h1 := hj.abs_read_sub_sub_le (x.sendI + x.fwd) x.sendI
  have h2 := hj.abs_read_sub_sub_le x.sendJ x.sendI
  have h3 := hi.abs_read_sub_sub_le (x.sendJ + x.bwd) x.sendJ
  have h4 := hi.abs_read_sub_sub_le x.sendJ x.sendI
  rw [show x.sendI + x.fwd - x.sendI = x.fwd by ring] at h1
  rw [show x.sendJ + x.bwd - x.sendJ = x.bwd by ring] at h3
  have e : (x.pingPong Ci Cj).offsetEst - (Cj.read x.sendI - Ci.read x.sendI)
      - (x.fwd - x.bwd) / 2
      = ((Cj.read (x.sendI + x.fwd) - Cj.read x.sendI - x.fwd)
        + (Cj.read x.sendJ - Cj.read x.sendI - (x.sendJ - x.sendI))
        - (Ci.read (x.sendJ + x.bwd) - Ci.read x.sendJ - x.bwd)
        - (Ci.read x.sendJ - Ci.read x.sendI - (x.sendJ - x.sendI))) / 2 := by
    simp only [ProbeExchange.pingPong, PingPongSample.offsetEst]
    ring
  rw [e, abs_div, abs_two, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  have ha := abs_le.1 h1
  have hb := abs_le.1 h2
  have hc := abs_le.1 h3
  have hd := abs_le.1 h4
  rw [abs_le]
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2, hd.1, hd.2]

/-- **The error of one ping-pong sample against the least delays**
(`pingPong_offsetEst_error_le_of_least`): if an exchange takes at least the least delays
`bF ≥ 0` forward and `bB ≥ 0` backward and `j` replies after the ping arrives, the offset
estimate misses `C_j - C_i` at the ping's send time, corrected by the asymmetry
`asymOffset bF bB` of the least delays, by at most half the total excess delay
`((fwd - bF) + (bwd - bB)) / 2` plus `κ (fwd + bwd) / 2 + κ (sendJ - sendI)`. -/
theorem pingPong_offsetEst_error_le_of_least (hi : RateBounds Ci ρi κ L)
    (hj : RateBounds Cj ρj κ L) {x : ProbeExchange} {bF bB : ℝ} (hF : bF ≤ x.fwd)
    (hB : bB ≤ x.bwd) (hbF : 0 ≤ bF) (hbB : 0 ≤ bB) (hhold : x.sendI + x.fwd ≤ x.sendJ) :
    |(x.pingPong Ci Cj).offsetEst - (Cj.read x.sendI - Ci.read x.sendI - asymOffset bF bB)|
      ≤ ((x.fwd - bF) + (x.bwd - bB)) / 2 + κ * (x.fwd + x.bwd) / 2
        + κ * (x.sendJ - x.sendI) := by
  have h := pingPong_offsetEst_error_le hi hj x
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ x.fwd),
    abs_of_nonneg (by linarith : (0 : ℝ) ≤ x.bwd),
    abs_of_nonneg (by linarith : (0 : ℝ) ≤ x.sendJ - x.sendI)] at h
  have ha := abs_le.1 h
  unfold asymOffset
  rw [abs_le]
  constructor <;> linarith [ha.1, ha.2]

end Bounds

/-! ## The selected sample -/

/-- The bound on the excess delay of the selected sample: for least delays `bF`, `bB`, a clean
sample of excess delay at most `ε`, and reply lags at most `maxLag`,
`((1 + κ) ε + 2 κ (bF + bB) + 4 κ maxLag / (1 - κ)) / (1 - κ)`. -/
noncomputable def pingPongExcess (κ bF bB ε maxLag : ℝ) : ℝ :=
  ((1 + κ) * ε + 2 * κ * (bF + bB) + 4 * κ * maxLag / (1 - κ)) / (1 - κ)

/-- The bound on the span of the selected sample:
`bF + bB + pingPongExcess + maxLag / (1 - κ)`. -/
noncomputable def pingPongSpan (κ bF bB ε maxLag : ℝ) : ℝ :=
  bF + bB + pingPongExcess κ bF bB ε maxLag + maxLag / (1 - κ)

section Selected

variable {Ci Cj : Clock} {ρi ρj : ℝ → ℝ} {κ L : ℝ}

/-- **The selected sample is short and nearly clean** (`selectMinRttPingPong_good`). Let every
exchange of a window take at least the least delays `bF ≥ 0` forward and `bB ≥ 0` backward, and
let one exchange of the window have total excess delay at most `ε` and a reply lag in
`[0, maxLag]`. For clocks with rates within `κ < 1` of one, the sample that
`selectMinRttPingPong maxLag` keeps is that of an exchange `y` of the window that is well formed
with span `pingPongSpan κ bF bB ε maxLag` and whose delays differ from the least delays in their
difference by at most `pingPongExcess κ bF bB ε maxLag`. No exchange of the window needs a bounded
span. -/
theorem selectMinRttPingPong_good (hi : RateBounds Ci ρi κ L) (hj : RateBounds Cj ρj κ L)
    (hκ : κ < 1) {w : List ProbeExchange} {bF bB ε maxLag : ℝ}
    (hleast : ∀ x ∈ w, bF ≤ x.fwd ∧ bB ≤ x.bwd) (hbF : 0 ≤ bF) (hbB : 0 ≤ bB)
    (hclean : ∃ c ∈ w, (c.fwd - bF) + (c.bwd - bB) ≤ ε
      ∧ replyLagOk maxLag (c.pingPong Ci Cj) = true)
    {xs : PingPongSample ℝ}
    (hsel : selectMinRttPingPong maxLag (w.map (·.pingPong Ci Cj)) = some xs) :
    ∃ y ∈ w, y.pingPong Ci Cj = xs ∧ y.WellFormed (pingPongSpan κ bF bB ε maxLag)
      ∧ |(y.fwd - y.bwd) - (bF - bB)| ≤ pingPongExcess κ bF bB ε maxLag := by
  have hκ0 := hi.kappa_nonneg
  have hu : 0 < 1 - κ := by linarith
  obtain ⟨hxs, hok, hmin⟩ := selectMinRttPingPong_spec (Option.mem_def.2 hsel)
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hxs
  obtain ⟨c, hc, hcε, hcok⟩ := hclean
  have hle := hmin _ (List.mem_map.2 ⟨c, hc, rfl⟩) hcok
  have hok' : 0 ≤ (y.pingPong Ci Cj).replyLag ∧ (y.pingPong Ci Cj).replyLag ≤ maxLag := by
    simpa [replyLagOk] using hok
  have hcok' : 0 ≤ (c.pingPong Ci Cj).replyLag ∧ (c.pingPong Ci Cj).replyLag ≤ maxLag := by
    simpa [replyLagOk] using hcok
  have hyl := hleast y hy
  have hcl := hleast c hc
  have hholdy := hold_nonneg_of_replyLag hok'.1
  have hholdc := hold_nonneg_of_replyLag hcok'.1
  have hlagy := replyLag_mem (Ci := Ci) hj hholdy
  have hlagc := replyLag_mem (Ci := Ci) hj hholdc
  have hHy : y.sendJ - (y.sendI + y.fwd) ≤ maxLag / (1 - κ) := by
    rw [le_div_iff₀ hu]
    nlinarith [hlagy.1, hok'.2]
  have hHc : c.sendJ - (c.sendI + c.fwd) ≤ maxLag / (1 - κ) := by
    rw [le_div_iff₀ hu]
    nlinarith [hlagc.1, hcok'.2]
  have hmy := measRtt_mem hi hj (by linarith [hyl.1]) (by linarith [hyl.2]) hholdy
  have hmc := measRtt_mem hi hj (by linarith [hcl.1]) (by linarith [hcl.2]) hholdc
  -- The selected exchange's delays against the clean one's.
  have hsum : (1 - κ) * (y.fwd + y.bwd)
      ≤ (1 + κ) * (bF + bB + ε) + 4 * κ * (maxLag / (1 - κ)) := by
    have h1 : κ * (y.sendJ - (y.sendI + y.fwd)) ≤ κ * (maxLag / (1 - κ)) :=
      mul_le_mul_of_nonneg_left hHy hκ0
    have h2 : κ * (c.sendJ - (c.sendI + c.fwd)) ≤ κ * (maxLag / (1 - κ)) :=
      mul_le_mul_of_nonneg_left hHc hκ0
    have h3 : (1 + κ) * (c.fwd + c.bwd) ≤ (1 + κ) * (bF + bB + ε) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith [hmy.1, hmc.2, hle]
  have hexc : y.fwd + y.bwd - (bF + bB) ≤ pingPongExcess κ bF bB ε maxLag := by
    unfold pingPongExcess
    rw [le_div_iff₀ hu]
    have e : 4 * κ * maxLag / (1 - κ) = 4 * κ * (maxLag / (1 - κ)) := by ring
    rw [e]
    nlinarith [hsum]
  refine ⟨y, hy, rfl, ⟨by linarith [hyl.1], by linarith [hyl.2], hholdy, ?_⟩, ?_⟩
  · unfold pingPongSpan
    linarith
  · rw [abs_le]
    constructor <;> linarith [hyl.1, hyl.2]

/-- **The error of the selected sample** (`minRttPingPong_error_le`): under the hypotheses of
`selectMinRttPingPong_good`, the offset estimate of the selected sample misses `C_j - C_i` at its
ping's send time, corrected by the asymmetry `asymOffset bF bB` of the least delays, by at most
`pingPongExcess / 2 + 3 κ pingPongSpan / 2`, which is `ε / 2 + O(κ (bF + bB + ε + maxLag))`. -/
theorem minRttPingPong_error_le (hi : RateBounds Ci ρi κ L) (hj : RateBounds Cj ρj κ L)
    (hκ : κ < 1) {w : List ProbeExchange} {bF bB ε maxLag : ℝ}
    (hleast : ∀ x ∈ w, bF ≤ x.fwd ∧ bB ≤ x.bwd) (hbF : 0 ≤ bF) (hbB : 0 ≤ bB)
    (hclean : ∃ c ∈ w, (c.fwd - bF) + (c.bwd - bB) ≤ ε
      ∧ replyLagOk maxLag (c.pingPong Ci Cj) = true)
    {xs : PingPongSample ℝ}
    (hsel : selectMinRttPingPong maxLag (w.map (·.pingPong Ci Cj)) = some xs) :
    ∃ y ∈ w, y.pingPong Ci Cj = xs
      ∧ |xs.offsetEst - (Cj.read y.sendI - Ci.read y.sendI - asymOffset bF bB)|
        ≤ pingPongExcess κ bF bB ε maxLag / 2
          + 3 * κ * pingPongSpan κ bF bB ε maxLag / 2 := by
  have hκ0 := hi.kappa_nonneg
  obtain ⟨y, hy, rfl, hwf, hasym⟩ :=
    selectMinRttPingPong_good hi hj hκ hleast hbF hbB hclean hsel
  refine ⟨y, hy, rfl, ?_⟩
  have h1 := pingPong_offsetEst_error_le hi hj y
  rw [abs_of_nonneg hwf.fwd_nonneg, abs_of_nonneg hwf.bwd_nonneg,
    abs_of_nonneg (by linarith [hwf.reply_after, hwf.fwd_nonneg] : (0 : ℝ) ≤ y.sendJ - y.sendI)]
    at h1
  have hspan := hwf.span_le
  have hF : y.fwd + y.bwd ≤ pingPongSpan κ bF bB ε maxLag := by
    linarith [hwf.reply_after]
  have hS : y.sendJ - y.sendI ≤ pingPongSpan κ bF bB ε maxLag := by
    linarith [hwf.bwd_nonneg]
  have hk1 : κ * (y.fwd + y.bwd) ≤ κ * pingPongSpan κ bF bB ε maxLag :=
    mul_le_mul_of_nonneg_left hF hκ0
  have hk2 : κ * (y.sendJ - y.sendI) ≤ κ * pingPongSpan κ bF bB ε maxLag :=
    mul_le_mul_of_nonneg_left hS hκ0
  have ha := abs_le.1 h1
  have hb := abs_le.1 hasym
  unfold asymOffset
  rw [abs_le]
  constructor <;> nlinarith [ha.1, ha.2, hb.1, hb.2]

/-- The two-window ping-pong estimate is the two-window offset estimate of the stamps of an
exchange `y₁` of the older window and an exchange `y₂` of the newer window that are well formed
with span `pingPongSpan` and have excess delay at most `pingPongExcess`, under the hypotheses of
`selectMinRttPingPong_good` on each window. -/
theorem twoWindowPingPongEst_spec (hi : RateBounds Ci ρi κ L) (hj : RateBounds Cj ρj κ L)
    (hκ : κ < 1) {w₁ w₂ : List ProbeExchange} {bF bB ε maxLag : ℝ}
    (hleast : ∀ x ∈ w₁ ++ w₂, bF ≤ x.fwd ∧ bB ≤ x.bwd) (hbF : 0 ≤ bF) (hbB : 0 ≤ bB)
    (hclean₁ : ∃ c ∈ w₁, (c.fwd - bF) + (c.bwd - bB) ≤ ε
      ∧ replyLagOk maxLag (c.pingPong Ci Cj) = true)
    (hclean₂ : ∃ c ∈ w₂, (c.fwd - bF) + (c.bwd - bB) ≤ ε
      ∧ replyLagOk maxLag (c.pingPong Ci Cj) = true) {now v : ℝ}
    (hv : twoWindowPingPongEst maxLag (w₁.map (·.pingPong Ci Cj)) (w₂.map (·.pingPong Ci Cj))
      now = some v) :
    ∃ y₁ ∈ w₁, ∃ y₂ ∈ w₂, y₁.WellFormed (pingPongSpan κ bF bB ε maxLag)
      ∧ y₂.WellFormed (pingPongSpan κ bF bB ε maxLag)
      ∧ |(y₁.fwd - y₁.bwd) - (bF - bB)| ≤ pingPongExcess κ bF bB ε maxLag
      ∧ |(y₂.fwd - y₂.bwd) - (bF - bB)| ≤ pingPongExcess κ bF bB ε maxLag
      ∧ twoWindowOffsetEst (y₁.stamps Ci Cj) (y₂.stamps Ci Cj) now = v := by
  have hl₁ : ∀ x ∈ w₁, bF ≤ x.fwd ∧ bB ≤ x.bwd := fun x hx =>
    hleast x (List.mem_append_left _ hx)
  have hl₂ : ∀ x ∈ w₂, bF ≤ x.fwd ∧ bB ≤ x.bwd := fun x hx =>
    hleast x (List.mem_append_right _ hx)
  unfold twoWindowPingPongEst at hv
  cases hs₁ : selectMinRttPingPong maxLag (w₁.map (·.pingPong Ci Cj)) with
  | none => rw [hs₁] at hv; exact absurd hv (by simp)
  | some o =>
    cases hs₂ : selectMinRttPingPong maxLag (w₂.map (·.pingPong Ci Cj)) with
    | none => rw [hs₁, hs₂] at hv; exact absurd hv (by simp)
    | some n =>
      rw [hs₁, hs₂] at hv
      have hv' : twoWindowOffsetEst o.toStamps n.toStamps now = v := by
        simpa using hv
      obtain ⟨y₁, hy₁, rfl, hwf₁, he₁⟩ :=
        selectMinRttPingPong_good hi hj hκ hl₁ hbF hbB hclean₁ hs₁
      obtain ⟨y₂, hy₂, rfl, hwf₂, he₂⟩ :=
        selectMinRttPingPong_good hi hj hκ hl₂ hbF hbB hclean₂ hs₂
      exact ⟨y₁, hy₁, y₂, hy₂, hwf₁, hwf₂, he₁, he₂, hv'⟩

/-- **Two-window ping-pong tracking** (`twoWindowPingPong_error_le`). For clocks with rates within
`κ ≤ 1/100` of one that change by at most `L` per second, let each of two windows of exchanges
contain one exchange of total excess delay at most `ε` and reply lag in `[0, maxLag]`, let every
exchange take at least the least delays `bF, bB ≥ 0`, and let the send times satisfy: those of
the older window are at least `t - 2 W`; each of them plus `δ + W / 2` is at most each send time
of the newer window; those of the newer window are at least `t - W` and at most `t - δ`, where
`δ = pingPongSpan κ bF bB ε maxLag`. Then the two-window ping-pong estimate at `i`'s reading of
`t` is within `3 ε* + 3 κ |bF - bB| + 3 L δ² + (21/5) L W²` of
`C_j(t) - C_i(t) - asymOffset bF bB`, with `ε* = pingPongExcess κ bF bB ε maxLag`. Nothing bounds
the spans of the other exchanges. -/
theorem twoWindowPingPong_error_le (hi : RateBounds Ci ρi κ L) (hj : RateBounds Cj ρj κ L)
    (hκ : κ ≤ 1 / 100) {w₁ w₂ : List ProbeExchange} {bF bB ε maxLag W t : ℝ}
    (hleast : ∀ x ∈ w₁ ++ w₂, bF ≤ x.fwd ∧ bB ≤ x.bwd) (hbF : 0 ≤ bF) (hbB : 0 ≤ bB)
    (hclean₁ : ∃ c ∈ w₁, (c.fwd - bF) + (c.bwd - bB) ≤ ε
      ∧ replyLagOk maxLag (c.pingPong Ci Cj) = true)
    (hclean₂ : ∃ c ∈ w₂, (c.fwd - bF) + (c.bwd - bB) ≤ ε
      ∧ replyLagOk maxLag (c.pingPong Ci Cj) = true)
    (hW : 0 < W) (h₁ : ∀ x ∈ w₁, t - 2 * W ≤ x.sendI)
    (hsep : ∀ x ∈ w₁, ∀ y ∈ w₂, x.sendI + pingPongSpan κ bF bB ε maxLag + W / 2 ≤ y.sendI)
    (h₂ : ∀ y ∈ w₂, t - W ≤ y.sendI ∧ y.sendI + pingPongSpan κ bF bB ε maxLag ≤ t) {v : ℝ}
    (hv : twoWindowPingPongEst maxLag (w₁.map (·.pingPong Ci Cj)) (w₂.map (·.pingPong Ci Cj))
      (Ci.read t) = some v) :
    |v - (Cj.read t - Ci.read t - asymOffset bF bB)|
      ≤ 3 * pingPongExcess κ bF bB ε maxLag + 3 * κ * |bF - bB|
        + 3 * L * pingPongSpan κ bF bB ε maxLag ^ 2 + 21 / 5 * L * W ^ 2 := by
  obtain ⟨y₁, hy₁, y₂, hy₂, hwf₁, hwf₂, he₁, he₂, rfl⟩ :=
    twoWindowPingPongEst_spec hi hj (by linarith) hleast hbF hbB hclean₁ hclean₂ hv
  have hsep' : y₁.sendJ + y₁.bwd + W / 2 ≤ y₂.sendI := by
    have := hsep y₁ hy₁ y₂ hy₂
    linarith [hwf₁.span_le]
  have hend : y₂.sendJ + y₂.bwd ≤ t := by
    linarith [hwf₂.span_le, (h₂ y₂ hy₂).2]
  exact twoWindowOffsetEst_error_le_of_gap hi hj hκ hwf₁ hwf₂ he₁ he₂ hW (h₁ y₁ hy₁) hsep'
    (h₂ y₂ hy₂).1 hend

/-- **Two-window ping-pong tracking with general window geometry**
(`twoWindowPingPong_error_le_general`). Under the hypotheses of `selectMinRttPingPong_good` on
each of two windows, with `δ = pingPongSpan κ bF bB ε maxLag` and
`ε* = pingPongExcess κ bF bB ε maxLag`, let the send times of the newer window lie in
`[t - W_win, t - δ]`, and let every send time of the older window be at least `t - T_old` and,
plus `δ + W_sep` with `W_sep > 0`, at most every send time of the newer window. Then the two-window
estimate at `i`'s reading of `t` is within
`(1 + 2 (1 + κ) W_win / ((1 - κ) W_sep)) (ε* / 2 + κ (|bF - bB| + ε*) / 2 + L δ² / (2 (1 - κ)))
+ 2 L W_win T_old (1 + 2 κ) / (1 - κ)` of `C_j(t) - C_i(t) - asymOffset bF bB`. -/
theorem twoWindowPingPong_error_le_general (hi : RateBounds Ci ρi κ L)
    (hj : RateBounds Cj ρj κ L) (hκ : κ < 1) {w₁ w₂ : List ProbeExchange}
    {bF bB ε maxLag Wwin Wsep Told t : ℝ}
    (hleast : ∀ x ∈ w₁ ++ w₂, bF ≤ x.fwd ∧ bB ≤ x.bwd) (hbF : 0 ≤ bF) (hbB : 0 ≤ bB)
    (hclean₁ : ∃ c ∈ w₁, (c.fwd - bF) + (c.bwd - bB) ≤ ε
      ∧ replyLagOk maxLag (c.pingPong Ci Cj) = true)
    (hclean₂ : ∃ c ∈ w₂, (c.fwd - bF) + (c.bwd - bB) ≤ ε
      ∧ replyLagOk maxLag (c.pingPong Ci Cj) = true)
    (hWsep : 0 < Wsep) (h₁ : ∀ x ∈ w₁, t - Told ≤ x.sendI)
    (hsep : ∀ x ∈ w₁, ∀ y ∈ w₂, x.sendI + pingPongSpan κ bF bB ε maxLag + Wsep ≤ y.sendI)
    (h₂ : ∀ y ∈ w₂, t - Wwin ≤ y.sendI ∧ y.sendI + pingPongSpan κ bF bB ε maxLag ≤ t) {v : ℝ}
    (hv : twoWindowPingPongEst maxLag (w₁.map (·.pingPong Ci Cj)) (w₂.map (·.pingPong Ci Cj))
      (Ci.read t) = some v) :
    |v - (Cj.read t - Ci.read t - asymOffset bF bB)|
      ≤ (1 + 2 * ((1 + κ) * Wwin / ((1 - κ) * Wsep)))
          * (pingPongExcess κ bF bB ε maxLag / 2
            + κ * (|bF - bB| + pingPongExcess κ bF bB ε maxLag) / 2
            + L * pingPongSpan κ bF bB ε maxLag ^ 2 / (2 * (1 - κ)))
        + 2 * L * Wwin * Told * (1 + 2 * κ) / (1 - κ) := by
  have hL := hi.drift_nonneg
  have hκ0 := hi.kappa_nonneg
  have h1κ : 0 < 1 - κ := by linarith
  obtain ⟨y₁, hy₁, y₂, hy₂, hwf₁, hwf₂, he₁, he₂, rfl⟩ :=
    twoWindowPingPongEst_spec hi hj hκ hleast hbF hbB hclean₁ hclean₂ hv
  have hδ₁ := hwf₁.span_le
  have hδ₂ := hwf₂.span_le
  have hr₁ := hwf₁.reply_after
  have hr₂ := hwf₂.reply_after
  have hf₁ := hwf₁.fwd_nonneg
  have hb₁ := hwf₁.bwd_nonneg
  have hf₂ := hwf₂.fwd_nonneg
  have hb₂ := hwf₂.bwd_nonneg
  have hs := hsep y₁ hy₁ y₂ hy₂
  have hw₂ := h₂ y₂ hy₂
  have hw₁ := h₁ y₁ hy₁
  have hgap : Wsep ≤ y₂.sendI - (y₁.sendJ + y₁.bwd) := by linarith
  have hend : y₂.sendJ + y₂.bwd ≤ t := by linarith
  have hgen := twoWindowOffsetEst_error_le_general hi hj hκ hwf₁ hwf₂ he₁ he₂
    (by linarith : y₁.sendJ + y₁.bwd < y₂.sendI) hend
  have hA0 : 0 ≤ t - y₂.sendI := by linarith
  have hA : t - y₂.sendI ≤ Wwin := by linarith
  have hB0 : 0 ≤ t - y₁.sendI := by linarith
  have hB : t - y₁.sendI ≤ Told := by linarith
  have hWwin : 0 ≤ Wwin := hA0.trans hA
  have hε0 : 0 ≤ pingPongExcess κ bF bB ε maxLag := (abs_nonneg _).trans he₁
  have hη : 0 ≤ pingPongExcess κ bF bB ε maxLag / 2
      + κ * (|bF - bB| + pingPongExcess κ bF bB ε maxLag) / 2
      + L * pingPongSpan κ bF bB ε maxLag ^ 2 / (2 * (1 - κ)) := by positivity
  have hfac : (1 + κ) * (t - y₂.sendI) / ((1 - κ) * (y₂.sendI - (y₁.sendJ + y₁.bwd)))
      ≤ (1 + κ) * Wwin / ((1 - κ) * Wsep) :=
    div_le_div₀ (by positivity) (by gcongr) (by positivity) (by gcongr)
  have hlast : 2 * L * (t - y₂.sendI) * (t - y₁.sendI) * (1 + 2 * κ) / (1 - κ)
      ≤ 2 * L * Wwin * Told * (1 + 2 * κ) / (1 - κ) := by
    apply div_le_div_of_nonneg_right _ h1κ.le
    have h3 : (t - y₂.sendI) * (t - y₁.sendI) ≤ Wwin * Told := mul_le_mul hA hB hB0 hWwin
    have h4 : 0 ≤ 2 * L * (1 + 2 * κ) := by positivity
    calc 2 * L * (t - y₂.sendI) * (t - y₁.sendI) * (1 + 2 * κ)
        = (2 * L * (1 + 2 * κ)) * ((t - y₂.sendI) * (t - y₁.sendI)) := by ring
      _ ≤ (2 * L * (1 + 2 * κ)) * (Wwin * Told) := mul_le_mul_of_nonneg_left h3 h4
      _ = 2 * L * Wwin * Told * (1 + 2 * κ) := by ring
  exact hgen.trans (add_le_add (mul_le_mul_of_nonneg_right (by linarith) hη) hlast)

end Selected

/-! ## The probability of failure -/

/-- **Two-window ping-pong tracking fails only without clean samples**
(`measure_twoWindowPingPong_fail_le`). Let the clocks, the windows of exchanges and the least
delays depend on the outcome `ω` of a measure space, and let every outcome satisfy the hypotheses
of `twoWindowPingPong_error_le` other than the existence of clean samples. Then the outcomes where
the two-window estimate at `i`'s reading of `t` is missing or misses
`C_j(t) - C_i(t) - asymOffset bF bB` by more than the bound of `twoWindowPingPong_error_le` have
measure at most the sum of the measures of the outcomes where a window holds no exchange of excess
delay at most `ε` and reply lag in `[0, maxLag]`. No measurability is needed. -/
theorem measure_twoWindowPingPong_fail_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {Ci Cj : Ω → Clock} {ρi ρj : Ω → ℝ → ℝ} {κ L : ℝ}
    (hi : ∀ ω, RateBounds (Ci ω) (ρi ω) κ L) (hj : ∀ ω, RateBounds (Cj ω) (ρj ω) κ L)
    (hκ : κ ≤ 1 / 100) {w₁ w₂ : Ω → List ProbeExchange} {bF bB : Ω → ℝ} {ε maxLag W t : ℝ}
    (hleast : ∀ ω, ∀ x ∈ w₁ ω ++ w₂ ω, bF ω ≤ x.fwd ∧ bB ω ≤ x.bwd)
    (hbF : ∀ ω, 0 ≤ bF ω) (hbB : ∀ ω, 0 ≤ bB ω) (hW : 0 < W)
    (h₁ : ∀ ω, ∀ x ∈ w₁ ω, t - 2 * W ≤ x.sendI)
    (hsep : ∀ ω, ∀ x ∈ w₁ ω, ∀ y ∈ w₂ ω,
      x.sendI + pingPongSpan κ (bF ω) (bB ω) ε maxLag + W / 2 ≤ y.sendI)
    (h₂ : ∀ ω, ∀ y ∈ w₂ ω,
      t - W ≤ y.sendI ∧ y.sendI + pingPongSpan κ (bF ω) (bB ω) ε maxLag ≤ t) :
    P {ω | ¬ ∃ v, twoWindowPingPongEst maxLag ((w₁ ω).map (·.pingPong (Ci ω) (Cj ω)))
          ((w₂ ω).map (·.pingPong (Ci ω) (Cj ω))) ((Ci ω).read t) = some v
        ∧ |v - ((Cj ω).read t - (Ci ω).read t - asymOffset (bF ω) (bB ω))|
          ≤ 3 * pingPongExcess κ (bF ω) (bB ω) ε maxLag + 3 * κ * |bF ω - bB ω|
            + 3 * L * pingPongSpan κ (bF ω) (bB ω) ε maxLag ^ 2 + 21 / 5 * L * W ^ 2}
      ≤ P {ω | ¬ ∃ c ∈ w₁ ω, (c.fwd - bF ω) + (c.bwd - bB ω) ≤ ε
            ∧ replyLagOk maxLag (c.pingPong (Ci ω) (Cj ω)) = true}
        + P {ω | ¬ ∃ c ∈ w₂ ω, (c.fwd - bF ω) + (c.bwd - bB ω) ≤ ε
            ∧ replyLagOk maxLag (c.pingPong (Ci ω) (Cj ω)) = true} := by
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  by_contra hno
  rw [Set.mem_union, not_or] at hno
  have hc₁ := not_not.1 hno.1
  have hc₂ := not_not.1 hno.2
  apply hω
  obtain ⟨c₁, hc₁m, -, hok₁⟩ := hc₁
  obtain ⟨c₂, hc₂m, -, hok₂⟩ := hc₂
  obtain ⟨v, hv⟩ := twoWindowPingPongEst_isSome (List.mem_map.2 ⟨c₁, hc₁m, rfl⟩) hok₁
    (List.mem_map.2 ⟨c₂, hc₂m, rfl⟩) hok₂ ((Ci ω).read t)
  exact ⟨v, hv, twoWindowPingPong_error_le (hi ω) (hj ω) hκ (hleast ω) (hbF ω) (hbB ω)
    (not_not.1 hno.1) (not_not.1 hno.2) hW (h₁ ω) (hsep ω) (h₂ ω) hv⟩

/-! ## Ping-pong exchanges of the streaming model -/

section Streaming

variable {H : Type} {R : ℕ} {m : Told H R} {f : Member m} {d : Draw H R}

/-- **The ping-pong exchange of a draw** (`Draw.pingPongExchange`). Host `i` sends its `q`-th
message to `j` at true time `s`; host `j`'s program handles it at `d.observed f i j s q` and at
once sends its `q'`-th message to `i`. -/
noncomputable def Draw.pingPongExchange (d : Draw H R) (f : Member m) (i j : H) (s : ℝ)
    (q q' : ℕ) : ProbeExchange where
  sendI := s
  fwd := d.reaches f i j s q - s
  sendJ := d.observed f i j s q
  bwd := d.reaches f j i (d.observed f i j s q) q' - d.observed f i j s q

/-- **The stamps of a ping-pong exchange of the model** (`Draw.pingPong_pingPongExchange`). On
the clocks of a world built from the draw, the four stamps of `Draw.pingPongExchange` are `i`'s
clock at the ping's send time, `j`'s kernel stamp of the ping (`Draw.stamp`), `j`'s clock when
its program handles the ping, and `i`'s kernel stamp of the pong. -/
theorem Draw.pingPong_pingPongExchange {w : World H R} (hw : Devices m f d w) (i j : H)
    (s : ℝ) (q q' : ℕ) :
    (Draw.pingPongExchange d f i j s q q').pingPong (w.clock i) (w.clock j)
      = ⟨(w.clock i).read s, d.stamp f i j s q, (w.clock j).read (d.observed f i j s q),
        d.stamp f j i (d.observed f i j s q) q'⟩ := by
  have h1 : s + (d.reaches f i j s q - s) = d.reaches f i j s q := by ring
  have h2 : d.observed f i j s q
      + (d.reaches f j i (d.observed f i j s q) q' - d.observed f i j s q)
      = d.reaches f j i (d.observed f i j s q) q' := by ring
  simp only [ProbeExchange.pingPong, Draw.pingPongExchange, h1, h2, Draw.stamp, hw.clock]

/-- In a ping-pong exchange of the model, `j` holds the ping for exactly the pause backlog of its
host when the ping reaches `j`'s kernel. -/
theorem Draw.pingPongExchange_hold (i j : H) (s : ℝ) (q q' : ℕ) :
    (Draw.pingPongExchange d f i j s q q').sendJ
        - ((Draw.pingPongExchange d f i j s q q').sendI
          + (Draw.pingPongExchange d f i j s q q').fwd)
      = GenerativeWorld.backlog (d.hostPaused j) (d.reaches f i j s q) := by
  simp only [Draw.pingPongExchange, Draw.observed]
  ring

/-- In a ping-pong exchange of the model, `j` replies after the ping reaches it. -/
theorem Draw.pingPongExchange_reply_after (i j : H) (s : ℝ) (q q' : ℕ) :
    (Draw.pingPongExchange d f i j s q q').sendI + (Draw.pingPongExchange d f i j s q q').fwd
      ≤ (Draw.pingPongExchange d f i j s q q').sendJ := by
  have h := Draw.pingPongExchange_hold (d := d) (f := f) i j s q q'
  have := backlog_nonneg (d.hostPaused j) (d.reaches f i j s q)
  linarith

/-- The delay of a message beyond the least delay of its direction: the pause backlog of the
sender's host at the send time, the pause backlog of the link when the message leaves the host,
the contention delays of the shared-medium storm and of the channel storm, the sender's transmit
jitter, the link's own jitter and its amplification by the two storms, the message's own jitter,
and the receiver's receive jitter. -/
noncomputable def Draw.excessDelay (d : Draw H R) (f : Member m) (i j : H) (s : ℝ) (q : ℕ) :
    ℝ :=
  let sb := GenerativeWorld.backlog (d.mediumStorm i) (d.leaves i s)
  let chb := GenerativeWorld.backlog d.channelStorm (d.channelTime f i s)
  GenerativeWorld.backlog (d.hostPaused i) s
    + GenerativeWorld.backlog (d.linkPaused i j) (d.leaves i s)
    + f.stormCoupling i j * sb + f.channelCoupling i j * chb
    + d.txJitter i (d.leaves i s) + d.jitter i j (d.released i j s)
    + (if 0 < sb then f.stormJitterFactor i j else 0) * d.jitter i j (d.released i j s)
    + (if 0 < chb then f.channelJitterFactor i j else 0) * d.jitter i j (d.released i j s)
    + d.pktJitter i j q + d.rxJitter j (d.arrivesAtRx f i j s q)

/-- A message reaches the receiver's kernel after the least delay of its direction plus its
excess delay. -/
theorem Draw.reaches_eq_add_excessDelay (i j : H) (s : ℝ) (q : ℕ) :
    d.reaches f i j s q = s + Draw.leastDelay d f i j + Draw.excessDelay d f i j s q := by
  unfold Draw.excessDelay Draw.leastDelay Draw.reaches Draw.arrivesAtRx Draw.released
    Draw.leaves
  dsimp only
  split_ifs <;> ring

/-- The excess delay of a message in a shaped draw is nonnegative. -/
theorem Draw.excessDelay_nonneg (hd : d.Shaped f) (i j : H) (s : ℝ) (q : ℕ) :
    0 ≤ Draw.excessDelay d f i j s q := by
  unfold Draw.excessDelay
  dsimp only
  have := backlog_nonneg (d.hostPaused i) s
  have := backlog_nonneg (d.linkPaused i j) (d.leaves i s)
  have hsb := backlog_nonneg (d.mediumStorm i) (d.leaves i s)
  have hsc := mul_nonneg (f.stormCoupling_nonneg i j) hsb
  have hchb := backlog_nonneg d.channelStorm (d.channelTime f i s)
  have hcc := mul_nonneg (f.channelCoupling_nonneg i j) hchb
  have := Draw.txJitter_nonneg hd i (d.leaves i s)
  have hj := Draw.jitter_nonneg hd i j (d.released i j s)
  have hsf : 0 ≤ (if 0 < GenerativeWorld.backlog (d.mediumStorm i) (d.leaves i s)
      then f.stormJitterFactor i j else 0) * d.jitter i j (d.released i j s) := by
    split_ifs
    · exact mul_nonneg (f.stormJitterFactor_nonneg i j) hj
    · simp
  have hcf : 0 ≤ (if 0 < GenerativeWorld.backlog d.channelStorm (d.channelTime f i s)
      then f.channelJitterFactor i j else 0) * d.jitter i j (d.released i j s) := by
    split_ifs
    · exact mul_nonneg (f.channelJitterFactor_nonneg i j) hj
    · simp
  have := hd.pktJitter_nonneg i j q
  have := Draw.rxJitter_nonneg hd j (d.arrivesAtRx f i j s q)
  linarith

/-- The ping of a ping-pong exchange of the model takes the least forward delay plus its excess
delay. -/
theorem Draw.pingPongExchange_fwd (i j : H) (s : ℝ) (q q' : ℕ) :
    (Draw.pingPongExchange d f i j s q q').fwd
      = Draw.leastDelay d f i j + Draw.excessDelay d f i j s q := by
  simp only [Draw.pingPongExchange]
  rw [Draw.reaches_eq_add_excessDelay]
  ring

/-- The pong of a ping-pong exchange of the model takes the least backward delay plus its excess
delay. -/
theorem Draw.pingPongExchange_bwd (i j : H) (s : ℝ) (q q' : ℕ) :
    (Draw.pingPongExchange d f i j s q q').bwd
      = Draw.leastDelay d f j i + Draw.excessDelay d f j i (d.observed f i j s q) q' := by
  simp only [Draw.pingPongExchange]
  rw [Draw.reaches_eq_add_excessDelay]
  ring

/-- Every ping-pong exchange of a shaped draw takes at least the least delays of its two
directions. -/
theorem Draw.pingPongExchange_least (hd : d.Shaped f) (i j : H) (s : ℝ) (q q' : ℕ) :
    Draw.leastDelay d f i j ≤ (Draw.pingPongExchange d f i j s q q').fwd
      ∧ Draw.leastDelay d f j i ≤ (Draw.pingPongExchange d f i j s q q').bwd :=
  ⟨Draw.leastDelay_le_reaches_sub hd i j s q,
    Draw.leastDelay_le_reaches_sub hd j i (d.observed f i j s q) q'⟩

/-- A ping-pong exchange of the model in which `j`'s program handles the ping the moment it
reaches `j`'s kernel has reply lag zero, which passes the reply-lag check for every
`maxLag ≥ 0`. -/
theorem Draw.replyLagOk_pingPongExchange {Ci Cj : Clock} {i j : H} {s : ℝ} {q q' : ℕ}
    {maxLag : ℝ} (hmax : 0 ≤ maxLag) (h : d.observed f i j s q = d.reaches f i j s q) :
    replyLagOk maxLag ((Draw.pingPongExchange d f i j s q q').pingPong Ci Cj) = true := by
  have h1 : s + (d.reaches f i j s q - s) = d.reaches f i j s q := by ring
  have e : ((Draw.pingPongExchange d f i j s q q').pingPong Ci Cj).replyLag = 0 := by
    simp only [ProbeExchange.pingPong, PingPongSample.replyLag, Draw.pingPongExchange, h, h1,
      sub_self]
  unfold replyLagOk
  rw [e]
  simp [hmax]

/-- An interval `[s, s + T]` is quiet for the ping-pong exchange of hosts `i` and `j` sent at `s`
with messages `q` and `q'` (`Draw.QuietExchange`): throughout it, the pauses and shared-medium
storms of both hosts, the pauses and outages of both links and the channel storm have no backlog,
and the transmit jitters of both hosts, the own jitters of both links and the receive jitters of
both hosts are at most `ε / 8`; the two messages have own jitter at most `ε / 8` and are not
dropped. -/
structure Draw.QuietExchange (d : Draw H R) (i j : H) (s T ε : ℝ) (q q' : ℕ) : Prop where
  /-- No pause, outage, or storm process that the two messages meet has a backlog. -/
  pause : ∀ u, s ≤ u → u ≤ s + T →
    GenerativeWorld.backlog (d.hostPaused i) u = 0
      ∧ GenerativeWorld.backlog (d.hostPaused j) u = 0
      ∧ GenerativeWorld.backlog (d.linkPaused i j) u = 0
      ∧ GenerativeWorld.backlog (d.linkPaused j i) u = 0
      ∧ GenerativeWorld.backlog (d.outage i j) u = 0
      ∧ GenerativeWorld.backlog (d.outage j i) u = 0
      ∧ GenerativeWorld.backlog (d.mediumStorm i) u = 0
      ∧ GenerativeWorld.backlog (d.mediumStorm j) u = 0
      ∧ GenerativeWorld.backlog d.channelStorm u = 0
  /-- The six shared jitters are at most `ε / 8`. -/
  jitter : ∀ u, s ≤ u → u ≤ s + T →
    d.txJitter i u ≤ ε / 8 ∧ d.txJitter j u ≤ ε / 8 ∧ d.jitter i j u ≤ ε / 8
      ∧ d.jitter j i u ≤ ε / 8 ∧ d.rxJitter i u ≤ ε / 8 ∧ d.rxJitter j u ≤ ε / 8
  /-- The two messages' own jitters are at most `ε / 8`. -/
  pkt : d.pktJitter i j q ≤ ε / 8 ∧ d.pktJitter j i q' ≤ ε / 8
  /-- Neither message is dropped. -/
  drop : d.dropped i j q = false ∧ d.dropped j i q' = false

/-- **A quiet interval gives a clean ping-pong exchange** (`Draw.pingPongExchange_clean_of_quiet`).
In a shaped draw, let `T ≥ bF + bB + ε` for the least delays `bF`, `bB` of the two directions,
and let `[s, s + T]` be quiet for the exchange sent at `s` (`Draw.QuietExchange`). A message that
leaves host `h` at time `u` accesses the wireless channel at `u + Draw.leastDelay d f h m.sender`
(`Draw.channelTime`). Let `T ≥ cI` and `T ≥ bF + ε / 2 + cJ` for the values `cI` and `cJ` of
`Draw.leastDelay d f h m.sender` at `h = i` and at `h = j`, so that both messages access the channel
within the interval (`hTc`). Then neither message is lost, `j`'s program handles the ping the moment
it reaches `j`'s kernel, the pong reaches `i` by `s + T`, and the total excess delay of the exchange
is at most `ε`. -/
theorem Draw.pingPongExchange_clean_of_quiet (hd : d.Shaped f) {i j : H} {s T ε : ℝ}
    {q q' : ℕ} (hε : 0 ≤ ε) (hT : Draw.leastDelay d f i j + Draw.leastDelay d f j i + ε ≤ T)
    (hTc : Draw.leastDelay d f i m.sender ≤ T
      ∧ Draw.leastDelay d f i j + ε / 2 + Draw.leastDelay d f j m.sender ≤ T)
    (hq : Draw.QuietExchange d i j s T ε q q') :
    ¬ d.lost f i j s q ∧ ¬ d.lost f j i (d.observed f i j s q) q'
      ∧ d.observed f i j s q = d.reaches f i j s q
      ∧ (Draw.pingPongExchange d f i j s q q').sendJ
          + (Draw.pingPongExchange d f i j s q q').bwd ≤ s + T
      ∧ ((Draw.pingPongExchange d f i j s q q').fwd - Draw.leastDelay d f i j)
          + ((Draw.pingPongExchange d f i j s q q').bwd - Draw.leastDelay d f j i) ≤ ε := by
  have hF0 := Draw.leastDelay_nonneg hd i j
  have hB0 := Draw.leastDelay_nonneg hd j i
  have hcI0 := Draw.leastDelay_nonneg hd i m.sender
  have hcJ0 := Draw.leastDelay_nonneg hd j m.sender
  obtain ⟨hhi, -, hlij, -, hoij, -, hsi, -, -⟩ := hq.pause s le_rfl (by linarith)
  obtain ⟨htxi, -, hjij, -, -, -⟩ := hq.jitter s le_rfl (by linarith)
  have hpk := hq.pkt
  have hleave : d.leaves i s = s := by rw [Draw.leaves, hhi, add_zero]
  have hrel : d.released i j s = s := by rw [Draw.released, hleave, hlij, add_zero]
  have hci : GenerativeWorld.backlog d.channelStorm (d.channelTime f i s) = 0 := by
    have hct : d.channelTime f i s = s + Draw.leastDelay d f i m.sender := by
      rw [Draw.channelTime, hleave, Draw.leastDelay]
    obtain ⟨-, -, -, -, -, -, -, -, hc⟩ := hq.pause (s + Draw.leastDelay d f i m.sender)
      (by linarith) (by linarith [hTc.1])
    rw [hct, hc]
  have harr : d.arrivesAtRx f i j s q = s + Draw.leastDelay d f i j + d.txJitter i s
      + d.jitter i j s + d.pktJitter i j q := by
    unfold Draw.arrivesAtRx Draw.leastDelay
    dsimp only
    rw [hrel, hleave, hsi, hci]
    simp only [lt_irrefl, ite_false]
    ring
  have htx0 := Draw.txJitter_nonneg hd i s
  have hj0 := Draw.jitter_nonneg hd i j s
  have hp0 := hd.pktJitter_nonneg i j q
  have harr_ge : s ≤ d.arrivesAtRx f i j s q := by linarith
  have harr_le : d.arrivesAtRx f i j s q ≤ s + T := by linarith [hpk.1]
  obtain ⟨-, -, -, -, -, hrxj⟩ := hq.jitter _ harr_ge harr_le
  have hrx0 := Draw.rxJitter_nonneg hd j (d.arrivesAtRx f i j s q)
  have hreach : d.reaches f i j s q
      = d.arrivesAtRx f i j s q + d.rxJitter j (d.arrivesAtRx f i j s q) := rfl
  have ha_ge : s ≤ d.reaches f i j s q := by linarith
  have ha_le : d.reaches f i j s q ≤ s + Draw.leastDelay d f i j + ε / 2 := by
    linarith [hpk.1]
  obtain ⟨-, hhj, -, hlji, -, hoji, -, hsj, -⟩ := hq.pause _ ha_ge (by linarith)
  obtain ⟨-, htxj, -, hjji, -, -⟩ := hq.jitter _ ha_ge (by linarith)
  have hobs : d.observed f i j s q = d.reaches f i j s q := by
    rw [Draw.observed, hhj, add_zero]
  have hleave' : d.leaves j (d.reaches f i j s q) = d.reaches f i j s q := by
    rw [Draw.leaves, hhj, add_zero]
  have hrel' : d.released j i (d.reaches f i j s q) = d.reaches f i j s q := by
    rw [Draw.released, hleave', hlji, add_zero]
  have hcj : GenerativeWorld.backlog d.channelStorm (d.channelTime f j (d.reaches f i j s q))
      = 0 := by
    have hct : d.channelTime f j (d.reaches f i j s q)
        = d.reaches f i j s q + Draw.leastDelay d f j m.sender := by
      rw [Draw.channelTime, hleave', Draw.leastDelay]
    obtain ⟨-, -, -, -, -, -, -, -, hc⟩ := hq.pause
      (d.reaches f i j s q + Draw.leastDelay d f j m.sender) (by linarith) (by linarith [hTc.2])
    rw [hct, hc]
  have harr' : d.arrivesAtRx f j i (d.reaches f i j s q) q'
      = d.reaches f i j s q + Draw.leastDelay d f j i + d.txJitter j (d.reaches f i j s q)
        + d.jitter j i (d.reaches f i j s q) + d.pktJitter j i q' := by
    unfold Draw.arrivesAtRx Draw.leastDelay
    dsimp only
    rw [hrel', hleave', hsj, hcj]
    simp only [lt_irrefl, ite_false]
    ring
  have htx0' := Draw.txJitter_nonneg hd j (d.reaches f i j s q)
  have hj0' := Draw.jitter_nonneg hd j i (d.reaches f i j s q)
  have hp0' := hd.pktJitter_nonneg j i q'
  have harr'_ge : s ≤ d.arrivesAtRx f j i (d.reaches f i j s q) q' := by linarith
  have harr'_le : d.arrivesAtRx f j i (d.reaches f i j s q) q' ≤ s + T := by
    linarith [hpk.2]
  obtain ⟨-, -, -, -, hrxi, -⟩ := hq.jitter _ harr'_ge harr'_le
  have hreach' : d.reaches f j i (d.reaches f i j s q) q'
      = d.arrivesAtRx f j i (d.reaches f i j s q) q'
        + d.rxJitter i (d.arrivesAtRx f j i (d.reaches f i j s q) q') := rfl
  refine ⟨?_, ?_, hobs, ?_, ?_⟩
  · unfold Draw.lost
    rintro (h | h | ⟨h | h, -⟩)
    · rw [hrel, hoij] at h
      exact lt_irrefl _ h
    · rw [hq.drop.1] at h
      exact Bool.false_ne_true h
    · rw [hleave, hsi] at h
      exact lt_irrefl _ h
    · rw [hci] at h
      exact lt_irrefl _ h
  · rw [hobs]
    unfold Draw.lost
    rintro (h | h | ⟨h | h, -⟩)
    · rw [hrel', hoji] at h
      exact lt_irrefl _ h
    · rw [hq.drop.2] at h
      exact Bool.false_ne_true h
    · rw [hleave', hsj] at h
      exact lt_irrefl _ h
    · rw [hcj] at h
      exact lt_irrefl _ h
  · simp only [Draw.pingPongExchange]
    rw [hobs]
    linarith [hpk.2]
  · simp only [Draw.pingPongExchange]
    rw [hobs]
    linarith [hpk.1, hpk.2]

/-- **Two-window ping-pong tracking in the streaming model**
(`Draw.twoWindowPingPong_error_le_of_quiet`). In a world built from a shaped draw, with clock
rate bound `κ = exp m.clockTolerance - 1 ≤ 1/100` and drift bound
`L = exp m.clockTolerance * m.driftBound`, let `w₁` and `w₂` be windows of ping-pong exchanges of
the model between hosts `i` and `j` (for example the delivered ones), each holding an exchange
sent at the start of an interval of length `T ≥ bF + bB + ε` that is quiet for it
(`Draw.QuietExchange`), where `bF`, `bB` are the least delays of the two directions. Let `T` be
long enough for both messages to access the wireless channel in the interval (`hTc`, as in
`Draw.pingPongExchange_clean_of_quiet`), and let the send times satisfy the window geometry of
`twoWindowPingPong_error_le` for `δ = pingPongSpan κ bF bB ε maxLag` with `maxLag ≥ 0`. Then the
two-window ping-pong estimate at `i`'s reading of `t` exists and is within
`3 ε* + 3 κ |bF - bB| + 3 L δ² + (21/5) L W²` of `C_j(t) - C_i(t) - asymOffset bF bB`, with
`ε* = pingPongExcess κ bF bB ε maxLag`. -/
theorem Draw.twoWindowPingPong_error_le_of_quiet {w : World H R} (hw : Devices m f d w)
    (hd : d.Shaped f) (hκ : Real.exp m.clockTolerance - 1 ≤ 1 / 100) {i j : H}
    {w₁ w₂ : List ProbeExchange} {ε maxLag T W t : ℝ} (hε : 0 ≤ ε) (hmax : 0 ≤ maxLag)
    (hT : Draw.leastDelay d f i j + Draw.leastDelay d f j i + ε ≤ T)
    (hTc : Draw.leastDelay d f i m.sender ≤ T
      ∧ Draw.leastDelay d f i j + ε / 2 + Draw.leastDelay d f j m.sender ≤ T)
    (hmodel : ∀ x ∈ w₁ ++ w₂, ∃ s q q', x = Draw.pingPongExchange d f i j s q q')
    (hq₁ : ∃ s q q', Draw.pingPongExchange d f i j s q q' ∈ w₁
      ∧ Draw.QuietExchange d i j s T ε q q')
    (hq₂ : ∃ s q q', Draw.pingPongExchange d f i j s q q' ∈ w₂
      ∧ Draw.QuietExchange d i j s T ε q q')
    (hW : 0 < W) (h₁ : ∀ x ∈ w₁, t - 2 * W ≤ x.sendI)
    (hsep : ∀ x ∈ w₁, ∀ y ∈ w₂, x.sendI
      + pingPongSpan (Real.exp m.clockTolerance - 1) (Draw.leastDelay d f i j)
        (Draw.leastDelay d f j i) ε maxLag + W / 2 ≤ y.sendI)
    (h₂ : ∀ y ∈ w₂, t - W ≤ y.sendI ∧ y.sendI
      + pingPongSpan (Real.exp m.clockTolerance - 1) (Draw.leastDelay d f i j)
        (Draw.leastDelay d f j i) ε maxLag ≤ t) :
    ∃ v, twoWindowPingPongEst maxLag (w₁.map (·.pingPong (w.clock i) (w.clock j)))
        (w₂.map (·.pingPong (w.clock i) (w.clock j))) ((w.clock i).read t) = some v
      ∧ |v - ((w.clock j).read t - (w.clock i).read t
          - asymOffset (Draw.leastDelay d f i j) (Draw.leastDelay d f j i))|
        ≤ 3 * pingPongExcess (Real.exp m.clockTolerance - 1) (Draw.leastDelay d f i j)
            (Draw.leastDelay d f j i) ε maxLag
          + 3 * (Real.exp m.clockTolerance - 1)
            * |Draw.leastDelay d f i j - Draw.leastDelay d f j i|
          + 3 * (Real.exp m.clockTolerance * m.driftBound)
            * pingPongSpan (Real.exp m.clockTolerance - 1) (Draw.leastDelay d f i j)
              (Draw.leastDelay d f j i) ε maxLag ^ 2
          + 21 / 5 * (Real.exp m.clockTolerance * m.driftBound) * W ^ 2 := by
  have hi := Draw.hostRateBounds hw hd i
  have hj := Draw.hostRateBounds hw hd j
  have hleast : ∀ x ∈ w₁ ++ w₂,
      Draw.leastDelay d f i j ≤ x.fwd ∧ Draw.leastDelay d f j i ≤ x.bwd := by
    intro x hx
    obtain ⟨s, q, q', rfl⟩ := hmodel x hx
    exact Draw.pingPongExchange_least hd i j s q q'
  have hclean : ∀ {w' : List ProbeExchange},
      (∃ s q q', Draw.pingPongExchange d f i j s q q' ∈ w'
        ∧ Draw.QuietExchange d i j s T ε q q') →
      ∃ c ∈ w', (c.fwd - Draw.leastDelay d f i j) + (c.bwd - Draw.leastDelay d f j i) ≤ ε
        ∧ replyLagOk maxLag (c.pingPong (w.clock i) (w.clock j)) = true := by
    rintro w' ⟨s, q, q', hmem, hquiet⟩
    obtain ⟨-, -, hobs, -, hexc⟩ := Draw.pingPongExchange_clean_of_quiet hd hε hT hTc hquiet
    exact ⟨_, hmem, hexc, Draw.replyLagOk_pingPongExchange hmax hobs⟩
  obtain ⟨c₁, hc₁m, -, hok₁⟩ := hclean hq₁
  obtain ⟨c₂, hc₂m, -, hok₂⟩ := hclean hq₂
  obtain ⟨v, hv⟩ := twoWindowPingPongEst_isSome (List.mem_map.2 ⟨c₁, hc₁m, rfl⟩) hok₁
    (List.mem_map.2 ⟨c₂, hc₂m, rfl⟩) hok₂ ((w.clock i).read t)
  exact ⟨v, hv, twoWindowPingPong_error_le hi hj hκ hleast (Draw.leastDelay_nonneg hd i j)
    (Draw.leastDelay_nonneg hd j i) (hclean hq₁) (hclean hq₂) hW h₁ hsep h₂ hv⟩

end Streaming

/-! ## Quiet slots of the streaming model -/

section QuietSlots

variable {H : Type} {R : ℕ} {m : Told H R} {f : Member m} {d : Draw H R}

/-- If the backlog of a nondecreasing path is at most `Δ ≥ 0` at `a` and the path does not grow
on `[a, a + 2 Δ]`, the backlog is zero on `[a + Δ, a + 2 Δ]`. -/
theorem backlog_eq_zero_of_slot {X : ℝ → ℝ} (hX : Monotone X) {a Δ u : ℝ} (hΔ : 0 ≤ Δ)
    (hb : GenerativeWorld.backlog X a ≤ Δ) (hq : X (a + 2 * Δ) = X a) (hu₁ : a + Δ ≤ u)
    (hu₂ : u ≤ a + 2 * Δ) : GenerativeWorld.backlog X u = 0 := by
  have hflat : X (a + (u - a)) = X a := by
    rw [show a + (u - a) = u by ring]
    exact le_antisymm (hq ▸ hX hu₂) (hX (by linarith))
  have h := backlog_eq_zero_of_quiet hX (t := a) (Δ := u - a) (by linarith) (by linarith) hflat
  rwa [show a + (u - a) = u by ring] at h

/-- If a nondecreasing count grows by at least one on `[a, a + Δ]` and `t ≤ a`, the integer part
of the count at `a + Δ` exceeds that at `t`. -/
theorem floor_lt_of_inc {count : ℝ → ℝ} (hmono : Monotone count) {t a Δ : ℝ} (ht : t ≤ a)
    (hinc : 1 ≤ count (a + Δ) - count a) : ⌊count t⌋ < ⌊count (a + Δ)⌋ := by
  have h1 : count t ≤ count a := hmono ht
  have h2 : count t + 1 ≤ count (a + Δ) := by linarith
  calc ⌊count t⌋ < ⌊count t⌋ + 1 := lt_add_one _
    _ = ⌊count t + 1⌋ := (Int.floor_add_one _).symm
    _ ≤ ⌊count (a + Δ)⌋ := Int.floor_mono h2

/-- **Lindley domination** (`backlog_le_lindleyFrom`): if the backlog of a nondecreasing path is
at most `β` at `a₀` and `J k` is the growth of the path over `[a₀ + k D, a₀ + (k + 1) D]`, the
backlog at `a₀ + k D` is at most the Lindley recursion `lindleyFrom β D J k`. -/
theorem backlog_le_lindleyFrom {X : ℝ → ℝ} (hX : Monotone X) {a₀ β D : ℝ} (hD : 0 ≤ D)
    (hβ : GenerativeWorld.backlog X a₀ ≤ β) {J : ℕ → ℝ}
    (hJ : ∀ k : ℕ, J k = X (a₀ + ((k : ℝ) + 1) * D) - X (a₀ + (k : ℝ) * D)) :
    ∀ k : ℕ, GenerativeWorld.backlog X (a₀ + (k : ℝ) * D) ≤ lindleyFrom β D J k
  | 0 => by
    simp only [Nat.cast_zero, zero_mul, add_zero]
    exact hβ
  | k + 1 => by
    have ih := backlog_le_lindleyFrom hX hD hβ hJ k
    have hstep := backlog_add_le hX (a₀ + (k : ℝ) * D) hD
    have e : a₀ + ((k + 1 : ℕ) : ℝ) * D = a₀ + (k : ℝ) * D + D := by push_cast; ring
    have hJk : J k = X (a₀ + (k : ℝ) * D + D) - X (a₀ + (k : ℝ) * D) := by
      rw [hJ k]
      congr 2
      ring
    rw [e]
    show _ ≤ max (lindleyFrom β D J k - D) 0 + max (J k) 0
    calc GenerativeWorld.backlog X (a₀ + (k : ℝ) * D + D)
        ≤ max (GenerativeWorld.backlog X (a₀ + (k : ℝ) * D) - D) 0
          + (X (a₀ + (k : ℝ) * D + D) - X (a₀ + (k : ℝ) * D)) := hstep
      _ ≤ max (lindleyFrom β D J k - D) 0 + max (J k) 0 := by
        rw [← hJk]
        exact add_le_add (max_le_max (by linarith) le_rfl) (le_max_left _ _)

/-- **Busy slots of a Lindley recursion** (`card_gt_mul_le_of_lindley`): for a nonnegative
sequence `b` with `b (k + 1) ≤ max (b k - D) 0 + J k` and `0 ≤ Δ ≤ D`, the number of `k < N` with
`Δ < b k`, times `Δ`, is at most `b 0 + ∑ k < N, J k`. -/
theorem card_gt_mul_le_of_lindley {b J : ℕ → ℝ} {D Δ : ℝ} (hΔ : 0 ≤ Δ) (hΔD : Δ ≤ D)
    (hb : ∀ k, 0 ≤ b k) (hstep : ∀ k, b (k + 1) ≤ max (b k - D) 0 + J k) (N : ℕ) :
    (((Finset.range N).filter fun k => Δ < b k).card : ℝ) * Δ
      ≤ b 0 + ∑ k ∈ Finset.range N, J k := by
  classical
  refine le_trans ?_ (sum_min_le_of_lindley hb hstep N)
  calc (((Finset.range N).filter fun k => Δ < b k).card : ℝ) * Δ
      = ∑ k ∈ (Finset.range N).filter (fun k => Δ < b k), Δ := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ (Finset.range N).filter (fun k => Δ < b k), min D (b k) :=
        Finset.sum_le_sum fun k hk => le_min hΔD (Finset.mem_filter.1 hk).2.le
    _ ≤ ∑ k ∈ Finset.range N, min D (b k) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun k _ _ => le_min (hΔ.trans hΔD) (hb k)

/-- The six jitter count parts between hosts `i` and `j`: the transmit jitter counts of `i` and
`j`, the own jitter counts of the links `i → j` and `j → i`, and the receive jitter counts of `i`
and `j`. -/
def pairCountParts (i j : H) : Fin 6 → Part H R :=
  ![.txJitterCount i, .txJitterCount j, .jitterCount i j, .jitterCount j i, .rxJitterCount i,
    .rxJitterCount j]

/-- The six jitter level parts between `i` and `j`, in the order of `pairCountParts`. -/
def pairLevelParts (i j : H) : Fin 6 → Part H R :=
  ![.txJitterLevel i, .txJitterLevel j, .jitterLevel i j, .jitterLevel j i, .rxJitterLevel i,
    .rxJitterLevel j]

/-- The level sequence of a jitter level part, and zero for every other part. -/
def partLevel : (p : Part H R) → p.Val → (ℤ → ℝ)
  | .jitterLevel _ _ => id
  | .txJitterLevel _ => id
  | .rxJitterLevel _ => id
  | _ => fun _ _ => 0

/-- `partLevel` is measurable. -/
theorem measurable_partLevel (p : Part H R) : Measurable (partLevel p) := by
  cases p <;> first | exact measurable_id | exact measurable_const

/-- The value of a part of a draw as a function of time for every path-valued part including the
shared-medium storms and the channel storm (`episodePartPath`), and zero otherwise. -/
def episodePartPath : (p : Part H R) → p.Val → (Time → ℝ)
  | .mediumStorm _ => id
  | .channelStorm => id
  | p => partPath p

/-- `episodePartPath` is measurable. -/
theorem measurable_episodePartPath (p : Part H R) : Measurable (episodePartPath p) := by
  cases p <;> first | exact measurable_id | exact measurable_const

/-- The nine episode parts that delay or drop the messages between hosts `i` and `j`: the pauses
of `i` and of `j`, the pauses of the links `(i, j)` and `(j, i)`, the outages of these links, the
shared-medium storms of `i` and `j`, and the channel storm. -/
def pairEpisodeParts (i j : H) : Fin 9 → Part H R :=
  ![.hostPaused i, .hostPaused j, .linkPaused i j, .linkPaused j i, .outage i j, .outage j i,
    .mediumStorm i, .mediumStorm j, .channelStorm]

/-- For distinct hosts the nine episode parts are distinct. -/
theorem pairEpisodeParts_injective {i j : H} (hij : i ≠ j) :
    Function.Injective (pairEpisodeParts (R := R) i j) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [pairEpisodeParts, eq_comm]

/-- The paused, outage, or storm time of the `p`-th of the nine episode parts between `i` and `j`
in draw `d` (`pairEpisodePath_eq`). -/
noncomputable def pairEpisodePath (i j : H) (p : Fin 9) (d : Draw H R) : Time → ℝ :=
  episodePartPath (pairEpisodeParts i j p)
    (d.part (GenerativeWorld.refOrientation H) (pairEpisodeParts i j p))

/-- The nine episode paths between `i` and `j`. -/
theorem pairEpisodePath_eq (i j : H) (d : Draw H R) :
    pairEpisodePath i j 0 d = d.hostPaused i ∧ pairEpisodePath i j 1 d = d.hostPaused j
      ∧ pairEpisodePath i j 2 d = d.linkPaused i j ∧ pairEpisodePath i j 3 d = d.linkPaused j i
      ∧ pairEpisodePath i j 4 d = d.outage i j ∧ pairEpisodePath i j 5 d = d.outage j i
      ∧ pairEpisodePath i j 6 d = d.mediumStorm i ∧ pairEpisodePath i j 7 d = d.mediumStorm j
      ∧ pairEpisodePath i j 8 d = d.channelStorm :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The jitter count of the `c`-th of the six count parts between `i` and `j` in draw `d`. -/
noncomputable def pairCount (i j : H) (c : Fin 6) (d : Draw H R) : Time → ℝ :=
  episodePartPath (pairCountParts i j c)
    (d.part (GenerativeWorld.refOrientation H) (pairCountParts i j c))

/-- The jitter levels of the `c`-th of the six level parts between `i` and `j` in draw `d`. -/
noncomputable def pairLevel (i j : H) (c : Fin 6) (d : Draw H R) : ℤ → ℝ :=
  partLevel (pairLevelParts i j c)
    (d.part (GenerativeWorld.refOrientation H) (pairLevelParts i j c))

/-- The six counts between `i` and `j`. -/
theorem pairCount_eq (i j : H) (d : Draw H R) :
    pairCount i j 0 d = d.txJitterCount i ∧ pairCount i j 1 d = d.txJitterCount j
      ∧ pairCount i j 2 d = d.jitterCount i j ∧ pairCount i j 3 d = d.jitterCount j i
      ∧ pairCount i j 4 d = d.rxJitterCount i ∧ pairCount i j 5 d = d.rxJitterCount j :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The six level sequences between `i` and `j`. -/
theorem pairLevel_eq (i j : H) (d : Draw H R) :
    pairLevel i j 0 d = d.txJitterLevel i ∧ pairLevel i j 1 d = d.txJitterLevel j
      ∧ pairLevel i j 2 d = d.jitterLevel i j ∧ pairLevel i j 3 d = d.jitterLevel j i
      ∧ pairLevel i j 4 d = d.rxJitterLevel i ∧ pairLevel i j 5 d = d.rxJitterLevel j :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The nine episode paths between `i` and `j` of a shaped draw are nondecreasing. -/
theorem pairEpisodePath_monotone (hd : d.Shaped f) (i j : H) (p : Fin 9) :
    Monotone (pairEpisodePath i j p d) := by
  fin_cases p
  · exact hd.hostPaused_monotone i
  · exact hd.hostPaused_monotone j
  · exact hd.linkPaused_monotone i j
  · exact hd.linkPaused_monotone j i
  · exact hd.outage_monotone i j
  · exact hd.outage_monotone j i
  · exact hd.mediumStorm_monotone i
  · exact hd.mediumStorm_monotone j
  · exact hd.channelStorm_monotone

/-- The six paths between `i` and `j` of a shaped draw are nondecreasing. -/
theorem pairPath_monotone (hd : d.Shaped f) (i j : H) (p : Fin 6) :
    Monotone (pairPath i j p d) := by
  fin_cases p
  · exact hd.hostPaused_monotone i
  · exact hd.hostPaused_monotone j
  · exact hd.linkPaused_monotone i j
  · exact hd.linkPaused_monotone j i
  · exact hd.outage_monotone i j
  · exact hd.outage_monotone j i

/-- The six counts between `i` and `j` of a shaped draw are nondecreasing. -/
theorem pairCount_monotone (hd : d.Shaped f) (i j : H) (c : Fin 6) :
    Monotone (pairCount i j c d) := by
  fin_cases c
  · exact hd.txJitterCount_monotone i
  · exact hd.txJitterCount_monotone j
  · exact hd.jitterCount_monotone i j
  · exact hd.jitterCount_monotone j i
  · exact hd.rxJitterCount_monotone i
  · exact hd.rxJitterCount_monotone j

/-- The slot `(a, a + 2 Δ]` is quiet for the ping-pong exchange of hosts `i` and `j` sent at
`a + Δ` with messages `q` and `q'` (`Draw.QuietSlot`): the nine episode processes of the hosts
and links (`pairEpisodePath`) have backlog at most `Δ` at `a` and do not grow on the slot; the six
jitter counts (`pairCount`) do not grow on the slot's second half, and the levels they show there
are at most `ε / 8`; the two messages' own jitters are at most `ε / 8` and neither is dropped. -/
structure Draw.QuietSlot (d : Draw H R) (i j : H) (a Δ ε : ℝ) (q q' : ℕ) : Prop where
  /-- The nine backlogs are at most `Δ` at the start of the slot. -/
  backlog : ∀ p, GenerativeWorld.backlog (pairEpisodePath i j p d) a ≤ Δ
  /-- The nine episode processes do not grow on the slot. -/
  flat : ∀ p, pairEpisodePath i j p d (a + 2 * Δ) = pairEpisodePath i j p d a
  /-- The six counts do not grow on the second half of the slot. -/
  still : ∀ c, pairCount i j c d (a + 2 * Δ) = pairCount i j c d (a + Δ)
  /-- The six levels shown on the second half are at most `ε / 8`. -/
  level : ∀ c, pairLevel i j c d ⌊pairCount i j c d (a + Δ)⌋ ≤ ε / 8
  /-- The two messages' own jitters are at most `ε / 8`. -/
  pkt : d.pktJitter i j q ≤ ε / 8 ∧ d.pktJitter j i q' ≤ ε / 8
  /-- Neither message is dropped. -/
  drop : d.dropped i j q = false ∧ d.dropped j i q' = false

/-- **A quiet slot gives a quiet exchange** (`Draw.quietExchange_of_quietSlot`): in a shaped draw,
if the slot `(a, a + 2 Δ]` is quiet (`Draw.QuietSlot`) and `0 ≤ T ≤ Δ`, the interval
`[a + Δ, a + Δ + T]` is quiet for the exchange sent at `a + Δ` (`Draw.QuietExchange`). -/
theorem Draw.quietExchange_of_quietSlot (hd : d.Shaped f) {i j : H} {a Δ ε T : ℝ} {q q' : ℕ}
    (hΔ : 0 ≤ Δ) (hT : T ≤ Δ) (h : Draw.QuietSlot d i j a Δ ε q q') :
    Draw.QuietExchange d i j (a + Δ) T ε q q' := by
  have hzero : ∀ p, ∀ u, a + Δ ≤ u → u ≤ a + Δ + T →
      GenerativeWorld.backlog (pairEpisodePath i j p d) u = 0 := fun p u hu₁ hu₂ =>
    backlog_eq_zero_of_slot (pairEpisodePath_monotone hd i j p) hΔ (h.backlog p) (h.flat p) hu₁
      (by linarith)
  have hjit : ∀ c, ∀ u, a + Δ ≤ u → u ≤ a + Δ + T →
      pairLevel i j c d ⌊pairCount i j c d u⌋ ≤ ε / 8 := by
    intro c u hu₁ hu₂
    have hmono := pairCount_monotone hd i j c
    have e : pairCount i j c d u = pairCount i j c d (a + Δ) :=
      le_antisymm ((h.still c) ▸ hmono (by linarith : u ≤ a + 2 * Δ)) (hmono hu₁)
    rw [e]
    exact h.level c
  refine ⟨fun u hu₁ hu₂ => ?_, fun u hu₁ hu₂ => ?_, h.pkt, h.drop⟩
  · exact ⟨hzero 0 u hu₁ hu₂, hzero 1 u hu₁ hu₂, hzero 2 u hu₁ hu₂, hzero 3 u hu₁ hu₂,
      hzero 4 u hu₁ hu₂, hzero 5 u hu₁ hu₂, hzero 6 u hu₁ hu₂, hzero 7 u hu₁ hu₂,
      hzero 8 u hu₁ hu₂⟩
  · exact ⟨hjit 0 u hu₁ hu₂, hjit 1 u hu₁ hu₂, hjit 2 u hu₁ hu₂, hjit 3 u hu₁ hu₂,
      hjit 4 u hu₁ hu₂, hjit 5 u hu₁ hu₂⟩

/-- **Grid conditions make a slot quiet** (`Draw.quietSlot_of_grid`). In a shaped draw, let the
nine backlogs between `i` and `j` be at most `β` at `a₀`, and let the Lindley recursion from `β`
with step `2 Δ` of the growths of each episode process over `[a₀ + 2 k' Δ, a₀ + 2 (k' + 1) Δ]` be
at most `Δ` at `k`. If moreover the episode processes do not grow on
`[a₀ + 2 k Δ, a₀ + 2 k Δ + 2 Δ]`, the counts do not grow on its second half, the levels shown there
and the message jitters are at most `ε / 8`, and neither message is dropped, the slot
`(a₀ + 2 k Δ, a₀ + 2 k Δ + 2 Δ]` is quiet. -/
theorem Draw.quietSlot_of_grid (hd : d.Shaped f) {i j : H} {a₀ β Δ ε : ℝ} (hΔ : 0 < Δ) {k : ℕ}
    {q q' : ℕ} (hb : ∀ p, GenerativeWorld.backlog (pairEpisodePath i j p d) a₀ ≤ β)
    (hU : ∀ p, lindleyFrom β (2 * Δ) (fun k' : ℕ => pairEpisodePath i j p d (a₀ + ((k' : ℝ) + 1)
      * (2 * Δ)) - pairEpisodePath i j p d (a₀ + (k' : ℝ) * (2 * Δ))) k ≤ Δ)
    (hflat : ∀ p, pairEpisodePath i j p d (a₀ + 2 * k * Δ + 2 * Δ)
      = pairEpisodePath i j p d (a₀ + 2 * k * Δ))
    (hstill : ∀ c, pairCount i j c d (a₀ + 2 * k * Δ + 2 * Δ)
      = pairCount i j c d (a₀ + 2 * k * Δ + Δ))
    (hlev : ∀ c, pairLevel i j c d ⌊pairCount i j c d (a₀ + 2 * k * Δ + Δ)⌋ ≤ ε / 8)
    (hpkt : d.pktJitter i j q ≤ ε / 8 ∧ d.pktJitter j i q' ≤ ε / 8)
    (hdrop : d.dropped i j q = false ∧ d.dropped j i q' = false) :
    Draw.QuietSlot d i j (a₀ + 2 * k * Δ) Δ ε q q' := by
  refine ⟨fun p => ?_, hflat, hstill, hlev, hpkt, hdrop⟩
  have h := backlog_le_lindleyFrom (pairEpisodePath_monotone hd i j p)
    (by linarith : (0 : ℝ) ≤ 2 * Δ) (hb p)
    (J := fun k' : ℕ => pairEpisodePath i j p d (a₀ + ((k' : ℝ) + 1) * (2 * Δ))
      - pairEpisodePath i j p d (a₀ + (k' : ℝ) * (2 * Δ))) (fun _ => rfl) k
  have e : a₀ + (k : ℝ) * (2 * Δ) = a₀ + 2 * k * Δ := by ring
  rw [e] at h
  exact h.trans (hU p)

/-- The sequence of a message jitter part, and zero for every other part. -/
def partSeq : (p : Part H R) → p.Val → (ℕ → ℝ)
  | .pktJitter _ _ => id
  | _ => fun _ _ => 0

/-- `partSeq` is measurable. -/
theorem measurable_partSeq (p : Part H R) : Measurable (partSeq p) := by
  cases p <;> first | exact measurable_id | exact measurable_const

/-- Whether a drop part drops its message, and `false` for every other part. -/
def partDrop : (p : Part H R) → p.Val → Bool
  | .dropped _ _ _ => id
  | _ => fun _ => false

/-- `partDrop` is measurable. -/
theorem measurable_partDrop (p : Part H R) : Measurable (partDrop p) := by
  cases p <;> first | exact measurable_id | exact measurable_const

/-- The fifteen parts that set the pauses, outages, storms, and jitter redraws between `i` and
`j`: the nine episode parts (`pairEpisodeParts`) and the six jitter count parts
(`pairCountParts`). -/
def pauseCountParts (i j : H) : Fin 9 ⊕ Fin 6 → Part H R :=
  Sum.elim (pairEpisodeParts i j) (pairCountParts i j)

/-- The path of one of the fifteen parts of `pauseCountParts` in draw `d`. -/
noncomputable def pauseCountPath (i j : H) (x : Fin 9 ⊕ Fin 6) (d : Draw H R) : Time → ℝ :=
  episodePartPath (pauseCountParts i j x)
    (d.part (GenerativeWorld.refOrientation H) (pauseCountParts i j x))

/-- The parts of the two message jitters, of `i → j` and of `j → i`. -/
def msgJitterParts (i j : H) : Fin 2 → Part H R := ![.pktJitter i j, .pktJitter j i]

/-- The index of the message of slot `k` on the link of `msgJitterParts`: `qi k` from `i` to `j`
and `qj k` from `j` to `i`. -/
def msgIdx {K : ℕ} (qi qj : ℕ → ℕ) (l : Fin 2) (k : Fin K) : ℕ := ![qi k, qj k] l

/-- The drop parts of the messages of slot `k`, from `i` to `j` and from `j` to `i`. -/
def msgDropParts (i j : H) (qi qj : ℕ → ℕ) {K : ℕ} (lk : Fin 2 × Fin K) : Part H R :=
  ![.dropped i j (qi lk.2), .dropped j i (qj lk.2)] lk.1

/-- The parts drawn afresh for the slots `k < K`: the six jitter level parts, the two message
jitter parts and the drop parts of the slots' messages. -/
def levelMessageParts (i j : H) (qi qj : ℕ → ℕ) {K : ℕ} :
    Fin 6 ⊕ (Fin 2 ⊕ (Fin 2 × Fin K)) → Part H R :=
  Sum.elim (pairLevelParts i j) (Sum.elim (msgJitterParts i j) (msgDropParts i j qi qj))

/-- The slot `(a, a + 2 Δ]` is quiet on its second half for exchanges between `i` and `j`
(`Draw.QuietWindow`), waiting for a redraw of each jitter `c` with `redraw c`: the nine episode
processes have backlog at most `Δ` at `a` and do not grow on the slot; each jitter with
`redraw c` is not redrawn on the slot's second half and shows a level at most `ε / 8` there; every
level of each other jitter is at most `ε / 8`. -/
structure Draw.QuietWindow (d : Draw H R) (i j : H) (a Δ ε : ℝ) (redraw : Fin 6 → Bool) :
    Prop where
  /-- The nine backlogs are at most `Δ` at the start of the slot. -/
  backlog : ∀ p, GenerativeWorld.backlog (pairEpisodePath i j p d) a ≤ Δ
  /-- The nine episode processes do not grow on the slot. -/
  flat : ∀ p, pairEpisodePath i j p d (a + 2 * Δ) = pairEpisodePath i j p d a
  /-- The counts of the jitters waited for do not grow on the second half. -/
  still : ∀ c, redraw c = true → pairCount i j c d (a + 2 * Δ) = pairCount i j c d (a + Δ)
  /-- The jitters waited for show levels at most `ε / 8` on the second half. -/
  level : ∀ c, redraw c = true → pairLevel i j c d ⌊pairCount i j c d (a + Δ)⌋ ≤ ε / 8
  /-- Every level of each other jitter is at most `ε / 8`. -/
  levelAll : ∀ c, redraw c = false → ∀ z, pairLevel i j c d z ≤ ε / 8

/-- The messages `q` from `i` to `j` and `q'` from `j` to `i` are good (`Draw.GoodMessages`): their
own jitters are at most `ε / 8` and neither is dropped. -/
structure Draw.GoodMessages (d : Draw H R) (i j : H) (ε : ℝ) (q q' : ℕ) : Prop where
  /-- The two messages' own jitters are at most `ε / 8`. -/
  pkt : d.pktJitter i j q ≤ ε / 8 ∧ d.pktJitter j i q' ≤ ε / 8
  /-- Neither message is dropped. -/
  drop : d.dropped i j q = false ∧ d.dropped j i q' = false

/-- **A quiet window gives a quiet exchange at any time in it**
(`Draw.quietExchange_of_quietWindow`): in a shaped draw, if the slot `(a, a + 2 Δ]` is quiet on its
second half (`Draw.QuietWindow`) and the messages are good, the interval `[s, s + T]` is quiet for
the exchange sent at `s` (`Draw.QuietExchange`) whenever `a + Δ ≤ s` and `s + T ≤ a + 2 Δ`. -/
theorem Draw.quietExchange_of_quietWindow (hd : d.Shaped f) {i j : H} {a Δ ε T s : ℝ}
    {q q' : ℕ} {redraw : Fin 6 → Bool} (hΔ : 0 ≤ Δ) (hs₁ : a + Δ ≤ s) (hs₂ : s + T ≤ a + 2 * Δ)
    (h : Draw.QuietWindow d i j a Δ ε redraw) (hm : Draw.GoodMessages d i j ε q q') :
    Draw.QuietExchange d i j s T ε q q' := by
  have hzero : ∀ p, ∀ u, s ≤ u → u ≤ s + T →
      GenerativeWorld.backlog (pairEpisodePath i j p d) u = 0 := fun p u hu₁ hu₂ =>
    backlog_eq_zero_of_slot (pairEpisodePath_monotone hd i j p) hΔ (h.backlog p) (h.flat p)
      (by linarith) (by linarith)
  have hjit : ∀ c, ∀ u, s ≤ u → u ≤ s + T →
      pairLevel i j c d ⌊pairCount i j c d u⌋ ≤ ε / 8 := by
    intro c u hu₁ hu₂
    cases hr : redraw c
    · exact h.levelAll c hr _
    · have hmono := pairCount_monotone hd i j c
      have e : pairCount i j c d u = pairCount i j c d (a + Δ) :=
        le_antisymm ((h.still c hr) ▸ hmono (by linarith : u ≤ a + 2 * Δ)) (hmono (by linarith))
      rw [e]
      exact h.level c hr
  refine ⟨fun u hu₁ hu₂ => ?_, fun u hu₁ hu₂ => ?_, hm.pkt, hm.drop⟩
  · exact ⟨hzero 0 u hu₁ hu₂, hzero 1 u hu₁ hu₂, hzero 2 u hu₁ hu₂, hzero 3 u hu₁ hu₂,
      hzero 4 u hu₁ hu₂, hzero 5 u hu₁ hu₂, hzero 6 u hu₁ hu₂, hzero 7 u hu₁ hu₂,
      hzero 8 u hu₁ hu₂⟩
  · exact ⟨hjit 0 u hu₁ hu₂, hjit 1 u hu₁ hu₂, hjit 2 u hu₁ hu₂, hjit 3 u hu₁ hu₂,
      hjit 4 u hu₁ hu₂, hjit 5 u hu₁ hu₂⟩

/-- **Grid conditions make a window quiet** (`Draw.quietWindow_of_grid`): the conditions of
`Draw.quietSlot_of_grid` on the episode processes, with the count and level conditions only for the
jitters `c` with `redraw c` and a bound on every level of the others, make the slot
`(a₀ + 2 k Δ, a₀ + 2 k Δ + 2 Δ]` quiet on its second half. -/
theorem Draw.quietWindow_of_grid (hd : d.Shaped f) {i j : H} {a₀ β Δ ε : ℝ} (hΔ : 0 < Δ)
    {k : ℕ} {redraw : Fin 6 → Bool}
    (hb : ∀ p, GenerativeWorld.backlog (pairEpisodePath i j p d) a₀ ≤ β)
    (hU : ∀ p, lindleyFrom β (2 * Δ) (fun k' : ℕ => pairEpisodePath i j p d (a₀ + ((k' : ℝ) + 1)
      * (2 * Δ)) - pairEpisodePath i j p d (a₀ + (k' : ℝ) * (2 * Δ))) k ≤ Δ)
    (hflat : ∀ p, pairEpisodePath i j p d (a₀ + 2 * k * Δ + 2 * Δ)
      = pairEpisodePath i j p d (a₀ + 2 * k * Δ))
    (hstill : ∀ c, redraw c = true → pairCount i j c d (a₀ + 2 * k * Δ + 2 * Δ)
      = pairCount i j c d (a₀ + 2 * k * Δ + Δ))
    (hlev : ∀ c, redraw c = true →
      pairLevel i j c d ⌊pairCount i j c d (a₀ + 2 * k * Δ + Δ)⌋ ≤ ε / 8)
    (hall : ∀ c, redraw c = false → ∀ z, pairLevel i j c d z ≤ ε / 8) :
    Draw.QuietWindow d i j (a₀ + 2 * k * Δ) Δ ε redraw := by
  refine ⟨fun p => ?_, hflat, hstill, hlev, hall⟩
  have h := backlog_le_lindleyFrom (pairEpisodePath_monotone hd i j p)
    (by linarith : (0 : ℝ) ≤ 2 * Δ) (hb p)
    (J := fun k' : ℕ => pairEpisodePath i j p d (a₀ + ((k' : ℝ) + 1) * (2 * Δ))
      - pairEpisodePath i j p d (a₀ + (k' : ℝ) * (2 * Δ))) (fun _ => rfl) k
  have e : a₀ + (k : ℝ) * (2 * Δ) = a₀ + 2 * k * Δ := by ring
  rw [e] at h
  exact h.trans (hU p)

/-- An injective extension to `ℕ` of a map `g : Fin K → ℕ` (`extendInj`): `g k` for `k < K`, and
values above every `g k` beyond. -/
def extendInj {K : ℕ} (g : Fin K → ℕ) (k : ℕ) : ℕ :=
  if hk : k < K then g ⟨k, hk⟩ else (Finset.univ.sup g + 1) + k

/-- `extendInj g` agrees with `g` below `K`. -/
theorem extendInj_coe {K : ℕ} (g : Fin K → ℕ) (k : Fin K) : extendInj g k = g k := by
  simp [extendInj]

/-- `extendInj g` is injective when `g` is. -/
theorem extendInj_injective {K : ℕ} {g : Fin K → ℕ} (hg : Function.Injective g) :
    Function.Injective (extendInj g) := by
  intro a b h
  unfold extendInj at h
  by_cases ha : a < K <;> by_cases hb : b < K
  · rw [dite_eq_left ha, dite_eq_left hb] at h
    exact congrArg Fin.val (hg h)
  · rw [dite_eq_left ha, dite_eq_right hb] at h
    have := Finset.le_sup (f := g) (Finset.mem_univ ⟨a, ha⟩)
    omega
  · rw [dite_eq_right ha, dite_eq_left hb] at h
    have := Finset.le_sup (f := g) (Finset.mem_univ ⟨b, hb⟩)
    omega
  · rw [dite_eq_right ha, dite_eq_right hb] at h
    omega

/-- The drop parts of all messages between `i` and `j`: message `q` from `i` to `j` and message `q`
from `j` to `i`. -/
def msgDropPartsAll (i j : H) (lq : Fin 2 × ℕ) : Part H R :=
  ![.dropped i j lq.2, .dropped j i lq.2] lq.1

/-- The six jitter level parts, the two message jitter parts and the drop parts of all messages
between `i` and `j`. -/
def levelMessagePartsAll (i j : H) : Fin 6 ⊕ (Fin 2 ⊕ (Fin 2 × ℕ)) → Part H R :=
  Sum.elim (pairLevelParts i j) (Sum.elim (msgJitterParts i j) (msgDropPartsAll i j))

/-- Every level or message part of slots `k < K` is a level or message part between `i` and
`j`. -/
theorem range_levelMessageParts_subset (i j : H) (qi qj : ℕ → ℕ) (K : ℕ) :
    Set.range (levelMessageParts (R := R) i j qi qj (K := K))
      ⊆ Set.range (levelMessagePartsAll (R := R) i j) := by
  rintro _ ⟨y, rfl⟩
  rcases y with c | l | ⟨l, k⟩
  · exact ⟨.inl c, rfl⟩
  · exact ⟨.inr (.inl l), rfl⟩
  · fin_cases l
    · exact ⟨.inr (.inr (0, qi k)), rfl⟩
    · exact ⟨.inr (.inr (1, qj k)), rfl⟩

/-- The parts of the clock of host `i`: its offset, its log-rate and its wander bands. -/
def clockPartsOf (i : H) : Set (Part H R) :=
  {p | p = .offset i ∨ p = .logRate i ∨ ∃ k, p = .wander i k}

/-- No episode, count or clock part is a level or message part. -/
theorem disjoint_pauseCount_clock_levelMessage (i j : H) :
    Disjoint (Set.range (pauseCountParts (R := R) i j) ∪ clockPartsOf i)
      (Set.range (levelMessagePartsAll (R := R) i j)) := by
  rw [Set.disjoint_left]
  rintro p hp ⟨y, rfl⟩
  rcases hp with ⟨x, hx⟩ | hp
  · rcases x with a | a <;> rcases y with b | b | ⟨lb, qb⟩ <;> fin_cases a <;>
      first
      | (fin_cases b <;> simp [pauseCountParts, levelMessagePartsAll, pairEpisodeParts,
          pairCountParts, pairLevelParts, msgJitterParts] at hx)
      | (fin_cases lb <;> simp [pauseCountParts, levelMessagePartsAll, pairEpisodeParts,
          pairCountParts, msgDropPartsAll] at hx)
  · rcases hp with hp | hp | ⟨k, hp⟩ <;> rcases y with b | b | ⟨lb, qb⟩ <;>
      first
      | (fin_cases b <;> simp [levelMessagePartsAll, pairLevelParts, msgJitterParts] at hp)
      | (fin_cases lb <;> simp [levelMessagePartsAll, msgDropPartsAll] at hp)

/-- For distinct hosts the six jitter count parts are distinct. -/
theorem pairCountParts_injective {i j : H} (hij : i ≠ j) :
    Function.Injective (pairCountParts (R := R) i j) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [pairCountParts, eq_comm]

/-- For distinct hosts the six jitter level parts are distinct. -/
theorem pairLevelParts_injective {i j : H} (hij : i ≠ j) :
    Function.Injective (pairLevelParts (R := R) i j) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [pairLevelParts, eq_comm]

/-- For distinct hosts the fifteen episode and count parts are distinct. -/
theorem pauseCountParts_injective {i j : H} (hij : i ≠ j) :
    Function.Injective (pauseCountParts (R := R) i j) := by
  rintro (a | a) (b | b) h
  · exact congrArg Sum.inl (pairEpisodeParts_injective hij h)
  · fin_cases a <;> fin_cases b <;> simp [pauseCountParts, pairEpisodeParts, pairCountParts] at h
  · fin_cases a <;> fin_cases b <;> simp [pauseCountParts, pairEpisodeParts, pairCountParts] at h
  · exact congrArg Sum.inr (pairCountParts_injective hij h)

/-- For distinct hosts and injective message numbers the level and message parts are distinct. -/
theorem levelMessageParts_injective {i j : H} (hij : i ≠ j) {qi qj : ℕ → ℕ}
    (hqi : Function.Injective qi) (hqj : Function.Injective qj) {K : ℕ} :
    Function.Injective (levelMessageParts (R := R) i j qi qj (K := K)) := by
  rintro (a | a | ⟨la, ka⟩) (b | b | ⟨lb, kb⟩) h
  · exact congrArg Sum.inl (pairLevelParts_injective hij h)
  · fin_cases a <;> fin_cases b <;>
      simp [levelMessageParts, pairLevelParts, msgJitterParts] at h
  · fin_cases a <;> fin_cases lb <;>
      simp [levelMessageParts, pairLevelParts, msgDropParts] at h
  · fin_cases a <;> fin_cases b <;>
      simp [levelMessageParts, pairLevelParts, msgJitterParts] at h
  · fin_cases a <;> fin_cases b <;>
      simp_all [levelMessageParts, msgJitterParts, eq_comm]
  · fin_cases a <;> fin_cases lb <;>
      simp [levelMessageParts, msgJitterParts, msgDropParts] at h
  · fin_cases la <;> fin_cases b <;>
      simp [levelMessageParts, pairLevelParts, msgDropParts] at h
  · fin_cases la <;> fin_cases b <;>
      simp [levelMessageParts, msgJitterParts, msgDropParts] at h
  · fin_cases la <;> fin_cases lb <;>
      simp [levelMessageParts, msgDropParts, hij, Ne.symm hij] at h ⊢
    all_goals first
      | exact Fin.ext (hqi h)
      | exact Fin.ext (hqj h)

/-- No part is both one of the fifteen episode and count parts and one of the level and message
parts. -/
theorem disjoint_range_pauseCountParts (i j : H) (qi qj : ℕ → ℕ) (K : ℕ) :
    Disjoint (Set.range (pauseCountParts (R := R) i j))
      (Set.range (levelMessageParts (R := R) i j qi qj (K := K))) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  rcases x with a | a <;> rcases y with b | b | ⟨lb, kb⟩ <;> fin_cases a <;>
    first
    | (fin_cases b <;> simp [pauseCountParts, levelMessageParts, pairEpisodeParts, pairCountParts,
        pairLevelParts, msgJitterParts] at hy)
    | (fin_cases lb <;> simp [pauseCountParts, levelMessageParts, pairEpisodeParts,
        pairCountParts, msgDropParts] at hy)

/-- The sets of values of the level and message parts in which every slot of `F` has good fresh
draws: the levels at the indices `n k` and the message jitters of the slots are at most `ε / 8`,
and the slots' messages are not dropped. -/
def freshSet (i j : H) (qi qj : ℕ → ℕ) (ε : ℝ) {K : ℕ} (F : Finset (Fin K))
    (n : Fin K → Fin 6 → ℤ) :
    (y : Fin 6 ⊕ (Fin 2 ⊕ (Fin 2 × Fin K))) → Set (levelMessageParts (R := R) i j qi qj y).Val
  | .inl c => partLevel (pairLevelParts i j c) ⁻¹' {v | ∀ k ∈ F, v (n k c) ≤ ε / 8}
  | .inr (.inl l) =>
    partSeq (msgJitterParts i j l) ⁻¹' {v | ∀ k ∈ F, v (msgIdx qi qj l k) ≤ ε / 8}
  | .inr (.inr lk) =>
    if lk.2 ∈ F then partDrop (msgDropParts i j qi qj lk) ⁻¹' {false} else Set.univ

/-- The sets of `freshSet` are measurable. -/
theorem measurableSet_freshSet (i j : H) (qi qj : ℕ → ℕ) (ε : ℝ) {K : ℕ} (F : Finset (Fin K))
    (n : Fin K → Fin 6 → ℤ) (y : Fin 6 ⊕ (Fin 2 ⊕ (Fin 2 × Fin K))) :
    MeasurableSet (freshSet (R := R) i j qi qj ε F n y) := by
  rcases y with c | l | lk
  · refine measurable_partLevel _ ?_
    have e : {v : ℤ → ℝ | ∀ k ∈ F, v (n k c) ≤ ε / 8}
        = ⋂ k ∈ F, (fun v : ℤ → ℝ => v (n k c)) ⁻¹' Set.Iic (ε / 8) := by
      ext v
      simp
    rw [e]
    exact Finset.measurableSet_biInter _ fun k _ => measurable_pi_apply _ measurableSet_Iic
  · refine measurable_partSeq _ ?_
    have e : {v : ℕ → ℝ | ∀ k ∈ F, v (msgIdx qi qj l k) ≤ ε / 8}
        = ⋂ k ∈ F, (fun v : ℕ → ℝ => v (msgIdx qi qj l k)) ⁻¹' Set.Iic (ε / 8) := by
      ext v
      simp
    rw [e]
    exact Finset.measurableSet_biInter _ fun k _ => measurable_pi_apply _ measurableSet_Iic
  · show MeasurableSet (if lk.2 ∈ F then _ else _)
    split_ifs
    · exact measurable_partDrop _ (measurableSet_singleton false)
    · exact MeasurableSet.univ

end QuietSlots

/-! ## The tail of quiet slots -/

section QuietTail

variable {H : Type} {R : ℕ} {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
  {P : Measure Ω} {D : Ω → Draw H R}

/-- The redraw rates of the six jitter counts between `i` and `j` (`pairCountParts`). -/
def pairCountRate (f : Member m) (i j : H) : Fin 6 → ℝ :=
  ![f.txJitterRate i, f.txJitterRate j, f.jitterRate i j, f.jitterRate j i, f.rxJitterRate i,
    f.rxJitterRate j]

/-- The laws of the six jitter levels between `i` and `j` (`pairLevelParts`). -/
def pairLevelLaw (f : Member m) (i j : H) : Fin 6 → Measure ℝ :=
  ![f.txJitterLaw i, f.txJitterLaw j, f.jitterLaw i j, f.jitterLaw j i, f.rxJitterLaw i,
    f.rxJitterLaw j]

/-- The laws of the two message jitters (`msgJitterParts`). -/
def msgJitterLaw (f : Member m) (i j : H) : Fin 2 → Measure ℝ :=
  ![f.pktJitterLaw i j, f.pktJitterLaw j i]

/-- The loss probabilities of the links `i → j` and `j → i`. -/
def msgLoss (f : Member m) (i j : H) : Fin 2 → ℝ := ![f.lossProbability i j, f.lossProbability j i]

/-- The episode rates of the nine pause, outage, and storm parts between `i` and `j`. -/
def pairEpisodeRate (f : Member m) (i j : H) : Fin 9 → ℝ :=
  ![f.hostPauseRate i, f.hostPauseRate j, f.linkPauseRate i j, f.linkPauseRate j i,
    f.outageRate i j, f.outageRate j i, f.stormRate i, f.stormRate j, f.channelStormRate]

/-- The episode length laws of the nine pause, outage, and storm parts between `i` and `j`. -/
def pairEpisodeLength (f : Member m) (i j : H) : Fin 9 → Measure ℝ :=
  ![f.hostPauseLength i, f.hostPauseLength j, f.linkPauseLength i j, f.linkPauseLength j i,
    f.outageLength i j, f.outageLength j i, f.stormLaw i, f.stormLaw j, f.channelStormLaw]

/-- The rates of the fifteen parts of `pauseCountParts`. -/
def pauseCountRate (f : Member m) (i j : H) : Fin 9 ⊕ Fin 6 → ℝ :=
  Sum.elim (pairEpisodeRate f i j) (pairCountRate f i j)

/-- The episode length laws of the fifteen parts of `pauseCountParts`; a redraw counts one. -/
noncomputable def pauseCountLaw (f : Member m) (i j : H) : Fin 9 ⊕ Fin 6 → Measure ℝ :=
  Sum.elim (pairEpisodeLength f i j) fun _ => Measure.dirac 1

/-- The probability that the fresh draws of one slot are good (`freshProb`): the six jitter
levels and the two message jitters are at most `ε / 8`, and neither message is dropped. -/
noncomputable def freshProb (f : Member m) (i j : H) (ε : ℝ) : ℝ≥0∞ :=
  (∏ c, pairLevelLaw f i j c (Set.Iic (ε / 8))) * (∏ l, msgJitterLaw f i j l (Set.Iic (ε / 8)))
    * ∏ l, ENNReal.ofReal (1 - msgLoss f i j l)

/-- The six jitter level laws between `i` and `j` are probability measures. -/
instance isProbabilityMeasure_pairLevelLaw (f : Member m) (i j : H) (c : Fin 6) :
    IsProbabilityMeasure (pairLevelLaw f i j c) := by
  fin_cases c
  · show IsProbabilityMeasure (f.txJitterLaw i); infer_instance
  · show IsProbabilityMeasure (f.txJitterLaw j); infer_instance
  · show IsProbabilityMeasure (f.jitterLaw i j); infer_instance
  · show IsProbabilityMeasure (f.jitterLaw j i); infer_instance
  · show IsProbabilityMeasure (f.rxJitterLaw i); infer_instance
  · show IsProbabilityMeasure (f.rxJitterLaw j); infer_instance

/-- The two message jitter laws are probability measures. -/
instance isProbabilityMeasure_msgJitterLaw (f : Member m) (i j : H) (l : Fin 2) :
    IsProbabilityMeasure (msgJitterLaw f i j l) := by
  fin_cases l
  · show IsProbabilityMeasure (f.pktJitterLaw i j); infer_instance
  · show IsProbabilityMeasure (f.pktJitterLaw j i); infer_instance

/-- Each of the six jitter counts between `i` and `j` counts the redraws of its jitter. -/
theorem episodeProcess_pairCount (hD : Prior m f P D) (i j : H) (c : Fin 6) :
    EpisodeProcess (pairCountRate f i j c) (Measure.dirac 1)
      (fun ω => pairCount i j c (D ω)) P := by
  have _ := hD.prob
  fin_cases c
  · exact episodeProcess_of_isEpisodePath (f.txJitterRate_nonneg i) (hD.txJitterCount_law i)
  · exact episodeProcess_of_isEpisodePath (f.txJitterRate_nonneg j) (hD.txJitterCount_law j)
  · exact episodeProcess_of_isEpisodePath (f.jitterRate_pos i j).le (hD.jitterCount_law i j)
  · exact episodeProcess_of_isEpisodePath (f.jitterRate_pos j i).le (hD.jitterCount_law j i)
  · exact episodeProcess_of_isEpisodePath (f.rxJitterRate_nonneg i) (hD.rxJitterCount_law i)
  · exact episodeProcess_of_isEpisodePath (f.rxJitterRate_nonneg j) (hD.rxJitterCount_law j)

/-- Each of the nine episode paths between `i` and `j` is a compound-Poisson episode process. -/
theorem episodeProcess_pairEpisodePath (hD : Prior m f P D) (i j : H) (p : Fin 9) :
    EpisodeProcess (pairEpisodeRate f i j p) (pairEpisodeLength f i j p)
      (fun ω => pairEpisodePath i j p (D ω)) P := by
  have _ := hD.prob
  fin_cases p
  · exact streaming_hostPaused_episode hD i
  · exact streaming_hostPaused_episode hD j
  · exact streaming_linkPaused_episode hD i j
  · exact streaming_linkPaused_episode hD j i
  · exact streaming_outage_episode hD i j
  · exact streaming_outage_episode hD j i
  · exact episodeProcess_of_isEpisodePath (f.stormRate_nonneg i) (hD.mediumStorm_law i)
  · exact episodeProcess_of_isEpisodePath (f.stormRate_nonneg j) (hD.mediumStorm_law j)
  · exact episodeProcess_of_isEpisodePath f.channelStormRate_nonneg hD.channelStorm_law

/-- Each of the fifteen episode and count paths between `i` and `j` is an episode process. -/
theorem episodeProcess_pauseCountPath (hD : Prior m f P D) (i j : H) (x : Fin 9 ⊕ Fin 6) :
    EpisodeProcess (pauseCountRate f i j x) (pauseCountLaw f i j x)
      (fun ω => pauseCountPath i j x (D ω)) P := by
  rcases x with p | c
  · exact episodeProcess_pairEpisodePath hD i j p
  · exact episodeProcess_pairCount hD i j c

/-- Each of the six jitter level sequences between `i` and `j` is i.i.d. -/
theorem hasLaw_pairLevel (hD : Prior m f P D) (i j : H) (c : Fin 6) :
    HasLaw (fun ω => pairLevel i j c (D ω))
      (Measure.infinitePi fun _ : ℤ => pairLevelLaw f i j c) P := by
  fin_cases c
  · exact hD.txJitterLevel_law i
  · exact hD.txJitterLevel_law j
  · exact hD.jitterLevel_law i j
  · exact hD.jitterLevel_law j i
  · exact hD.rxJitterLevel_law i
  · exact hD.rxJitterLevel_law j

/-- Each of the two message jitter sequences is i.i.d. -/
theorem hasLaw_msgJitter (hD : Prior m f P D) (i j : H) (l : Fin 2) :
    HasLaw (fun ω => partSeq (msgJitterParts i j l)
        ((D ω).part (GenerativeWorld.refOrientation H) (msgJitterParts i j l)))
      (Measure.infinitePi fun _ : ℕ => msgJitterLaw f i j l) P := by
  fin_cases l
  · exact hD.pktJitter_law i j
  · exact hD.pktJitter_law j i

/-- A message of a slot is kept with probability one minus the loss probability of its link. -/
theorem measure_msgDrop_false (hD : Prior m f P D) (i j : H) (qi qj : ℕ → ℕ) {K : ℕ}
    (lk : Fin 2 × Fin K) :
    P {ω | partDrop (msgDropParts i j qi qj lk)
        ((D ω).part (GenerativeWorld.refOrientation H) (msgDropParts i j qi qj lk)) = false}
      = ENNReal.ofReal (1 - msgLoss f i j lk.1) := by
  obtain ⟨l, k⟩ := lk
  fin_cases l
  · have hlaw := hD.dropped_law i j (qi k)
    show P ((fun ω => (D ω).dropped i j (qi k)) ⁻¹' {false}) = _
    rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton false),
      hlaw.map_eq]
    simp [dropLaw, msgLoss]
  · have hlaw := hD.dropped_law j i (qj k)
    show P ((fun ω => (D ω).dropped j i (qj k)) ⁻¹' {false}) = _
    rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton false),
      hlaw.map_eq]
    simp [dropLaw, msgLoss]

/-- The outcomes in which the fresh draws of slot `k` are good, read from versions `Z'` of the
parts (`freshOK`): the six jitter levels at the indices `n` and the two message jitters of the
slot are at most `ε / 8`, and neither message of the slot is dropped. -/
def freshOK (Z' : (p : Part H R) → Ω → p.Val) (i j : H) (qi qj : ℕ → ℕ) (ε : ℝ) {K : ℕ}
    (n : Fin 6 → ℤ) (k : Fin K) : Set Ω :=
  {ω | (∀ c, partLevel (pairLevelParts i j c) (Z' (pairLevelParts i j c) ω) (n c) ≤ ε / 8)
    ∧ (∀ l, partSeq (msgJitterParts i j l) (Z' (msgJitterParts i j l) ω) (msgIdx qi qj l k)
      ≤ ε / 8)
    ∧ ∀ l, partDrop (msgDropParts i j qi qj (l, k)) (Z' (msgDropParts i j qi qj (l, k)) ω)
      = false}

/-- **Fresh draws at distinct indices are independent** (`measure_iInter_freshOK`). Let `Z'` be
measurable versions of the parts of a draw of the streaming prior, and for each level `c` let
the level indices `n k c` of the slots `k ∈ F` be distinct, or let the level law of `c` put all
its mass at or below `ε / 8`. Then the fresh draws of all slots of `F` are good with probability
`freshProb f i j ε ^ F.card`. -/
theorem measure_iInter_freshOK (hD : Prior m f P D) {i j : H} (hij : i ≠ j) {qi qj : ℕ → ℕ}
    (hqi : Function.Injective qi) (hqj : Function.Injective qj) {K : ℕ}
    {Z' : (p : Part H R) → Ω → p.Val} (hZ'm : ∀ p, Measurable (Z' p))
    (hZ'ae : ∀ p, (fun ω => (D ω).part (GenerativeWorld.refOrientation H) p) =ᵐ[P] Z' p)
    (F : Finset (Fin K)) {n : Fin K → Fin 6 → ℤ} {ε : ℝ}
    (hn : ∀ c, Set.InjOn (fun k => n k c) F ∨ pairLevelLaw f i j c (Set.Iic (ε / 8)) = 1) :
    P (⋂ k ∈ F, freshOK Z' i j qi qj ε (n k) k) = freshProb f i j ε ^ F.card := by
  classical
  have _ := hD.prob
  have hind : iIndepFun (fun y => Z' (levelMessageParts (R := R) i j qi qj (K := K) y)) P :=
    ((hD.independent (GenerativeWorld.refOrientation H)).congr hZ'ae).precomp
      (levelMessageParts_injective hij hqi hqj)
  have hset : (⋂ k ∈ F, freshOK Z' i j qi qj ε (n k) k)
      = ⋂ y ∈ (Finset.univ : Finset (Fin 6 ⊕ (Fin 2 ⊕ (Fin 2 × Fin K)))),
          Z' (levelMessageParts i j qi qj y) ⁻¹' freshSet i j qi qj ε F n y := by
    ext ω
    simp only [Set.mem_iInter, Finset.mem_univ, forall_const, Set.mem_preimage]
    constructor
    · intro h y
      rcases y with c | l | ⟨l, k₀⟩
      · exact fun k hk => (h k hk).1 c
      · exact fun k hk => (h k hk).2.1 l
      · show Z' _ ω ∈ (if k₀ ∈ F then _ else Set.univ)
        split_ifs with hk₀
        · exact (h k₀ hk₀).2.2 l
        · exact Set.mem_univ _
    · intro h k hk
      refine ⟨fun c => h (.inl c) k hk, fun l => h (.inr (.inl l)) k hk, fun l => ?_⟩
      have h' := h (.inr (.inr (l, k)))
      simp only [freshSet, hk, ↓reduceIte] at h'
      exact h'
  rw [hset, (iIndepFun_iff_measure_inter_preimage_eq_mul.1 hind) Finset.univ
    (fun y _ => measurableSet_freshSet i j qi qj ε F n y)]
  -- the six level parts
  have hlev : ∀ c, P (Z' (levelMessageParts i j qi qj (.inl c)) ⁻¹'
      freshSet i j qi qj ε F n (.inl c)) = pairLevelLaw f i j c (Set.Iic (ε / 8)) ^ F.card := by
    intro c
    have hlaw := hasLaw_pairLevel hD i j c
    have hae : (fun ω => pairLevel i j c (D ω)) =ᵐ[P]
        fun ω => partLevel (pairLevelParts i j c) (Z' (pairLevelParts i j c) ω) :=
      (hZ'ae (pairLevelParts i j c)).fun_comp (partLevel (pairLevelParts i j c))
    have hm : Measurable fun ω => partLevel (pairLevelParts i j c) (Z' (pairLevelParts i j c) ω) :=
      (measurable_partLevel _).comp (hZ'm _)
    have hcyl : {v : ℤ → ℝ | ∀ k ∈ F, v (n k c) ≤ ε / 8}
        = Set.pi ↑(F.image fun k => n k c) fun _ => Set.Iic (ε / 8) := by
      ext v
      simp [Set.mem_pi]
    have hS : MeasurableSet {v : ℤ → ℝ | ∀ k ∈ F, v (n k c) ≤ ε / 8} := by
      rw [hcyl]
      exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ => measurableSet_Iic
    calc P (Z' (levelMessageParts i j qi qj (.inl c)) ⁻¹' freshSet i j qi qj ε F n (.inl c))
        = P ((fun ω => partLevel (pairLevelParts i j c) (Z' (pairLevelParts i j c) ω)) ⁻¹'
            {v | ∀ k ∈ F, v (n k c) ≤ ε / 8}) := rfl
      _ = (P.map fun ω => pairLevel i j c (D ω)) {v | ∀ k ∈ F, v (n k c) ≤ ε / 8} := by
        rw [Measure.map_congr hae, Measure.map_apply hm hS]
      _ = Measure.infinitePi (fun _ : ℤ => pairLevelLaw f i j c)
            {v | ∀ k ∈ F, v (n k c) ≤ ε / 8} := by
        rw [hlaw.map_eq]
      _ = pairLevelLaw f i j c (Set.Iic (ε / 8)) ^ F.card := by
        rw [hcyl, Measure.infinitePi_pi (μ := fun _ : ℤ => pairLevelLaw f i j c)
          (s := F.image fun k => n k c) (t := fun _ => Set.Iic (ε / 8))
          fun _ _ => measurableSet_Iic, Finset.prod_const]
        rcases hn c with hinj | hone
        · rw [Finset.card_image_of_injOn hinj]
        · rw [hone, one_pow, one_pow]
  -- the two message jitter parts
  have hinj : ∀ l, Set.InjOn (fun k => msgIdx qi qj l k) (F : Set (Fin K)) := by
    intro l
    fin_cases l
    · intro a _ b _ h
      exact Fin.ext (hqi (by simpa [msgIdx] using h))
    · intro a _ b _ h
      exact Fin.ext (hqj (by simpa [msgIdx] using h))
  have hmsg : ∀ l, P (Z' (levelMessageParts i j qi qj (.inr (.inl l))) ⁻¹'
      freshSet i j qi qj ε F n (.inr (.inl l)))
        = msgJitterLaw f i j l (Set.Iic (ε / 8)) ^ F.card := by
    intro l
    have hlaw := hasLaw_msgJitter hD i j l
    have hae : (fun ω => partSeq (msgJitterParts i j l)
        ((D ω).part (GenerativeWorld.refOrientation H) (msgJitterParts i j l))) =ᵐ[P]
        fun ω => partSeq (msgJitterParts i j l) (Z' (msgJitterParts i j l) ω) :=
      (hZ'ae (msgJitterParts i j l)).fun_comp (partSeq (msgJitterParts i j l))
    have hm : Measurable fun ω => partSeq (msgJitterParts i j l) (Z' (msgJitterParts i j l) ω) :=
      (measurable_partSeq _).comp (hZ'm _)
    have hcyl : {v : ℕ → ℝ | ∀ k ∈ F, v (msgIdx qi qj l k) ≤ ε / 8}
        = Set.pi ↑(F.image fun k => msgIdx qi qj l k) fun _ => Set.Iic (ε / 8) := by
      ext v
      simp [Set.mem_pi]
    have hS : MeasurableSet {v : ℕ → ℝ | ∀ k ∈ F, v (msgIdx qi qj l k) ≤ ε / 8} := by
      rw [hcyl]
      exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ => measurableSet_Iic
    calc P (Z' (levelMessageParts i j qi qj (.inr (.inl l))) ⁻¹'
          freshSet i j qi qj ε F n (.inr (.inl l)))
        = P ((fun ω => partSeq (msgJitterParts i j l) (Z' (msgJitterParts i j l) ω)) ⁻¹'
            {v | ∀ k ∈ F, v (msgIdx qi qj l k) ≤ ε / 8}) := rfl
      _ = (P.map fun ω => partSeq (msgJitterParts i j l)
            ((D ω).part (GenerativeWorld.refOrientation H) (msgJitterParts i j l)))
            {v | ∀ k ∈ F, v (msgIdx qi qj l k) ≤ ε / 8} := by
        rw [Measure.map_congr hae, Measure.map_apply hm hS]
      _ = Measure.infinitePi (fun _ : ℕ => msgJitterLaw f i j l)
            {v | ∀ k ∈ F, v (msgIdx qi qj l k) ≤ ε / 8} := by
        rw [hlaw.map_eq]
      _ = msgJitterLaw f i j l (Set.Iic (ε / 8)) ^ F.card := by
        rw [hcyl, Measure.infinitePi_pi (μ := fun _ : ℕ => msgJitterLaw f i j l)
          (s := F.image fun k => msgIdx qi qj l k) (t := fun _ => Set.Iic (ε / 8))
          fun _ _ => measurableSet_Iic, Finset.prod_const, Finset.card_image_of_injOn (hinj l)]
  -- the drop parts
  have hdrop : ∀ l k₀, P (Z' (levelMessageParts i j qi qj (.inr (.inr (l, k₀)))) ⁻¹'
      freshSet i j qi qj ε F n (.inr (.inr (l, k₀))))
        = if k₀ ∈ F then ENNReal.ofReal (1 - msgLoss f i j l) else 1 := by
    intro l k₀
    by_cases hk₀ : k₀ ∈ F
    · have e : Z' (levelMessageParts i j qi qj (.inr (.inr (l, k₀)))) ⁻¹'
          freshSet i j qi qj ε F n (.inr (.inr (l, k₀)))
          = {ω | partDrop (msgDropParts i j qi qj (l, k₀))
              (Z' (msgDropParts i j qi qj (l, k₀)) ω) = false} := by
        ext ω
        simp [freshSet, hk₀, levelMessageParts]
      simp only [hk₀, ↓reduceIte]
      rw [e, ← measure_msgDrop_false hD i j qi qj (l, k₀)]
      refine measure_congr ?_
      filter_upwards [hZ'ae (msgDropParts i j qi qj (l, k₀))] with ω hω
      rw [hω]
    · simp [freshSet, hk₀, levelMessageParts]
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_prod_type]
  simp only [hlev, hmsg, hdrop]
  have hite : ∀ l, ∏ k₀ : Fin K, (if k₀ ∈ F then ENNReal.ofReal (1 - msgLoss f i j l) else 1)
      = ENNReal.ofReal (1 - msgLoss f i j l) ^ F.card := by
    intro l
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  simp only [hite]
  rw [Finset.prod_pow, Finset.prod_pow, Finset.prod_pow, freshProb]
  ring

/-- The σ-algebra generated by the versions `Z'` of the fifteen episode and count parts between
`i` and `j`. -/
abbrev pauseCountSigma (Z' : (p : Part H R) → Ω → p.Val) (i j : H) : MeasurableSpace Ω :=
  ⨆ p ∈ Set.range (pauseCountParts (R := R) i j), MeasurableSpace.comap (Z' p) inferInstance

/-- The σ-algebra generated by the versions `Z'` of the level and message parts of the slots
`k < K`. -/
abbrev levelMessageSigma (Z' : (p : Part H R) → Ω → p.Val) (i j : H) (qi qj : ℕ → ℕ) (K : ℕ) :
    MeasurableSpace Ω :=
  ⨆ p ∈ Set.range (levelMessageParts (R := R) i j qi qj (K := K)),
    MeasurableSpace.comap (Z' p) inferInstance

omit [MeasurableSpace Ω] in
/-- The events of `freshOK` are measurable with respect to the level and message parts. -/
theorem measurableSet_freshOK (Z' : (p : Part H R) → Ω → p.Val) (i j : H) (qi qj : ℕ → ℕ)
    (ε : ℝ) {K : ℕ} (n : Fin 6 → ℤ) (k : Fin K) :
    MeasurableSet[levelMessageSigma Z' i j qi qj K] (freshOK Z' i j qi qj ε n k) := by
  have hle : ∀ y, MeasurableSpace.comap (Z' (levelMessageParts i j qi qj y)) inferInstance
      ≤ levelMessageSigma Z' i j qi qj K :=
    fun y => le_iSup₂ (f := fun p (_ : p ∈ Set.range (levelMessageParts (R := R) i j qi qj
      (K := K))) => MeasurableSpace.comap (Z' p) inferInstance) (levelMessageParts i j qi qj y)
      ⟨y, rfl⟩
  have h1 : ∀ c, MeasurableSet[levelMessageSigma Z' i j qi qj K]
      {ω | partLevel (pairLevelParts i j c) (Z' (pairLevelParts i j c) ω) (n c) ≤ ε / 8} := by
    intro c
    have hm : Measurable[levelMessageSigma Z' i j qi qj K]
        fun ω => partLevel (pairLevelParts i j c) (Z' (pairLevelParts i j c) ω) (n c) :=
      (((measurable_pi_apply _).comp (measurable_partLevel _)).comp
        (comap_measurable _)).mono (hle (.inl c)) le_rfl
    exact measurableSet_le hm measurable_const
  have h2 : ∀ l, MeasurableSet[levelMessageSigma Z' i j qi qj K]
      {ω | partSeq (msgJitterParts i j l) (Z' (msgJitterParts i j l) ω) (msgIdx qi qj l k)
        ≤ ε / 8} := by
    intro l
    have hm : Measurable[levelMessageSigma Z' i j qi qj K]
        fun ω => partSeq (msgJitterParts i j l) (Z' (msgJitterParts i j l) ω)
          (msgIdx qi qj l k) :=
      (((measurable_pi_apply _).comp (measurable_partSeq _)).comp
        (comap_measurable _)).mono (hle (.inr (.inl l))) le_rfl
    exact measurableSet_le hm measurable_const
  have h3 : ∀ l, MeasurableSet[levelMessageSigma Z' i j qi qj K]
      {ω | partDrop (msgDropParts i j qi qj (l, k)) (Z' (msgDropParts i j qi qj (l, k)) ω)
        = false} := by
    intro l
    have hm : Measurable[levelMessageSigma Z' i j qi qj K]
        fun ω => partDrop (msgDropParts i j qi qj (l, k))
          (Z' (msgDropParts i j qi qj (l, k)) ω) :=
      ((measurable_partDrop _).comp (comap_measurable _)).mono (hle (.inr (.inr (l, k)))) le_rfl
    exact hm (measurableSet_singleton false)
  have e : freshOK Z' i j qi qj ε n k
      = ((⋂ c, {ω | partLevel (pairLevelParts i j c) (Z' (pairLevelParts i j c) ω) (n c)
          ≤ ε / 8})
        ∩ ⋂ l, {ω | partSeq (msgJitterParts i j l) (Z' (msgJitterParts i j l) ω)
          (msgIdx qi qj l k) ≤ ε / 8})
        ∩ ⋂ l, {ω | partDrop (msgDropParts i j qi qj (l, k))
          (Z' (msgDropParts i j qi qj (l, k)) ω) = false} := by
    ext ω
    simp [freshOK, and_assoc]
  rw [e]
  exact ((MeasurableSet.iInter h1).inter (MeasurableSet.iInter h2)).inter
    (MeasurableSet.iInter h3)

/-- **All fresh draws of distinct slots fail together rarely**
(`measure_iInter_compl_freshOK_eq`): under the hypotheses of `measure_iInter_freshOK`, the fresh
draws of every slot of `F` fail with probability `(1 - freshProb f i j ε) ^ F.card`. -/
theorem measure_iInter_compl_freshOK_eq (hD : Prior m f P D) {i j : H} (hij : i ≠ j)
    {qi qj : ℕ → ℕ} (hqi : Function.Injective qi) (hqj : Function.Injective qj) {K : ℕ}
    {Z' : (p : Part H R) → Ω → p.Val} (hZ'm : ∀ p, Measurable (Z' p))
    (hZ'ae : ∀ p, (fun ω => (D ω).part (GenerativeWorld.refOrientation H) p) =ᵐ[P] Z' p)
    (F : Finset (Fin K)) {n : Fin K → Fin 6 → ℤ} {ε : ℝ}
    (hn : ∀ c, Set.InjOn (fun k => n k c) F ∨ pairLevelLaw f i j c (Set.Iic (ε / 8)) = 1) :
    P (⋂ k ∈ F, (freshOK Z' i j qi qj ε (n k) k)ᶜ) = (1 - freshProb f i j ε) ^ F.card := by
  classical
  have _ := hD.prob
  have hmT : levelMessageSigma Z' i j qi qj K ≤ ‹MeasurableSpace Ω› :=
    iSup₂_le fun p _ => (hZ'm p).comap_le
  set E : F → Set Ω := fun k => freshOK Z' i j qi qj ε (n k) (k : Fin K) with hE
  have hEm : ∀ k, MeasurableSet (E k) := fun k =>
    hmT _ (measurableSet_freshOK Z' i j qi qj ε (n k) (k : Fin K))
  have hone : ∀ k : F, P (E k) = freshProb f i j ε := by
    intro k
    have h := measure_iInter_freshOK hD hij hqi hqj hZ'm hZ'ae {(k : Fin K)} (n := n) (ε := ε)
      (fun c => Or.inl (by rw [Finset.coe_singleton]; exact Set.injOn_singleton _ _))
    simpa [hE] using h
  have hind : iIndepSet E P := by
    rw [iIndepSet_iff_meas_biInter hEm]
    intro s
    have hs : (⋂ k ∈ s, E k) = ⋂ k ∈ s.map (Function.Embedding.subtype _),
        freshOK Z' i j qi qj ε (n k) k := by
      ext ω
      simp [hE]
    have hsubF : (↑(s.map (Function.Embedding.subtype _)) : Set (Fin K)) ⊆ ↑F := by
      intro x hx
      simp at hx
      obtain ⟨h, -⟩ := hx
      exact h
    rw [hs, measure_iInter_freshOK hD hij hqi hqj hZ'm hZ'ae _ (ε := ε)
      (fun c => (hn c).imp (fun h => h.mono hsubF) id), Finset.card_map]
    simp only [hone, Finset.prod_const]
  have hcompl := ((iIndepSet_iff_iIndep E P).1 hind).meas_biInter (S := Finset.univ)
    (s := fun k => (E k)ᶜ) fun k _ =>
      (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton _)).compl
  have hset : (⋂ k ∈ F, (freshOK Z' i j qi qj ε (n k) k)ᶜ) = ⋂ k ∈ (Finset.univ : Finset F),
      (E k)ᶜ := by
    ext ω
    simp [hE]
  rw [hset, hcompl]
  simp only [prob_compl_eq_one_sub (hEm _), hone, Finset.prod_const, Finset.card_univ,
    Fintype.card_coe]

/-- The probability that the fifteen episode and count processes between `i` and `j` start a slot
of length `2 Δ` well (`slotProb`): no pause, outage, or storm begins on the slot, and each of the
six jitters is redrawn on the slot's first half and not on its second half. As a product over the
fifteen processes and the two halves of the slot it is
`∏ p, exp (-2 λ_p Δ) * ∏ c, (1 - exp (-μ_c Δ)) exp (-μ_c Δ)` for the episode rates
`λ_p = pairEpisodeRate f i j p` and the redraw rates `μ_c = pairCountRate f i j c`. -/
noncomputable def slotProb (f : Member m) (i j : H) (Δ : ℝ) : ℝ≥0∞ :=
  ∏ ι : (Fin 9 ⊕ Fin 6) × Fin 2,
    if ι.1.isLeft = true ∨ ι.2 = 1 then ENNReal.ofReal (Real.exp (-(pauseCountRate f i j ι.1 * Δ)))
    else 1 - ENNReal.ofReal (Real.exp (-(pauseCountRate f i j ι.1 * Δ)))

/-- **Quiet slots are not rare** (`streaming_no_quiet_pingPong_tail_le`). In the streaming prior,
assume every part of a draw is almost everywhere measurable (`hpart_meas`) and the pause, outage,
shared-medium storm and channel storm lengths have sub-exponential tails with exponent `θ` and
moment bound `M` and `rate (M - 1) ≤ θ` (`MemberSubExp`, `MemberStable`, `hsubS`, `hstS`, `hsubC`,
`hstC`). For distinct hosts `i` and `j`, injective message numbers `qi` (from `i`) and `qj` (from
`j`), slots `(a₀ + 2 k Δ, a₀ + 2 k Δ + 2 Δ]` for `k < K` with `Δ > 0`, and `β ≥ 0`, `S` with
`n Δ + 9 (β + S) ≤ K Δ`, the probability that no slot is quiet (`Draw.QuietSlot`) is at most
`∑ p, (exp (-θ β) + exp (λ_p 2 K Δ (M - 1) - θ S)) + (1 - slotProb / 2) ^ n 2 ^ r
  + (1 - freshProb) ^ (r + 1)`
for every `r`. The first sum pays for a backlog above `β` at `a₀` and for more than `S` of episode
time on the window; the second term for fewer than `r + 1` slots that start with small Lindley
backlogs and have no new episode and fresh jitter redraws among at least `n` such slots; the last
for all of `r + 1` such slots having a bad fresh draw (`freshProb`). -/
theorem streaming_no_quiet_pingPong_tail_le (hD : Prior m f P D)
    (hpart_meas : ∀ o p, AEMeasurable (fun ω => (D ω).part o p) P) {θ M : ℝ}
    (hsub : MemberSubExp f θ M) (hst : MemberStable f θ M)
    (hsubS : ∀ h, SubExpLaw (f.stormLaw h) θ M) (hstS : ∀ h, f.stormRate h * (M - 1) ≤ θ)
    (hsubC : SubExpLaw f.channelStormLaw θ M) (hstC : f.channelStormRate * (M - 1) ≤ θ)
    {i j : H} (hij : i ≠ j) {qi qj : ℕ → ℕ} (hqi : Function.Injective qi)
    (hqj : Function.Injective qj) (a₀ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) (ε : ℝ) (K n r : ℕ) {β S : ℝ}
    (hβ : 0 ≤ β) (hnK : n * Δ + 9 * (β + S) ≤ K * Δ) :
    P {ω | ∀ k < K, ¬ Draw.QuietSlot (D ω) i j (a₀ + 2 * k * Δ) Δ ε (qi k) (qj k)}
      ≤ ∑ p : Fin 9, (ENNReal.ofReal (Real.exp (-θ * β))
          + ENNReal.ofReal (Real.exp (pairEpisodeRate f i j p * (2 * K * Δ) * (M - 1) - θ * S)))
        + (1 - slotProb f i j Δ / 2) ^ n * 2 ^ r + (1 - freshProb f i j ε) ^ (r + 1) := by
  classical
  have hP : IsProbabilityMeasure P := hD.prob
  set o := GenerativeWorld.refOrientation H with ho
  -- measurable versions of all parts
  set Z' : (p : Part H R) → Ω → p.Val := fun p => (hpart_meas o p).mk _ with hZ'_def
  have hZ'm : ∀ p, Measurable (Z' p) := fun p => (hpart_meas o p).measurable_mk
  have hZ'ae : ∀ p, (fun ω => (D ω).part o p) =ᵐ[P] Z' p := fun p => (hpart_meas o p).ae_eq_mk
  have hind' : iIndepFun Z' P := (hD.independent o).congr hZ'ae
  -- the half slots
  set t : ℕ → ℝ := fun n => a₀ + (n : ℝ) * Δ with ht
  have htmono : Monotone t := fun a b hab => by
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    simp only [ht]
    nlinarith
  have htsucc : ∀ n, t n + Δ = t (n + 1) := fun n => by
    simp only [ht]
    push_cast
    ring
  -- the fifteen episode and count paths, read from the measurable versions
  set path : (Fin 9 ⊕ Fin 6) → Ω → Time → ℝ := fun x ω =>
    episodePartPath (pauseCountParts i j x) (Z' (pauseCountParts i j x) ω) with hpath
  have hpathm : ∀ x s, Measurable fun ω => path x ω s := fun x s =>
    ((measurable_pi_apply s).comp (measurable_episodePartPath _)).comp (hZ'm _)
  set J : (Fin 9 ⊕ Fin 6) × ℕ → Ω → ℝ := fun xn ω =>
    path xn.1 ω (t (xn.2 + 1)) - path xn.1 ω (t xn.2) with hJ_def
  have hJind : iIndepFun J P := by
    refine iIndepFun_pairs (hind'.precomp (pauseCountParts_injective hij))
      (g := fun x k v => episodePartPath (pauseCountParts i j x) v (t (k + 1))
        - episodePartPath (pauseCountParts i j x) v (t k))
      (fun x k => ((measurable_pi_apply _).comp (measurable_episodePartPath _)).sub
        ((measurable_pi_apply _).comp (measurable_episodePartPath _))) fun x => ?_
    refine ((episodeProcess_pauseCountPath hD i j x).increments.nat htmono).congr fun k => ?_
    exact (hZ'ae (pauseCountParts i j x)).fun_comp
      (fun v => episodePartPath (pauseCountParts i j x) v (t (k + 1))
        - episodePartPath (pauseCountParts i j x) v (t k))
  -- the values of a slot: the growth of each path over each half of the slot
  set Y : ((Fin 9 ⊕ Fin 6) × Fin 2) × ℕ → Ω → ℝ := fun ιk =>
    J (ιk.1.1, 2 * ιk.2 + (ιk.1.2 : ℕ)) with hY_def
  have hYm : ∀ ιk, Measurable (Y ιk) := fun ιk => (hpathm _ _).sub (hpathm _ _)
  have hYind : iIndepFun Y P := by
    refine hJind.precomp (g := fun ιk : ((Fin 9 ⊕ Fin 6) × Fin 2) × ℕ =>
      (ιk.1.1, 2 * ιk.2 + (ιk.1.2 : ℕ))) ?_
    rintro ⟨⟨x, h⟩, k⟩ ⟨⟨x', h'⟩, k'⟩ e
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, e2⟩ := e
    have h1 : (h : ℕ) < 2 := h.isLt
    have h2 : (h' : ℕ) < 2 := h'.isLt
    have hk : k = k' := by omega
    have hh : h = h' := Fin.ext (by omega)
    rw [hk, hh]
  -- the Lindley recursions of the nine episode processes from `β`, one step per slot
  set U : Fin 9 → ℕ → Ω → ℝ := fun p k ω => lindleyFrom β (2 * Δ)
    (fun k' => Y ((.inl p, 0), k') ω + Y ((.inl p, 1), k') ω) k with hU_def
  have hUm : ∀ p k, Measurable[slotPast Y k] (U p k) := by
    intro p k
    induction k with
    | zero => exact measurable_const
    | succ k ih =>
      have hY0 : Measurable[slotPast Y (k + 1)] (Y ((.inl p, 0), k)) :=
        measurable_iff_comap_le.2 (comap_le_slotPast Y (Nat.lt_succ_self k) _)
      have hY1 : Measurable[slotPast Y (k + 1)] (Y ((.inl p, 1), k)) :=
        measurable_iff_comap_le.2 (comap_le_slotPast Y (Nat.lt_succ_self k) _)
      have ih' : Measurable[slotPast Y (k + 1)] (U p k) :=
        ih.mono (slotPast_mono Y (Nat.le_succ k)) le_rfl
      show Measurable[slotPast Y (k + 1)] fun ω =>
        max (U p k ω - 2 * Δ) 0 + max (Y ((.inl p, 0), k) ω + Y ((.inl p, 1), k) ω) 0
      exact ((ih'.sub_const _).max measurable_const).add ((hY0.add hY1).max measurable_const)
  set A : (Fin 9 ⊕ Fin 6) × Fin 2 → Set ℝ := fun ι =>
    if ι.1.isLeft = true ∨ ι.2 = 1 then {0} else Set.Ici 1 with hA_def
  have hA : ∀ ι, MeasurableSet (A ι) := fun ι => by
    simp only [hA_def]
    split_ifs
    · exact measurableSet_singleton 0
    · exact measurableSet_Ici
  set elig : ℕ → Set Ω := fun k => {ω | ∀ p, U p k ω ≤ Δ} with helig_def
  set succ : ℕ → Set Ω := fun k => ⋂ ι, Y (ι, k) ⁻¹' A ι with hsucc_def
  have helig : ∀ k, MeasurableSet[slotPast Y k] (elig k) := fun k => by
    have e : elig k = ⋂ p, {ω | U p k ω ≤ Δ} := by
      ext ω
      simp [helig_def]
    rw [e]
    exact MeasurableSet.iInter fun p => measurableSet_le (hUm p k) measurable_const
  have hsucc : ∀ k, MeasurableSet[slotPresent Y k] (succ k) := fun k =>
    MeasurableSet.iInter fun ι => comap_le_slotPresent Y k ι _ ⟨A ι, hA ι, rfl⟩
  have hsuccP : ∀ k, slotProb f i j Δ ≤ P (succ k) := by
    intro k
    have hindk : iIndepFun (fun ι => Y (ι, k)) P :=
      hYind.precomp (g := fun ι => (ι, k)) fun a b h => (Prod.ext_iff.1 h).1
    have hprod := (iIndepFun_iff_measure_inter_preimage_eq_mul.1 hindk) Finset.univ
      (sets := A) fun ι _ => hA ι
    have hsucc_eq : P (succ k) = ∏ ι, P (Y (ι, k) ⁻¹' A ι) := by
      rw [← hprod]
      congr 1
      ext ω
      simp [hsucc_def]
    -- the law of the growth of a path over a half slot
    have key : ∀ (x : Fin 9 ⊕ Fin 6) (hh : Fin 2) (s : Set ℝ), MeasurableSet s →
        P (Y ((x, hh), k) ⁻¹' s) = (P.map fun ω => pauseCountPath i j x (D ω)
          (t (2 * k + hh) + Δ) - pauseCountPath i j x (D ω) (t (2 * k + hh))) s := by
      intro x hh s hs
      have hae : (fun ω => pauseCountPath i j x (D ω) (t (2 * k + hh) + Δ)
          - pauseCountPath i j x (D ω) (t (2 * k + hh))) =ᵐ[P] Y ((x, hh), k) := by
        rw [htsucc]
        exact (hZ'ae (pauseCountParts i j x)).fun_comp
          (fun v => episodePartPath (pauseCountParts i j x) v (t (2 * k + hh + 1))
            - episodePartPath (pauseCountParts i j x) v (t (2 * k + hh)))
      rw [Measure.map_congr hae, Measure.map_apply (hYm _) hs]
    rw [hsucc_eq, slotProb]
    refine Finset.prod_le_prod fun ι _ => ?_
    obtain ⟨x, hh⟩ := ι
    rcases x with p | c
    · have h1 : A (Sum.inl p, hh) = {0} := by simp [hA_def]
      rw [h1, key _ _ _ (measurableSet_singleton 0)]
      simp only [Sum.isLeft_inl, true_or, ↓reduceIte]
      exact le_measure_inc_eq_zero (episodeProcess_pauseCountPath hD i j (.inl p)) _ hΔ.le
    · fin_cases hh
      · have h1 : A (Sum.inr c, 0) = Set.Ici 1 := by simp [hA_def]
        rw [show ((⟨0, by omega⟩ : Fin 2)) = 0 from rfl, h1, key _ _ _ measurableSet_Ici]
        simp only [Sum.isLeft_inr, Bool.false_eq_true, false_or, Fin.zero_eq_one_iff,
          OfNat.ofNat_ne_one, ↓reduceIte]
        exact le_measure_inc_ge_one (episodeProcess_pairCount hD i j c) _ hΔ.le
      · have h1 : A (Sum.inr c, 1) = {0} := by simp [hA_def]
        rw [show ((⟨1, by omega⟩ : Fin 2)) = 1 from rfl, h1, key _ _ _ (measurableSet_singleton 0)]
        simp only [Sum.isLeft_inr, Bool.false_eq_true, false_or, ↓reduceIte]
        exact le_measure_inc_eq_zero (episodeProcess_pairCount hD i j c) _ hΔ.le
  have hsp1 : slotProb f i j Δ ≤ 1 := (hsuccP 0).trans prob_le_one
  have hc0 : (1 : ℝ≥0∞) - slotProb f i j Δ / 2 ≠ 0 := by
    have h : slotProb f i j Δ / 2 < 1 :=
      calc slotProb f i j Δ / 2 ≤ 1 / 2 := ENNReal.div_le_div_right hsp1 2
        _ < 1 := ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top
    exact (tsub_pos_of_lt h).ne'
  have hc : ∀ k, 2⁻¹ * P (succ k) + P (succ k)ᶜ ≤ 1 - slotProb f i j Δ / 2 := by
    intro k
    have hsm : MeasurableSet (succ k) := slotPresent_le hYm k _ (hsucc k)
    rw [prob_compl_eq_one_sub hsm]
    have hx1 : P (succ k) ≤ 1 := prob_le_one
    have hsx := hsuccP k
    have htop : slotProb f i j Δ / 2 ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp) (ENNReal.div_le_div_right hsp1 2)
    refine ENNReal.le_sub_of_add_le_left htop ?_
    calc slotProb f i j Δ / 2 + (2⁻¹ * P (succ k) + (1 - P (succ k)))
        ≤ P (succ k) / 2 + (2⁻¹ * P (succ k) + (1 - P (succ k))) := by gcongr
      _ = P (succ k) + (1 - P (succ k)) := by
        rw [← add_assoc, ENNReal.div_eq_inv_mul, ← add_mul, ENNReal.inv_two_add_inv_two,
          one_mul]
      _ = 1 := add_tsub_cancel_of_le hx1
  have htrials := measure_few_successes_le_of_indep (slotPast_le hYm) (slotPresent_le hYm)
    (slotPast_mono Y) (slotPresent_le_slotPast_succ Y) (indep_slotPast_slotPresent hYm hYind)
    hsucc helig (z := 2⁻¹) (by simp) (ENNReal.inv_le_one.2 one_le_two) hc0 tsub_le_self hc K r n
  -- the outcomes on which the measurable versions agree with the draw
  set allP : (Fin 9 ⊕ Fin 6) ⊕ (Fin 6 ⊕ (Fin 2 ⊕ (Fin 2 × Fin K))) → Part H R :=
    Sum.elim (pauseCountParts i j) (levelMessageParts i j qi qj) with hallP
  set G : Set Ω := {ω | ∀ y, (D ω).part (GenerativeWorld.refOrientation H) (allP y)
    = Z' (allP y) ω} with hG_def
  have hG0 : P Gᶜ = 0 := by
    have h : ∀ᵐ ω ∂P, ∀ y, (D ω).part (GenerativeWorld.refOrientation H) (allP y)
        = Z' (allP y) ω := ae_all_iff.2 fun y => hZ'ae (allP y)
    rw [hG_def, Set.compl_ofPred]
    exact ae_iff.1 h
  have hpathG : ∀ ω ∈ G, ∀ x s, path x ω s = pauseCountPath i j x (D ω) s := by
    intro ω hω x s
    have h : (D ω).part (GenerativeWorld.refOrientation H) (pauseCountParts i j x)
        = Z' (pauseCountParts i j x) ω := hω (.inl x)
    show episodePartPath _ (Z' _ ω) s = episodePartPath _ ((D ω).part _ _) s
    rw [h]
  have hYG : ∀ ω ∈ G, ∀ x (hh : Fin 2) (k : ℕ), Y ((x, hh), k) ω
      = pauseCountPath i j x (D ω) (t (2 * k + hh + 1))
        - pauseCountPath i j x (D ω) (t (2 * k + hh)) := by
    intro ω hω x hh k
    show path x ω _ - path x ω _ = _
    rw [hpathG ω hω, hpathG ω hω]
  have hslot : ∀ ω ∈ G, ∀ p (k : ℕ), Y ((.inl p, 0), k) ω + Y ((.inl p, 1), k) ω
      = pairEpisodePath i j p (D ω) (t (2 * (k + 1))) - pairEpisodePath i j p (D ω) (t (2 * k)) :=
    by
    intro ω hω p k
    rw [hYG ω hω, hYG ω hω]
    have e1 : 2 * k + ((1 : Fin 2) : ℕ) + 1 = 2 * (k + 1) := by simp; ring
    have e2 : 2 * k + ((1 : Fin 2) : ℕ) = 2 * k + ((0 : Fin 2) : ℕ) + 1 := by simp
    rw [e1, e2]
    simp only [Fin.val_zero, add_zero]
    show _ = pauseCountPath i j (.inl p) (D ω) _ - pauseCountPath i j (.inl p) (D ω) _
    ring
  have htime : ∀ k : ℕ, t (2 * k) = a₀ + 2 * k * Δ ∧ t (2 * k + 1) = a₀ + 2 * k * Δ + Δ
      ∧ t (2 * (k + 1)) = a₀ + 2 * k * Δ + 2 * Δ := fun k => by
    simp only [ht]
    push_cast
    refine ⟨by ring, by ring, by ring⟩
  -- the events that the bound pays for
  set E₁ : Set Ω := ⋃ p : Fin 9, {ω | β < backlogM (pairEpisodePath i j p (D ω)) a₀} with hE₁
  set E₂ : Set Ω := ⋃ p : Fin 9, {ω | S ≤ pairEpisodePath i j p (D ω) (a₀ + 2 * K * Δ)
    - pairEpisodePath i j p (D ω) a₀} with hE₂
  set E₃ : Set Ω := {ω | ∑ k ∈ Finset.range K, (elig k ∩ succ k).indicator (fun _ => (1 : ℕ)) ω
      ≤ r ∧ n ≤ ∑ k ∈ Finset.range K, (elig k).indicator (fun _ => (1 : ℕ)) ω} with hE₃
  have hμ : ∀ p, SubExpLaw (pairEpisodeLength f i j p) θ M := by
    intro p
    fin_cases p
    · exact hsub.host i
    · exact hsub.host j
    · exact hsub.link i j
    · exact hsub.link j i
    · exact hsub.outage i j
    · exact hsub.outage j i
    · exact hsubS i
    · exact hsubS j
    · exact hsubC
  have hstab : ∀ p, pairEpisodeRate f i j p * (M - 1) ≤ θ := by
    intro p
    fin_cases p
    · exact hst.host i
    · exact hst.host j
    · exact hst.link i j
    · exact hst.link j i
    · exact hst.outage i j
    · exact hst.outage j i
    · exact hstS i
    · exact hstS j
    · exact hstC
  have hPE₁ : P E₁ ≤ ∑ p : Fin 9, ENNReal.ofReal (Real.exp (-θ * β)) :=
    (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun p _ =>
      measure_backlogM_gt_le_of_subExp (episodeProcess_pairEpisodePath hD i j p)
        (hμ p) (hstab p) a₀ hβ)
  have hPE₂ : P E₂ ≤ ∑ p : Fin 9,
      ENNReal.ofReal (Real.exp (pairEpisodeRate f i j p * (2 * K * Δ) * (M - 1) - θ * S)) :=
    (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun p _ =>
      measure_inc_ge_le_of_subExp (episodeProcess_pairEpisodePath hD i j p) (hμ p) a₀
        (by positivity) S)
  have hPE₃ : P E₃ ≤ (1 - slotProb f i j Δ / 2) ^ n * 2 ^ r := by
    refine htrials.trans_eq ?_
    rw [ENNReal.inv_pow, inv_inv]
  -- the index of the fresh levels of every slot, and the slots whose draws are flagged
  set C : Ω → (Fin K → Bool) × (Fin K → Fin 6 → ℤ) := fun ω =>
    (fun k => decide (ω ∈ elig k ∧ ω ∈ succ k),
      fun k c => ⌊path (.inr c) ω (t (2 * k + 1))⌋) with hC_def
  set flagged : (Fin K → Bool) → Finset (Fin K) := fun b =>
    Finset.univ.filter fun k => b k = true with hflagged
  set B : Set ((Fin K → Bool) × (Fin K → Fin 6 → ℤ)) := {a | (flagged a.1).card ≤ r
    ∨ ∃ c, ¬ Set.InjOn (fun k => a.2 k c) ↑(flagged a.1)} with hB_def
  set Ea : (Fin K → Bool) × (Fin K → Fin 6 → ℤ) → Set Ω := fun a =>
    ⋂ k ∈ flagged a.1, (freshOK Z' i j qi qj ε (a.2 k) k)ᶜ with hEa_def
  -- the episode and count parts are independent of the level and message parts
  have hmS_le : pauseCountSigma Z' i j ≤ ‹MeasurableSpace Ω› :=
    iSup₂_le fun p _ => (hZ'm p).comap_le
  have hST : Indep (pauseCountSigma Z' i j) (levelMessageSigma Z' i j qi qj K) P :=
    indep_iSup_of_disjoint (m := fun p => MeasurableSpace.comap (Z' p) inferInstance)
      (fun p => (hZ'm p).comap_le) ((iIndepFun_iff_iIndep _ _ _).1 hind')
      (disjoint_range_pauseCountParts i j qi qj K)
  have hpathmS : ∀ x s, Measurable[pauseCountSigma Z' i j] fun ω => path x ω s := fun x s =>
    (((measurable_pi_apply s).comp (measurable_episodePartPath _)).comp (comap_measurable _)).mono
      (le_iSup₂ (f := fun p (_ : p ∈ Set.range (pauseCountParts (R := R) i j)) =>
        MeasurableSpace.comap (Z' p) inferInstance) (pauseCountParts i j x) ⟨x, rfl⟩) le_rfl
  have hYmS : ∀ ιk, Measurable[pauseCountSigma Z' i j] (Y ιk) := fun ιk =>
    (hpathmS _ _).sub (hpathmS _ _)
  have hpastS : ∀ k, slotPast Y k ≤ pauseCountSigma Z' i j := fun k =>
    iSup₂_le fun pk _ => (hYmS pk).comap_le
  have hpresS : ∀ k, slotPresent Y k ≤ pauseCountSigma Z' i j := fun k =>
    iSup₂_le fun pk _ => (hYmS pk).comap_le
  have hCm : Measurable[pauseCountSigma Z' i j] C := by
    refine @measurable_to_countable' _ Ω _ _ (pauseCountSigma Z' i j) _ fun a => ?_
    have e : C ⁻¹' {a} = (⋂ k : Fin K, {ω | decide (ω ∈ elig k ∧ ω ∈ succ k) = a.1 k})
        ∩ ⋂ k : Fin K, ⋂ c, {ω | ⌊path (.inr c) ω (t (2 * k + 1))⌋ = a.2 k c} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
        hC_def, Prod.ext_iff, funext_iff]
      rfl
    rw [e]
    refine MeasurableSet.inter (MeasurableSet.iInter fun k => ?_)
      (MeasurableSet.iInter fun k => MeasurableSet.iInter fun c =>
        (Int.measurable_floor.comp (hpathmS _ _)) (measurableSet_singleton _))
    have hE : MeasurableSet[pauseCountSigma Z' i j] (elig k ∩ succ k) :=
      (hpastS k _ (helig k)).inter (hpresS k _ (hsucc k))
    cases hb : a.1 k
    · convert hE.compl using 1
      ext ω
      simp only [Set.mem_ofPred_eq, decide_eq_false_iff_not, Set.mem_compl_iff,
        Set.mem_inter_iff]
    · convert hE using 1
      ext ω
      simp only [Set.mem_ofPred_eq, decide_eq_true_eq, Set.mem_inter_iff]
  have hindC : Indep (MeasurableSpace.comap C inferInstance)
      (levelMessageSigma Z' i j qi qj K) P :=
    indep_of_indep_of_le_left hST hCm.comap_le
  have hEa : ∀ a, MeasurableSet[levelMessageSigma Z' i j qi qj K] (Ea a) := fun a =>
    Finset.measurableSet_biInter _ fun k _ =>
      (measurableSet_freshOK Z' i j qi qj ε (a.2 k) k).compl
  have hca : ∀ a ∉ B, P (Ea a) ≤ (1 - freshProb f i j ε) ^ (r + 1) := by
    intro a ha
    have ha' : r < (flagged a.1).card ∧ ∀ c, Set.InjOn (fun k => a.2 k c) ↑(flagged a.1) := by
      have h : ¬ ((flagged a.1).card ≤ r ∨ ∃ c, ¬ Set.InjOn (fun k => a.2 k c) ↑(flagged a.1)) :=
        ha
      simp only [not_or, not_le, not_exists, not_not] at h
      exact h
    rw [hEa_def, measure_iInter_compl_freshOK_eq hD hij hqi hqj hZ'm hZ'ae _ (ε := ε)
      fun c => Or.inl (ha'.2 c)]
    exact pow_le_pow_right_of_le_one' tsub_le_self ha'.1
  -- a flagged slot whose fresh draws are good is quiet
  have hcover : ∀ ω ∈ {ω | ∀ k < K, ¬ Draw.QuietSlot (D ω) i j (a₀ + 2 * k * Δ) Δ ε (qi k)
      (qj k)} ∩ (G ∩ E₁ᶜ), C ω ∈ B ∨ ω ∈ Ea (C ω) := by
    rintro ω ⟨hnq, hGω, hE₁ω⟩
    by_cases hB : C ω ∈ B
    · exact Or.inl hB
    right
    simp only [hEa_def, Set.mem_iInter, Set.mem_compl_iff]
    intro k hk hfresh
    have hk' : ω ∈ elig k ∧ ω ∈ succ k := by
      simpa [hflagged, hC_def] using hk
    have hsk : ∀ ι, Y (ι, (k : ℕ)) ω ∈ A ι := by
      have h := hk'.2
      simpa [hsucc_def] using h
    apply hnq k k.isLt
    obtain ⟨h0, h1, h2⟩ := htime k
    have hd := hD.shaped ω
    refine Draw.quietSlot_of_grid (β := β) hd hΔ (fun p => ?_) (fun p => ?_) (fun p => ?_)
      (fun c => ?_)
      (fun c => ?_) ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · have h : ¬ ω ∈ E₁ := hE₁ω
      have h' : ¬ β < backlogM (pairEpisodePath i j p (D ω)) a₀ := fun hlt =>
        h (Set.mem_iUnion.2 ⟨p, hlt⟩)
      rw [← backlogM_eq_backlog ((episodeProcess_pairEpisodePath hD i j p).monotone ω)
        ((episodeProcess_pairEpisodePath hD i j p).rightContinuous ω)]
      exact not_lt.1 h'
    · have hU := hk'.1 p
      have e : (fun k' => Y ((.inl p, 0), k') ω + Y ((.inl p, 1), k') ω)
          = fun k' : ℕ => pairEpisodePath i j p (D ω) (a₀ + ((k' : ℝ) + 1) * (2 * Δ))
            - pairEpisodePath i j p (D ω) (a₀ + (k' : ℝ) * (2 * Δ)) := by
        funext k'
        rw [hslot ω hGω p k']
        simp only [ht]
        push_cast
        ring_nf
      simp only [hU_def] at hU
      rwa [e] at hU
    · have hy0 := hsk ((.inl p, 0))
      have hy1 := hsk ((.inl p, 1))
      simp only [hA_def, Sum.isLeft_inl, true_or, ↓reduceIte,
        Set.mem_singleton_iff] at hy0 hy1
      have hs := hslot ω hGω p k
      rw [hy0, hy1, zero_add] at hs
      rw [← h2, ← h0]
      linarith
    · have hy := hsk ((.inr c, 1))
      simp only [hA_def, Sum.isLeft_inr, Bool.false_eq_true, false_or, ↓reduceIte,
        Set.mem_singleton_iff] at hy
      rw [hYG ω hGω] at hy
      rw [← h2, ← h1]
      have e : 2 * (k : ℕ) + ((1 : Fin 2) : ℕ) + 1 = 2 * ((k : ℕ) + 1) := by simp; ring
      have e' : 2 * (k : ℕ) + ((1 : Fin 2) : ℕ) = 2 * (k : ℕ) + 1 := by simp
      rw [e, e'] at hy
      show pairCount i j c (D ω) _ = pairCount i j c (D ω) _
      have : pauseCountPath i j (.inr c) (D ω) (t (2 * ((k : ℕ) + 1)))
          = pauseCountPath i j (.inr c) (D ω) (t (2 * (k : ℕ) + 1)) := by linarith
      exact this
    · have hl := hfresh.1 c
      have hGl : (D ω).part (GenerativeWorld.refOrientation H) (pairLevelParts i j c)
          = Z' (pairLevelParts i j c) ω := hGω (.inr (.inl c))
      rw [← hGl] at hl
      have hidx : (C ω).2 k c = ⌊pairCount i j c (D ω) (a₀ + 2 * k * Δ + Δ)⌋ := by
        show ⌊path (.inr c) ω (t (2 * k + 1))⌋ = _
        rw [hpathG ω hGω, h1]
        rfl
      rw [hidx] at hl
      exact hl
    · have hl := hfresh.2.1 0
      have hGl : (D ω).part (GenerativeWorld.refOrientation H) (msgJitterParts i j 0)
          = Z' (msgJitterParts i j 0) ω := hGω (.inr (.inr (.inl 0)))
      rw [← hGl] at hl
      exact hl
    · have hl := hfresh.2.1 1
      have hGl : (D ω).part (GenerativeWorld.refOrientation H) (msgJitterParts i j 1)
          = Z' (msgJitterParts i j 1) ω := hGω (.inr (.inr (.inl 1)))
      rw [← hGl] at hl
      exact hl
    · have hl := hfresh.2.2 0
      have hGl : (D ω).part (GenerativeWorld.refOrientation H) (msgDropParts i j qi qj (0, k))
          = Z' (msgDropParts i j qi qj (0, k)) ω := hGω (.inr (.inr (.inr (0, k))))
      rw [← hGl] at hl
      exact hl
    · have hl := hfresh.2.2 1
      have hGl : (D ω).part (GenerativeWorld.refOrientation H) (msgDropParts i j qi qj (1, k))
          = Z' (msgDropParts i j qi qj (1, k)) ω := hGω (.inr (.inr (.inr (1, k))))
      rw [← hGl] at hl
      exact hl
  -- outside the null set and the events `E₂`, `E₃`, the index of the flagged slots is good
  have hCB : C ⁻¹' B ⊆ (Gᶜ ∪ E₂) ∪ E₃ := by
    intro ω hω
    by_contra hno
    simp only [Set.mem_union, not_or, Set.mem_compl_iff, not_not] at hno
    obtain ⟨⟨hGω, hE₂ω⟩, hE₃ω⟩ := hno
    -- at least `n` slots are eligible
    have hcardp : ∀ p : Fin 9,
        (((Finset.range K).filter fun k => Δ < U p k ω).card : ℝ) * Δ ≤ β + S := by
      intro p
      have hb := card_gt_mul_le_of_lindley (b := fun k => U p k ω)
        (J := fun k => max (Y ((.inl p, 0), k) ω + Y ((.inl p, 1), k) ω) 0) (D := 2 * Δ)
        hΔ.le (by linarith) (fun k => lindleyFrom_nonneg hβ _ _ k) (fun k => le_rfl) K
      have hmono := (episodeProcess_pairEpisodePath hD i j p).monotone ω
      have hterm : ∀ k : ℕ, max (Y ((.inl p, 0), k) ω + Y ((.inl p, 1), k) ω) 0
          = pairEpisodePath i j p (D ω) (t (2 * (k + 1)))
            - pairEpisodePath i j p (D ω) (t (2 * k)) := by
        intro k
        rw [hslot ω hGω p k]
        exact max_eq_left (sub_nonneg.2 (hmono (htmono (by omega))))
      have hsum : ∑ k ∈ Finset.range K, max (Y ((.inl p, 0), k) ω + Y ((.inl p, 1), k) ω) 0
          = pairEpisodePath i j p (D ω) (a₀ + 2 * K * Δ) - pairEpisodePath i j p (D ω) a₀ := by
        rw [Finset.sum_congr rfl fun k _ => hterm k,
          Finset.sum_range_sub (fun k => pairEpisodePath i j p (D ω) (t (2 * k)))]
        simp only [ht]
        push_cast
        ring_nf
      have hlt : pairEpisodePath i j p (D ω) (a₀ + 2 * K * Δ)
          - pairEpisodePath i j p (D ω) a₀ < S := by
        by_contra h
        exact hE₂ω (Set.mem_iUnion.2 ⟨p, not_lt.1 h⟩)
      have h0 : U p 0 ω = β := rfl
      simp only [h0] at hb
      linarith
    have hnot : ((Finset.range K).filter fun k => ω ∉ elig k)
        ⊆ Finset.univ.biUnion fun p : Fin 9 => (Finset.range K).filter fun k => Δ < U p k ω := by
      intro k hk
      simp only [Finset.mem_filter, helig_def, Set.mem_ofPred_eq, not_forall, not_le] at hk
      obtain ⟨hkK, p, hp⟩ := hk
      exact Finset.mem_biUnion.2 ⟨p, Finset.mem_univ _, Finset.mem_filter.2 ⟨hkK, hp⟩⟩
    have hcardnot : (((Finset.range K).filter fun k => ω ∉ elig k).card : ℝ) * Δ
        ≤ 9 * (β + S) := by
      calc (((Finset.range K).filter fun k => ω ∉ elig k).card : ℝ) * Δ
          ≤ ((Finset.univ.biUnion fun p : Fin 9 =>
              (Finset.range K).filter fun k => Δ < U p k ω).card : ℝ) * Δ := by
            gcongr
        _ ≤ (∑ p : Fin 9, (((Finset.range K).filter fun k => Δ < U p k ω).card : ℝ)) * Δ := by
            gcongr
            exact_mod_cast Finset.card_biUnion_le
        _ = ∑ p : Fin 9, (((Finset.range K).filter fun k => Δ < U p k ω).card : ℝ) * Δ :=
            Finset.sum_mul _ _ _
        _ ≤ ∑ _p : Fin 9, (β + S) := Finset.sum_le_sum fun p _ => hcardp p
        _ = 9 * (β + S) := by simp; ring
    have hind_sum : ∀ E : ℕ → Set Ω, ∑ k ∈ Finset.range K, (E k).indicator (fun _ => (1 : ℕ)) ω
        = ((Finset.range K).filter fun k => ω ∈ E k).card := by
      intro E
      simp only [Set.indicator_apply]
      rw [Finset.sum_boole]
      simp
    have helig_n : n ≤ ∑ k ∈ Finset.range K, (elig k).indicator (fun _ => (1 : ℕ)) ω := by
      rw [hind_sum]
      have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.range K)
        (fun k => ω ∈ elig k)
      rw [Finset.card_range] at hsplit
      have hreal : (((Finset.range K).filter fun k => ω ∉ elig k).card : ℝ) ≤ K - n := by
        have h1 : (((Finset.range K).filter fun k => ω ∉ elig k).card : ℝ) * Δ ≤ (K - n) * Δ := by
          nlinarith
        exact le_of_mul_le_mul_right h1 hΔ
      have hcast : ((((Finset.range K).filter fun k => ω ∈ elig k).card : ℕ) : ℝ)
          + (((Finset.range K).filter fun k => ω ∉ elig k).card : ℝ) = K := by
        exact_mod_cast hsplit
      have : (n : ℝ) ≤ (((Finset.range K).filter fun k => ω ∈ elig k).card : ℝ) := by linarith
      have h' : n ≤ ((Finset.range K).filter fun k => ω ∈ elig k).card := by exact_mod_cast this
      convert h' using 2
      ext k
      simp only [Finset.mem_filter]
    -- the flagged slots show the six levels at strictly increasing indices
    have hinc : ∀ (k₁ k₂ : Fin K), k₁ < k₂ → ω ∈ succ k₂ → ∀ c, (C ω).2 k₁ c < (C ω).2 k₂ c := by
      intro k₁ k₂ hlt hs c
      have hy := (show ∀ ι, Y (ι, (k₂ : ℕ)) ω ∈ A ι by simpa [hsucc_def] using hs) (.inr c, 0)
      simp only [hA_def, Sum.isLeft_inr, Bool.false_eq_true, false_or, Fin.zero_eq_one_iff,
        OfNat.ofNat_ne_one, ↓reduceIte, Set.mem_Ici] at hy
      rw [hYG ω hGω] at hy
      simp only [Fin.val_zero, add_zero] at hy
      show ⌊path (.inr c) ω (t (2 * k₁ + 1))⌋ < ⌊path (.inr c) ω (t (2 * k₂ + 1))⌋
      rw [hpathG ω hGω, hpathG ω hGω, ← htsucc (2 * k₂)]
      have hk : (k₁ : ℕ) < k₂ := hlt
      refine floor_lt_of_inc (pairCount_monotone (hD.shaped ω) i j c) (htmono (by omega)) ?_
      rw [htsucc]
      exact hy
    have hinj : ∀ c, Set.InjOn (fun k => (C ω).2 k c) ↑(flagged (C ω).1) := by
      intro c k₁ hk₁ k₂ hk₂ heq
      have hs₁ : ω ∈ succ k₁ := by
        have h : ω ∈ elig k₁ ∧ ω ∈ succ k₁ := by simpa [hflagged, hC_def] using hk₁
        exact h.2
      have hs₂ : ω ∈ succ k₂ := by
        have h : ω ∈ elig k₂ ∧ ω ∈ succ k₂ := by simpa [hflagged, hC_def] using hk₂
        exact h.2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact (hinc k₁ k₂ hlt hs₂ c).ne heq
      · exact (hinc k₂ k₁ hlt hs₁ c).ne heq.symm
    rcases hω with hcard | ⟨c, hc⟩
    · apply hE₃ω
      refine ⟨?_, helig_n⟩
      rw [hind_sum]
      have e : ((Finset.range K).filter fun k => ω ∈ elig k ∩ succ k).card
          = (flagged (C ω).1).card := by
        rw [hflagged]
        simp only [hC_def, decide_eq_true_eq]
        rw [← Finset.card_map (Fin.valEmbedding)]
        congr 1
        ext k
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, Finset.mem_univ,
          true_and, Fin.valEmbedding_apply, Set.mem_inter_iff]
        constructor
        · rintro ⟨hk, h⟩
          exact ⟨⟨k, hk⟩, h, rfl⟩
        · rintro ⟨k', h, rfl⟩
          exact ⟨k'.isLt, h⟩
      convert e.trans_le hcard using 2
      ext k
      simp only [Finset.mem_filter]
    · exact hc (hinj c)
  -- the bound
  have hmain : {ω | ∀ k < K, ¬ Draw.QuietSlot (D ω) i j (a₀ + 2 * k * Δ) Δ ε (qi k) (qj k)}
      ⊆ (Gᶜ ∪ E₁) ∪ ({ω | ∀ k < K, ¬ Draw.QuietSlot (D ω) i j (a₀ + 2 * k * Δ) Δ ε (qi k)
        (qj k)} ∩ (G ∩ E₁ᶜ)) := by
    intro ω hω
    by_cases hGω : ω ∈ G
    · by_cases hE : ω ∈ E₁
      · exact Or.inl (Or.inr hE)
      · exact Or.inr ⟨hω, hGω, hE⟩
    · exact Or.inl (Or.inl hGω)
  have hq := measure_le_of_indep_countable (hCm.mono hmS_le le_rfl) hindC hEa hcover hca
  have hPCB : P (C ⁻¹' B) ≤ P E₂ + P E₃ :=
    calc P (C ⁻¹' B) ≤ P ((Gᶜ ∪ E₂) ∪ E₃) := measure_mono hCB
      _ ≤ P (Gᶜ ∪ E₂) + P E₃ := measure_union_le _ _
      _ ≤ (P Gᶜ + P E₂) + P E₃ := add_le_add_left (measure_union_le _ _) _
      _ = P E₂ + P E₃ := by rw [hG0, zero_add]
  calc P {ω | ∀ k < K, ¬ Draw.QuietSlot (D ω) i j (a₀ + 2 * k * Δ) Δ ε (qi k) (qj k)}
      ≤ P ((Gᶜ ∪ E₁) ∪ ({ω | ∀ k < K, ¬ Draw.QuietSlot (D ω) i j (a₀ + 2 * k * Δ) Δ ε (qi k)
        (qj k)} ∩ (G ∩ E₁ᶜ))) := measure_mono hmain
    _ ≤ (P Gᶜ + P E₁) + P ({ω | ∀ k < K, ¬ Draw.QuietSlot (D ω) i j (a₀ + 2 * k * Δ) Δ ε
        (qi k) (qj k)} ∩ (G ∩ E₁ᶜ)) :=
      (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
    _ ≤ (0 + P E₁) + (P (C ⁻¹' B) + (1 - freshProb f i j ε) ^ (r + 1)) := by
      rw [hG0]
      exact add_le_add_right hq _
    _ ≤ (0 + ∑ p : Fin 9, ENNReal.ofReal (Real.exp (-θ * β)))
        + ((∑ p : Fin 9, ENNReal.ofReal (Real.exp (pairEpisodeRate f i j p * (2 * K * Δ)
          * (M - 1) - θ * S)) + (1 - slotProb f i j Δ / 2) ^ n * 2 ^ r)
          + (1 - freshProb f i j ε) ^ (r + 1)) := by
      gcongr
      exact hPCB.trans (add_le_add hPE₂ hPE₃)
    _ = _ := by
      rw [Finset.sum_add_distrib]
      ring

/-- The condition of a slot on the growth of one of the fifteen episode and count paths over one
half of it (`slotSet`): an episode process does not grow; a jitter `c` with `redraw c` grows by at
least one on the first half and not on the second; any other jitter is free. -/
def slotSet (redraw : Fin 6 → Bool) : (Fin 9 ⊕ Fin 6) × Fin 2 → Set ℝ
  | (.inl _, _) => {0}
  | (.inr c, h) => if redraw c = true then (if h = 1 then {0} else Set.Ici 1) else Set.univ

/-- The sets of `slotSet` are measurable. -/
theorem measurableSet_slotSet (redraw : Fin 6 → Bool) (ι : (Fin 9 ⊕ Fin 6) × Fin 2) :
    MeasurableSet (slotSet redraw ι) := by
  obtain ⟨x, h⟩ := ι
  rcases x with p | c
  · exact measurableSet_singleton 0
  · show MeasurableSet (if redraw c = true then (if h = 1 then {0} else Set.Ici 1) else Set.univ)
    split_ifs
    · exact measurableSet_singleton 0
    · exact measurableSet_Ici
    · exact MeasurableSet.univ

/-- The lower bound on the probability of the condition of `slotSet` over a half slot of length `Δ`
(`slotFactor`). -/
noncomputable def slotFactor (f : Member m) (i j : H) (Δ : ℝ) (redraw : Fin 6 → Bool) :
    (Fin 9 ⊕ Fin 6) × Fin 2 → ℝ≥0∞
  | (.inl p, _) => ENNReal.ofReal (Real.exp (-(pairEpisodeRate f i j p * Δ)))
  | (.inr c, h) => if redraw c = true then
      (if h = 1 then ENNReal.ofReal (Real.exp (-(pairCountRate f i j c * Δ)))
        else 1 - ENNReal.ofReal (Real.exp (-(pairCountRate f i j c * Δ)))) else 1

/-- The probability that the fifteen episode and count processes between `i` and `j` start a slot
of length `2 Δ` well, waiting for the redraws of the jitters `c` with `redraw c` (`slotProbOn`): no
pause, outage, or storm begins on the slot, and each jitter waited for is redrawn on the slot's
first half and not on its second. It is `∏ p, exp (-2 λ_p Δ) * ∏ c, (1 - exp (-μ_c Δ)) exp (-μ_c Δ)`
over the jitters waited for, for the episode rates `λ_p` and the redraw rates `μ_c`. -/
noncomputable def slotProbOn (f : Member m) (i j : H) (Δ : ℝ) (redraw : Fin 6 → Bool) : ℝ≥0∞ :=
  ∏ ι, slotFactor f i j Δ redraw ι

/-- The bound of `streaming_no_quiet_window_tail_le` on the probability that none of `K` slots
is quiet (`quietTailOn`). -/
noncomputable def quietTailOn (f : Member m) (i j : H) (θ M β S Δ ε : ℝ) (K n r : ℕ)
    (redraw : Fin 6 → Bool) : ℝ≥0∞ :=
  ∑ p : Fin 9, (ENNReal.ofReal (Real.exp (-θ * β))
      + ENNReal.ofReal (Real.exp (pairEpisodeRate f i j p * (2 * K * Δ) * (M - 1) - θ * S)))
    + (1 - slotProbOn f i j Δ redraw / 2) ^ n * 2 ^ r + (1 - freshProb f i j ε) ^ (r + 1)

/-- The σ-algebra generated by the versions `Z'` of the level and message parts between `i` and
`j`. -/
abbrev levelMessageSigmaAll (Z' : (p : Part H R) → Ω → p.Val) (i j : H) : MeasurableSpace Ω :=
  ⨆ p ∈ Set.range (levelMessagePartsAll (R := R) i j), MeasurableSpace.comap (Z' p) inferInstance

/-- The σ-algebra generated by the versions `Z'` of the pause and count parts between `i` and `j`
and of the clock parts of `i`. -/
abbrev scheduleSigma (Z' : (p : Part H R) → Ω → p.Val) (i j : H) : MeasurableSpace Ω :=
  ⨆ p ∈ Set.range (pauseCountParts (R := R) i j) ∪ clockPartsOf i,
    MeasurableSpace.comap (Z' p) inferInstance

/-- The values of the clock parts of host `i` read from versions `Z'` of the parts: its offset,
its log-rate and its wander bands (`clockValues`). -/
def clockValues (Z' : (p : Part H R) → Ω → p.Val) (i : H) (ω : Ω) : ℝ × ℝ × (ℕ → Time → ℝ) :=
  (Z' (.offset i) ω, Z' (.logRate i) ω, fun k => Z' (.wander i k) ω)

omit [MeasurableSpace Ω] in
/-- The clock values of `i` are measurable with respect to `scheduleSigma`. -/
theorem measurable_clockValues (Z' : (p : Part H R) → Ω → p.Val) (i j : H) :
    Measurable[scheduleSigma Z' i j] (clockValues Z' i) := by
  have hle : ∀ p ∈ clockPartsOf (R := R) i,
      MeasurableSpace.comap (Z' p) inferInstance ≤ scheduleSigma Z' i j := fun p hp =>
    le_iSup₂ (f := fun p (_ : p ∈ Set.range (pauseCountParts (R := R) i j) ∪ clockPartsOf i) =>
      MeasurableSpace.comap (Z' p) inferInstance) p (Or.inr hp)
  refine Measurable.prodMk ((comap_measurable _).mono (hle _ (Or.inl rfl)) le_rfl)
    (Measurable.prodMk ((comap_measurable _).mono (hle _ (Or.inr (Or.inl rfl))) le_rfl) ?_)
  exact @Measurable.of_eval Ω ℕ (fun _ => Time → ℝ) (scheduleSigma Z' i j) _ _ fun k =>
    (comap_measurable _).mono (hle _ (Or.inr (Or.inr ⟨k, rfl⟩))) le_rfl

/-- **Quiet windows with fresh draws are not rare** (`streaming_no_quiet_window_tail_le`). Under
the hypotheses of `streaming_no_quiet_pingPong_tail_le`, let a slot wait only for the redraws of
the jitters `c` with `redraw c`, where every other jitter has all its level law at or below
`ε / 8`, and let the message numbers of slot `k` be `msg v 0 k` from `i` to `j` and `msg v 1 k`
from `j` to `i`, for a measurable map `msg` of the clock values `v` of host `i` (its offset, its
log-rate and its wander bands) that is injective in `k`. Then the probability that no slot is quiet
on its second half (`Draw.QuietWindow`) with good messages (`Draw.GoodMessages`) is at most
`quietTailOn`, the bound of `streaming_no_quiet_pingPong_tail_le` with `slotProbOn` in place of
`slotProb`. Host `i`'s clock may set the message numbers because its parts are independent of the
levels, message jitters and drops. -/
theorem streaming_no_quiet_window_tail_le (hD : Prior m f P D)
    (hpart_meas : ∀ o p, AEMeasurable (fun ω => (D ω).part o p) P) {θ M : ℝ}
    (hsub : MemberSubExp f θ M) (hst : MemberStable f θ M)
    (hsubS : ∀ h, SubExpLaw (f.stormLaw h) θ M) (hstS : ∀ h, f.stormRate h * (M - 1) ≤ θ)
    (hsubC : SubExpLaw f.channelStormLaw θ M) (hstC : f.channelStormRate * (M - 1) ≤ θ)
    {i j : H} (hij : i ≠ j) (a₀ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) (ε : ℝ) (K n r : ℕ) {β S : ℝ}
    (hβ : 0 ≤ β) (hnK : n * Δ + 9 * (β + S) ≤ K * Δ) {redraw : Fin 6 → Bool}
    (hlev1 : ∀ c, redraw c = false → pairLevelLaw f i j c (Set.Iic (ε / 8)) = 1)
    {msg : ℝ × ℝ × (ℕ → Time → ℝ) → Fin 2 → Fin K → ℕ} (hmsg : Measurable msg)
    (hinj : ∀ ω l,
      Function.Injective (msg ((D ω).offset i, (D ω).logRate i, (D ω).wander i) l)) :
    P {ω | ∀ k : Fin K, ¬ (Draw.QuietWindow (D ω) i j (a₀ + 2 * k * Δ) Δ ε redraw
        ∧ Draw.GoodMessages (D ω) i j ε
          (msg ((D ω).offset i, (D ω).logRate i, (D ω).wander i) 0 k)
          (msg ((D ω).offset i, (D ω).logRate i, (D ω).wander i) 1 k))}
      ≤ quietTailOn f i j θ M β S Δ ε K n r redraw := by
  classical
  have hP : IsProbabilityMeasure P := hD.prob
  set o := GenerativeWorld.refOrientation H with ho
  -- measurable versions of all parts
  set Z' : (p : Part H R) → Ω → p.Val := fun p => (hpart_meas o p).mk _ with hZ'_def
  have hZ'm : ∀ p, Measurable (Z' p) := fun p => (hpart_meas o p).measurable_mk
  have hZ'ae : ∀ p, (fun ω => (D ω).part o p) =ᵐ[P] Z' p := fun p => (hpart_meas o p).ae_eq_mk
  have hind' : iIndepFun Z' P := (hD.independent o).congr hZ'ae
  -- the half slots
  set t : ℕ → ℝ := fun n => a₀ + (n : ℝ) * Δ with ht
  have htmono : Monotone t := fun a b hab => by
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    simp only [ht]
    nlinarith
  have htsucc : ∀ n, t n + Δ = t (n + 1) := fun n => by
    simp only [ht]
    push_cast
    ring
  -- the fifteen episode and count paths, read from the measurable versions
  set path : (Fin 9 ⊕ Fin 6) → Ω → Time → ℝ := fun x ω =>
    episodePartPath (pauseCountParts i j x) (Z' (pauseCountParts i j x) ω) with hpath
  have hpathm : ∀ x s, Measurable fun ω => path x ω s := fun x s =>
    ((measurable_pi_apply s).comp (measurable_episodePartPath _)).comp (hZ'm _)
  set J : (Fin 9 ⊕ Fin 6) × ℕ → Ω → ℝ := fun xn ω =>
    path xn.1 ω (t (xn.2 + 1)) - path xn.1 ω (t xn.2) with hJ_def
  have hJind : iIndepFun J P := by
    refine iIndepFun_pairs (hind'.precomp (pauseCountParts_injective hij))
      (g := fun x k v => episodePartPath (pauseCountParts i j x) v (t (k + 1))
        - episodePartPath (pauseCountParts i j x) v (t k))
      (fun x k => ((measurable_pi_apply _).comp (measurable_episodePartPath _)).sub
        ((measurable_pi_apply _).comp (measurable_episodePartPath _))) fun x => ?_
    refine ((episodeProcess_pauseCountPath hD i j x).increments.nat htmono).congr fun k => ?_
    exact (hZ'ae (pauseCountParts i j x)).fun_comp
      (fun v => episodePartPath (pauseCountParts i j x) v (t (k + 1))
        - episodePartPath (pauseCountParts i j x) v (t k))
  -- the values of a slot: the growth of each path over each half of the slot
  set Y : ((Fin 9 ⊕ Fin 6) × Fin 2) × ℕ → Ω → ℝ := fun ιk =>
    J (ιk.1.1, 2 * ιk.2 + (ιk.1.2 : ℕ)) with hY_def
  have hYm : ∀ ιk, Measurable (Y ιk) := fun ιk => (hpathm _ _).sub (hpathm _ _)
  have hYind : iIndepFun Y P := by
    refine hJind.precomp (g := fun ιk : ((Fin 9 ⊕ Fin 6) × Fin 2) × ℕ =>
      (ιk.1.1, 2 * ιk.2 + (ιk.1.2 : ℕ))) ?_
    rintro ⟨⟨x, h⟩, k⟩ ⟨⟨x', h'⟩, k'⟩ e
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, e2⟩ := e
    have h1 : (h : ℕ) < 2 := h.isLt
    have h2 : (h' : ℕ) < 2 := h'.isLt
    have hk : k = k' := by omega
    have hh : h = h' := Fin.ext (by omega)
    rw [hk, hh]
  -- the Lindley recursions of the nine episode processes from `β`, one step per slot
  set U : Fin 9 → ℕ → Ω → ℝ := fun p k ω => lindleyFrom β (2 * Δ)
    (fun k' => Y ((.inl p, 0), k') ω + Y ((.inl p, 1), k') ω) k with hU_def
  have hUm : ∀ p k, Measurable[slotPast Y k] (U p k) := by
    intro p k
    induction k with
    | zero => exact measurable_const
    | succ k ih =>
      have hY0 : Measurable[slotPast Y (k + 1)] (Y ((.inl p, 0), k)) :=
        measurable_iff_comap_le.2 (comap_le_slotPast Y (Nat.lt_succ_self k) _)
      have hY1 : Measurable[slotPast Y (k + 1)] (Y ((.inl p, 1), k)) :=
        measurable_iff_comap_le.2 (comap_le_slotPast Y (Nat.lt_succ_self k) _)
      have ih' : Measurable[slotPast Y (k + 1)] (U p k) :=
        ih.mono (slotPast_mono Y (Nat.le_succ k)) le_rfl
      show Measurable[slotPast Y (k + 1)] fun ω =>
        max (U p k ω - 2 * Δ) 0 + max (Y ((.inl p, 0), k) ω + Y ((.inl p, 1), k) ω) 0
      exact ((ih'.sub_const _).max measurable_const).add ((hY0.add hY1).max measurable_const)
  set elig : ℕ → Set Ω := fun k => {ω | ∀ p, U p k ω ≤ Δ} with helig_def
  set succ : ℕ → Set Ω := fun k => ⋂ ι, Y (ι, k) ⁻¹' slotSet redraw ι with hsucc_def
  have helig : ∀ k, MeasurableSet[slotPast Y k] (elig k) := fun k => by
    have e : elig k = ⋂ p, {ω | U p k ω ≤ Δ} := by
      ext ω
      simp [helig_def]
    rw [e]
    exact MeasurableSet.iInter fun p => measurableSet_le (hUm p k) measurable_const
  have hsucc : ∀ k, MeasurableSet[slotPresent Y k] (succ k) := fun k =>
    MeasurableSet.iInter fun ι => comap_le_slotPresent Y k ι _
      ⟨slotSet redraw ι, measurableSet_slotSet redraw ι, rfl⟩
  have hsuccP : ∀ k, slotProbOn f i j Δ redraw ≤ P (succ k) := by
    intro k
    have hindk : iIndepFun (fun ι => Y (ι, k)) P :=
      hYind.precomp (g := fun ι => (ι, k)) fun a b h => (Prod.ext_iff.1 h).1
    have hprod := (iIndepFun_iff_measure_inter_preimage_eq_mul.1 hindk) Finset.univ
      (sets := slotSet redraw) fun ι _ => measurableSet_slotSet redraw ι
    have hsucc_eq : P (succ k) = ∏ ι, P (Y (ι, k) ⁻¹' slotSet redraw ι) := by
      rw [← hprod]
      congr 1
      ext ω
      simp [hsucc_def]
    -- the law of the growth of a path over a half slot
    have key : ∀ (x : Fin 9 ⊕ Fin 6) (hh : Fin 2) (s : Set ℝ), MeasurableSet s →
        P (Y ((x, hh), k) ⁻¹' s) = (P.map fun ω => pauseCountPath i j x (D ω)
          (t (2 * k + hh) + Δ) - pauseCountPath i j x (D ω) (t (2 * k + hh))) s := by
      intro x hh s hs
      have hae : (fun ω => pauseCountPath i j x (D ω) (t (2 * k + hh) + Δ)
          - pauseCountPath i j x (D ω) (t (2 * k + hh))) =ᵐ[P] Y ((x, hh), k) := by
        rw [htsucc]
        exact (hZ'ae (pauseCountParts i j x)).fun_comp
          (fun v => episodePartPath (pauseCountParts i j x) v (t (2 * k + hh + 1))
            - episodePartPath (pauseCountParts i j x) v (t (2 * k + hh)))
      rw [Measure.map_congr hae, Measure.map_apply (hYm _) hs]
    rw [hsucc_eq, slotProbOn]
    refine Finset.prod_le_prod fun ι _ => ?_
    obtain ⟨x, hh⟩ := ι
    rcases x with p | c
    · have h1 : slotSet redraw (Sum.inl p, hh) = {0} := rfl
      rw [h1, key _ _ _ (measurableSet_singleton 0)]
      exact le_measure_inc_eq_zero (episodeProcess_pauseCountPath hD i j (.inl p)) _ hΔ.le
    · cases hr : redraw c
      · have h1 : slotSet redraw (Sum.inr c, hh) = Set.univ := by simp [slotSet, hr]
        have h2 : slotFactor f i j Δ redraw (Sum.inr c, hh) = 1 := by simp [slotFactor, hr]
        rw [h1, h2, Set.preimage_univ, measure_univ]
      · fin_cases hh
        · have h1 : slotSet redraw (Sum.inr c, 0) = Set.Ici 1 := by simp [slotSet, hr]
          have h2 : slotFactor f i j Δ redraw (Sum.inr c, 0)
              = 1 - ENNReal.ofReal (Real.exp (-(pairCountRate f i j c * Δ))) := by
            simp [slotFactor, hr]
          rw [show ((⟨0, by omega⟩ : Fin 2)) = 0 from rfl, h1, h2,
            key _ _ _ measurableSet_Ici]
          exact le_measure_inc_ge_one (episodeProcess_pairCount hD i j c) _ hΔ.le
        · have h1 : slotSet redraw (Sum.inr c, 1) = {0} := by simp [slotSet, hr]
          have h2 : slotFactor f i j Δ redraw (Sum.inr c, 1)
              = ENNReal.ofReal (Real.exp (-(pairCountRate f i j c * Δ))) := by
            simp [slotFactor, hr]
          rw [show ((⟨1, by omega⟩ : Fin 2)) = 1 from rfl, h1, h2,
            key _ _ _ (measurableSet_singleton 0)]
          exact le_measure_inc_eq_zero (episodeProcess_pairCount hD i j c) _ hΔ.le
  have hsp1 : slotProbOn f i j Δ redraw ≤ 1 := (hsuccP 0).trans prob_le_one
  have hc0 : (1 : ℝ≥0∞) - slotProbOn f i j Δ redraw / 2 ≠ 0 := by
    have h : slotProbOn f i j Δ redraw / 2 < 1 :=
      calc slotProbOn f i j Δ redraw / 2 ≤ 1 / 2 := ENNReal.div_le_div_right hsp1 2
        _ < 1 := ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top
    exact (tsub_pos_of_lt h).ne'
  have hc : ∀ k, 2⁻¹ * P (succ k) + P (succ k)ᶜ ≤ 1 - slotProbOn f i j Δ redraw / 2 := by
    intro k
    have hsm : MeasurableSet (succ k) := slotPresent_le hYm k _ (hsucc k)
    rw [prob_compl_eq_one_sub hsm]
    have hx1 : P (succ k) ≤ 1 := prob_le_one
    have hsx := hsuccP k
    have htop : slotProbOn f i j Δ redraw / 2 ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp) (ENNReal.div_le_div_right hsp1 2)
    refine ENNReal.le_sub_of_add_le_left htop ?_
    calc slotProbOn f i j Δ redraw / 2 + (2⁻¹ * P (succ k) + (1 - P (succ k)))
        ≤ P (succ k) / 2 + (2⁻¹ * P (succ k) + (1 - P (succ k))) := by gcongr
      _ = P (succ k) + (1 - P (succ k)) := by
        rw [← add_assoc, ENNReal.div_eq_inv_mul, ← add_mul, ENNReal.inv_two_add_inv_two,
          one_mul]
      _ = 1 := add_tsub_cancel_of_le hx1
  have htrials := measure_few_successes_le_of_indep (slotPast_le hYm) (slotPresent_le hYm)
    (slotPast_mono Y) (slotPresent_le_slotPast_succ Y) (indep_slotPast_slotPresent hYm hYind)
    hsucc helig (z := 2⁻¹) (by simp) (ENNReal.inv_le_one.2 one_le_two) hc0 tsub_le_self hc K r n
  -- the outcomes on which the measurable versions agree with the draw
  set allP : (Fin 9 ⊕ Fin 6) ⊕ (Fin 6 ⊕ (Fin 2 ⊕ (Fin 2 × ℕ))) → Part H R :=
    Sum.elim (pauseCountParts i j) (levelMessagePartsAll i j) with hallP
  set G : Set Ω := {ω | (∀ y, (D ω).part (GenerativeWorld.refOrientation H) (allP y)
      = Z' (allP y) ω)
    ∧ ((D ω).offset i = Z' (.offset i) ω ∧ (D ω).logRate i = Z' (.logRate i) ω
      ∧ ∀ k, (D ω).wander i k = Z' (.wander i k) ω)
    ∧ ∀ c, redraw c = false → ∀ z, pairLevel i j c (D ω) z ≤ ε / 8} with hG_def
  have hlevAE : ∀ c, redraw c = false → ∀ᵐ ω ∂P, ∀ z, pairLevel i j c (D ω) z ≤ ε / 8 := by
    intro c hc
    rw [ae_all_iff]
    intro z
    have hlaw := hasLaw_pairLevel hD i j c
    have hmap : P.map (fun ω => pairLevel i j c (D ω) z) = pairLevelLaw f i j c := by
      have h := AEMeasurable.map_map_of_aemeasurable (g := fun v : ℤ → ℝ => v z)
        (measurable_pi_apply z).aemeasurable hlaw.aemeasurable
      rw [hlaw.map_eq, Measure.infinitePi_map_eval] at h
      exact h.symm
    have hzero : P {ω | ε / 8 < pairLevel i j c (D ω) z} = 0 := by
      have hae : AEMeasurable (fun ω => pairLevel i j c (D ω) z) P :=
        (measurable_pi_apply z).comp_aemeasurable hlaw.aemeasurable
      rw [show {ω | ε / 8 < pairLevel i j c (D ω) z}
          = (fun ω => pairLevel i j c (D ω) z) ⁻¹' Set.Ioi (ε / 8) from rfl,
        ← Measure.map_apply_of_aemeasurable hae measurableSet_Ioi, hmap,
        ← Set.compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, hlev1 c hc, tsub_self]
    rw [ae_iff]
    simpa using hzero
  have hG0 : P Gᶜ = 0 := by
    have h₁ : ∀ᵐ ω ∂P, ∀ y, (D ω).part (GenerativeWorld.refOrientation H) (allP y)
        = Z' (allP y) ω := ae_all_iff.2 fun y => hZ'ae (allP y)
    have h₂ : ∀ᵐ ω ∂P, (D ω).offset i = Z' (.offset i) ω := hZ'ae (.offset i)
    have h₃ : ∀ᵐ ω ∂P, (D ω).logRate i = Z' (.logRate i) ω := hZ'ae (.logRate i)
    have h₄ : ∀ᵐ ω ∂P, ∀ k, (D ω).wander i k = Z' (.wander i k) ω :=
      ae_all_iff.2 fun k => hZ'ae (.wander i k)
    have h₅ : ∀ᵐ ω ∂P, ∀ c, redraw c = false → ∀ z, pairLevel i j c (D ω) z ≤ ε / 8 := by
      rw [ae_all_iff]
      intro c
      by_cases hc : redraw c = false
      · filter_upwards [hlevAE c hc] with ω hω
        exact fun _ => hω
      · exact Filter.Eventually.of_forall fun ω h => absurd h hc
    have h : ∀ᵐ ω ∂P, ω ∈ G := by
      filter_upwards [h₁, h₂, h₃, h₄, h₅] with ω hω₁ hω₂ hω₃ hω₄ hω₅
      exact ⟨hω₁, ⟨hω₂, hω₃, hω₄⟩, hω₅⟩
    exact ae_iff.1 h
  have hpathG : ∀ ω ∈ G, ∀ x s, path x ω s = pauseCountPath i j x (D ω) s := by
    intro ω hω x s
    have h : (D ω).part (GenerativeWorld.refOrientation H) (pauseCountParts i j x)
        = Z' (pauseCountParts i j x) ω := hω.1 (.inl x)
    show episodePartPath _ (Z' _ ω) s = episodePartPath _ ((D ω).part _ _) s
    rw [h]
  have hclockG : ∀ ω ∈ G,
      clockValues Z' i ω = ((D ω).offset i, (D ω).logRate i, (D ω).wander i) := by
    intro ω hω
    obtain ⟨-, ⟨h₁, h₂, h₃⟩, -⟩ := hω
    show (Z' (.offset i) ω, Z' (.logRate i) ω, fun k => Z' (.wander i k) ω) = _
    rw [← h₁, ← h₂]
    congr 2
    funext k
    exact (h₃ k).symm
  have hYG : ∀ ω ∈ G, ∀ x (hh : Fin 2) (k : ℕ), Y ((x, hh), k) ω
      = pauseCountPath i j x (D ω) (t (2 * k + hh + 1))
        - pauseCountPath i j x (D ω) (t (2 * k + hh)) := by
    intro ω hω x hh k
    show path x ω _ - path x ω _ = _
    rw [hpathG ω hω, hpathG ω hω]
  have hslot : ∀ ω ∈ G, ∀ p (k : ℕ), Y ((.inl p, 0), k) ω + Y ((.inl p, 1), k) ω
      = pairEpisodePath i j p (D ω) (t (2 * (k + 1))) - pairEpisodePath i j p (D ω) (t (2 * k)) :=
    by
    intro ω hω p k
    rw [hYG ω hω, hYG ω hω]
    have e1 : 2 * k + ((1 : Fin 2) : ℕ) + 1 = 2 * (k + 1) := by simp; ring
    have e2 : 2 * k + ((1 : Fin 2) : ℕ) = 2 * k + ((0 : Fin 2) : ℕ) + 1 := by simp
    rw [e1, e2]
    simp only [Fin.val_zero, add_zero]
    show _ = pauseCountPath i j (.inl p) (D ω) _ - pauseCountPath i j (.inl p) (D ω) _
    ring
  have htime : ∀ k : ℕ, t (2 * k) = a₀ + 2 * k * Δ ∧ t (2 * k + 1) = a₀ + 2 * k * Δ + Δ
      ∧ t (2 * (k + 1)) = a₀ + 2 * k * Δ + 2 * Δ := fun k => by
    simp only [ht]
    push_cast
    refine ⟨by ring, by ring, by ring⟩
  -- the events that the bound pays for
  set E₁ : Set Ω := ⋃ p : Fin 9, {ω | β < backlogM (pairEpisodePath i j p (D ω)) a₀} with hE₁
  set E₂ : Set Ω := ⋃ p : Fin 9, {ω | S ≤ pairEpisodePath i j p (D ω) (a₀ + 2 * K * Δ)
    - pairEpisodePath i j p (D ω) a₀} with hE₂
  set E₃ : Set Ω := {ω | ∑ k ∈ Finset.range K, (elig k ∩ succ k).indicator (fun _ => (1 : ℕ)) ω
      ≤ r ∧ n ≤ ∑ k ∈ Finset.range K, (elig k).indicator (fun _ => (1 : ℕ)) ω} with hE₃
  have hμ : ∀ p, SubExpLaw (pairEpisodeLength f i j p) θ M := by
    intro p
    fin_cases p
    · exact hsub.host i
    · exact hsub.host j
    · exact hsub.link i j
    · exact hsub.link j i
    · exact hsub.outage i j
    · exact hsub.outage j i
    · exact hsubS i
    · exact hsubS j
    · exact hsubC
  have hstab : ∀ p, pairEpisodeRate f i j p * (M - 1) ≤ θ := by
    intro p
    fin_cases p
    · exact hst.host i
    · exact hst.host j
    · exact hst.link i j
    · exact hst.link j i
    · exact hst.outage i j
    · exact hst.outage j i
    · exact hstS i
    · exact hstS j
    · exact hstC
  have hPE₁ : P E₁ ≤ ∑ p : Fin 9, ENNReal.ofReal (Real.exp (-θ * β)) :=
    (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun p _ =>
      measure_backlogM_gt_le_of_subExp (episodeProcess_pairEpisodePath hD i j p)
        (hμ p) (hstab p) a₀ hβ)
  have hPE₂ : P E₂ ≤ ∑ p : Fin 9,
      ENNReal.ofReal (Real.exp (pairEpisodeRate f i j p * (2 * K * Δ) * (M - 1) - θ * S)) :=
    (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun p _ =>
      measure_inc_ge_le_of_subExp (episodeProcess_pairEpisodePath hD i j p) (hμ p) a₀
        (by positivity) S)
  have hPE₃ : P E₃ ≤ (1 - slotProbOn f i j Δ redraw / 2) ^ n * 2 ^ r := by
    refine htrials.trans_eq ?_
    rw [ENNReal.inv_pow, inv_inv]
  -- the flags, the indices of the fresh levels and the message numbers of the slots
  set msgZ : Ω → Fin 2 → Fin K → ℕ := fun ω => msg (clockValues Z' i ω) with hmsgZ
  set C : Ω → (Fin K → Bool) × (Fin K → Fin 6 → ℤ) × (Fin 2 → Fin K → ℕ) := fun ω =>
    (fun k => decide (ω ∈ elig k ∧ ω ∈ succ k),
      fun k c => ⌊path (.inr c) ω (t (2 * k + 1))⌋, msgZ ω) with hC_def
  set flagged : (Fin K → Bool) → Finset (Fin K) := fun b =>
    Finset.univ.filter fun k => b k = true with hflagged
  set B : Set ((Fin K → Bool) × (Fin K → Fin 6 → ℤ) × (Fin 2 → Fin K → ℕ)) :=
    {a | (flagged a.1).card ≤ r
      ∨ (∃ c, redraw c = true ∧ ¬ Set.InjOn (fun k => a.2.1 k c) ↑(flagged a.1))
      ∨ ∃ l, ¬ Function.Injective (a.2.2 l)} with hB_def
  set Ea : (Fin K → Bool) × (Fin K → Fin 6 → ℤ) × (Fin 2 → Fin K → ℕ) → Set Ω := fun a =>
    ⋂ k ∈ flagged a.1,
      (freshOK Z' i j (extendInj (a.2.2 0)) (extendInj (a.2.2 1)) ε (a.2.1 k) k)ᶜ with hEa_def
  -- the episode, count and clock parts are independent of the level and message parts
  have hmS_le : scheduleSigma Z' i j ≤ ‹MeasurableSpace Ω› :=
    iSup₂_le fun p _ => (hZ'm p).comap_le
  have hST : Indep (scheduleSigma Z' i j) (levelMessageSigmaAll Z' i j) P :=
    indep_iSup_of_disjoint (m := fun p => MeasurableSpace.comap (Z' p) inferInstance)
      (fun p => (hZ'm p).comap_le) ((iIndepFun_iff_iIndep _ _ _).1 hind')
      (disjoint_pauseCount_clock_levelMessage i j)
  have hpathmS : ∀ x s, Measurable[scheduleSigma Z' i j] fun ω => path x ω s := fun x s =>
    (((measurable_pi_apply s).comp (measurable_episodePartPath _)).comp (comap_measurable _)).mono
      (le_iSup₂ (f := fun p (_ : p ∈ Set.range (pauseCountParts (R := R) i j) ∪ clockPartsOf i) =>
        MeasurableSpace.comap (Z' p) inferInstance) (pauseCountParts i j x)
        (Or.inl ⟨x, rfl⟩)) le_rfl
  have hYmS : ∀ ιk, Measurable[scheduleSigma Z' i j] (Y ιk) := fun ιk =>
    (hpathmS _ _).sub (hpathmS _ _)
  have hpastS : ∀ k, slotPast Y k ≤ scheduleSigma Z' i j := fun k =>
    iSup₂_le fun pk _ => (hYmS pk).comap_le
  have hpresS : ∀ k, slotPresent Y k ≤ scheduleSigma Z' i j := fun k =>
    iSup₂_le fun pk _ => (hYmS pk).comap_le
  have hmsgZm : Measurable[scheduleSigma Z' i j] msgZ :=
    hmsg.comp (measurable_clockValues Z' i j)
  have hCm : Measurable[scheduleSigma Z' i j] C := by
    refine @measurable_to_countable' _ Ω _ _ (scheduleSigma Z' i j) _ fun a => ?_
    have e : C ⁻¹' {a} = ((⋂ k : Fin K, {ω | decide (ω ∈ elig k ∧ ω ∈ succ k) = a.1 k})
        ∩ ⋂ k : Fin K, ⋂ c, {ω | ⌊path (.inr c) ω (t (2 * k + 1))⌋ = a.2.1 k c})
        ∩ msgZ ⁻¹' {a.2.2} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
        hC_def, Prod.ext_iff, funext_iff, Set.mem_ofPred_eq, and_assoc]
    rw [e]
    refine MeasurableSet.inter (MeasurableSet.inter (MeasurableSet.iInter fun k => ?_)
      (MeasurableSet.iInter fun k => MeasurableSet.iInter fun c =>
        (Int.measurable_floor.comp (hpathmS _ _)) (measurableSet_singleton _)))
      (hmsgZm (measurableSet_singleton _))
    have hE : MeasurableSet[scheduleSigma Z' i j] (elig k ∩ succ k) :=
      (hpastS k _ (helig k)).inter (hpresS k _ (hsucc k))
    cases hb : a.1 k
    · convert hE.compl using 1
      ext ω
      simp only [Set.mem_ofPred_eq, decide_eq_false_iff_not, Set.mem_compl_iff,
        Set.mem_inter_iff]
    · convert hE using 1
      ext ω
      simp only [Set.mem_ofPred_eq, decide_eq_true_eq, Set.mem_inter_iff]
  have hindC : Indep (MeasurableSpace.comap C inferInstance) (levelMessageSigmaAll Z' i j) P :=
    indep_of_indep_of_le_left hST hCm.comap_le
  have hle_all : ∀ qi qj : ℕ → ℕ,
      levelMessageSigma Z' i j qi qj K ≤ levelMessageSigmaAll Z' i j := fun qi qj =>
    iSup₂_le fun p hp => le_iSup₂ (f := fun p (_ : p ∈ Set.range (levelMessagePartsAll (R := R)
      i j)) => MeasurableSpace.comap (Z' p) inferInstance) p
      (range_levelMessageParts_subset i j qi qj K hp)
  have hEa : ∀ a, MeasurableSet[levelMessageSigmaAll Z' i j] (Ea a) := fun a =>
    Finset.measurableSet_biInter _ fun k _ =>
      (hle_all _ _ _ (measurableSet_freshOK Z' i j _ _ ε (a.2.1 k) k)).compl
  have hca : ∀ a ∉ B, P (Ea a) ≤ (1 - freshProb f i j ε) ^ (r + 1) := by
    intro a ha
    have h : ¬ ((flagged a.1).card ≤ r
        ∨ (∃ c, redraw c = true ∧ ¬ Set.InjOn (fun k => a.2.1 k c) ↑(flagged a.1))
        ∨ ∃ l, ¬ Function.Injective (a.2.2 l)) := ha
    simp only [not_or, not_le, not_exists, not_and, not_not] at h
    obtain ⟨hcard, hinjl, hinjm⟩ := h
    rw [hEa_def, measure_iInter_compl_freshOK_eq hD hij (extendInj_injective (hinjm 0))
      (extendInj_injective (hinjm 1)) hZ'm hZ'ae _ (ε := ε) fun c => ?_]
    · exact pow_le_pow_right_of_le_one' tsub_le_self hcard
    · cases hc : redraw c
      · exact Or.inr (hlev1 c hc)
      · exact Or.inl (hinjl c hc)
  -- a flagged slot whose fresh draws are good is quiet
  have hcover : ∀ ω ∈ {ω | ∀ k : Fin K, ¬ (Draw.QuietWindow (D ω) i j (a₀ + 2 * k * Δ) Δ ε redraw
        ∧ Draw.GoodMessages (D ω) i j ε
          (msg ((D ω).offset i, (D ω).logRate i, (D ω).wander i) 0 k)
          (msg ((D ω).offset i, (D ω).logRate i, (D ω).wander i) 1 k))} ∩ (G ∩ E₁ᶜ),
      C ω ∈ B ∨ ω ∈ Ea (C ω) := by
    rintro ω ⟨hnq, hGω, hE₁ω⟩
    by_cases hB : C ω ∈ B
    · exact Or.inl hB
    right
    simp only [hEa_def, Set.mem_iInter, Set.mem_compl_iff]
    intro k hk hfresh
    have hk' : ω ∈ elig k ∧ ω ∈ succ k := by
      simpa [hflagged, hC_def] using hk
    have hsk : ∀ ι, Y (ι, (k : ℕ)) ω ∈ slotSet redraw ι := by
      have h := hk'.2
      simpa [hsucc_def] using h
    have hmsgω : (C ω).2.2 = msg ((D ω).offset i, (D ω).logRate i, (D ω).wander i) := by
      show msg (clockValues Z' i ω) = _
      rw [hclockG ω hGω]
    apply hnq k
    obtain ⟨h0, h1, h2⟩ := htime k
    have hd := hD.shaped ω
    refine ⟨Draw.quietWindow_of_grid (β := β) hd hΔ (fun p => ?_) (fun p => ?_) (fun p => ?_)
      (fun c hc => ?_) (fun c hc => ?_) (fun c hc => hGω.2.2 c hc), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
    · have h : ¬ ω ∈ E₁ := hE₁ω
      have h' : ¬ β < backlogM (pairEpisodePath i j p (D ω)) a₀ := fun hlt =>
        h (Set.mem_iUnion.2 ⟨p, hlt⟩)
      rw [← backlogM_eq_backlog ((episodeProcess_pairEpisodePath hD i j p).monotone ω)
        ((episodeProcess_pairEpisodePath hD i j p).rightContinuous ω)]
      exact not_lt.1 h'
    · have hU := hk'.1 p
      have e : (fun k' => Y ((.inl p, 0), k') ω + Y ((.inl p, 1), k') ω)
          = fun k' : ℕ => pairEpisodePath i j p (D ω) (a₀ + ((k' : ℝ) + 1) * (2 * Δ))
            - pairEpisodePath i j p (D ω) (a₀ + (k' : ℝ) * (2 * Δ)) := by
        funext k'
        rw [hslot ω hGω p k']
        simp only [ht]
        push_cast
        ring_nf
      simp only [hU_def] at hU
      rwa [e] at hU
    · have hy0 : Y ((.inl p, 0), (k : ℕ)) ω ∈ ({0} : Set ℝ) := hsk ((.inl p, 0))
      have hy1 : Y ((.inl p, 1), (k : ℕ)) ω ∈ ({0} : Set ℝ) := hsk ((.inl p, 1))
      rw [Set.mem_singleton_iff] at hy0 hy1
      have hs := hslot ω hGω p k
      rw [hy0, hy1, zero_add] at hs
      rw [← h2, ← h0]
      linarith
    · have hy := hsk ((.inr c, 1))
      simp only [slotSet, hc, ↓reduceIte, Set.mem_singleton_iff] at hy
      rw [hYG ω hGω] at hy
      rw [← h2, ← h1]
      have e : 2 * (k : ℕ) + ((1 : Fin 2) : ℕ) + 1 = 2 * ((k : ℕ) + 1) := by simp; ring
      have e' : 2 * (k : ℕ) + ((1 : Fin 2) : ℕ) = 2 * (k : ℕ) + 1 := by simp
      rw [e, e'] at hy
      show pairCount i j c (D ω) _ = pairCount i j c (D ω) _
      have : pauseCountPath i j (.inr c) (D ω) (t (2 * ((k : ℕ) + 1)))
          = pauseCountPath i j (.inr c) (D ω) (t (2 * (k : ℕ) + 1)) := by linarith
      exact this
    · have hl := hfresh.1 c
      have hGl : (D ω).part (GenerativeWorld.refOrientation H) (pairLevelParts i j c)
          = Z' (pairLevelParts i j c) ω := hGω.1 (.inr (.inl c))
      rw [← hGl] at hl
      have hidx : (C ω).2.1 k c = ⌊pairCount i j c (D ω) (a₀ + 2 * k * Δ + Δ)⌋ := by
        show ⌊path (.inr c) ω (t (2 * k + 1))⌋ = _
        rw [hpathG ω hGω, h1]
        rfl
      rw [hidx] at hl
      exact hl
    · have hl := hfresh.2.1 0
      have hGl : (D ω).part (GenerativeWorld.refOrientation H) (msgJitterParts i j 0)
          = Z' (msgJitterParts i j 0) ω := hGω.1 (.inr (.inr (.inl 0)))
      rw [← hGl] at hl
      have e : msgIdx (extendInj ((C ω).2.2 0)) (extendInj ((C ω).2.2 1)) 0 k
          = msg ((D ω).offset i, (D ω).logRate i, (D ω).wander i) 0 k := by
        simp only [msgIdx, Matrix.cons_val_zero, extendInj_coe, hmsgω]
      rw [e] at hl
      exact hl
    · have hl := hfresh.2.1 1
      have hGl : (D ω).part (GenerativeWorld.refOrientation H) (msgJitterParts i j 1)
          = Z' (msgJitterParts i j 1) ω := hGω.1 (.inr (.inr (.inl 1)))
      rw [← hGl] at hl
      have e : msgIdx (extendInj ((C ω).2.2 0)) (extendInj ((C ω).2.2 1)) 1 k
          = msg ((D ω).offset i, (D ω).logRate i, (D ω).wander i) 1 k := by
        simp only [msgIdx, Matrix.cons_val_one, Matrix.cons_val_zero, extendInj_coe, hmsgω]
      rw [e] at hl
      exact hl
    · have hl := hfresh.2.2 0
      have e : msgDropParts (R := R) i j (extendInj ((C ω).2.2 0)) (extendInj ((C ω).2.2 1))
          (0, k) = .dropped i j (msg ((D ω).offset i, (D ω).logRate i, (D ω).wander i) 0 k) := by
        simp only [msgDropParts, Matrix.cons_val_zero, extendInj_coe, hmsgω]
      have hGl : (D ω).part (GenerativeWorld.refOrientation H)
          (.dropped i j (msg ((D ω).offset i, (D ω).logRate i, (D ω).wander i) 0 k))
          = Z' (.dropped i j (msg ((D ω).offset i, (D ω).logRate i, (D ω).wander i) 0 k)) ω :=
        hGω.1 (.inr (.inr (.inr (0, msg ((D ω).offset i, (D ω).logRate i, (D ω).wander i) 0 k))))
      rw [e, ← hGl] at hl
      exact hl
    · have hl := hfresh.2.2 1
      have e : msgDropParts (R := R) i j (extendInj ((C ω).2.2 0)) (extendInj ((C ω).2.2 1))
          (1, k) = .dropped j i (msg ((D ω).offset i, (D ω).logRate i, (D ω).wander i) 1 k) := by
        simp only [msgDropParts, Matrix.cons_val_one, Matrix.cons_val_zero, extendInj_coe,
          hmsgω]
      have hGl : (D ω).part (GenerativeWorld.refOrientation H)
          (.dropped j i (msg ((D ω).offset i, (D ω).logRate i, (D ω).wander i) 1 k))
          = Z' (.dropped j i (msg ((D ω).offset i, (D ω).logRate i, (D ω).wander i) 1 k)) ω :=
        hGω.1 (.inr (.inr (.inr (1, msg ((D ω).offset i, (D ω).logRate i, (D ω).wander i) 1 k))))
      rw [e, ← hGl] at hl
      exact hl
  -- outside the null set and the events `E₂`, `E₃`, the flagged slots are good
  have hCB : C ⁻¹' B ⊆ (Gᶜ ∪ E₂) ∪ E₃ := by
    intro ω hω
    by_contra hno
    simp only [Set.mem_union, not_or, Set.mem_compl_iff, not_not] at hno
    obtain ⟨⟨hGω, hE₂ω⟩, hE₃ω⟩ := hno
    -- at least `n` slots are eligible
    have hcardp : ∀ p : Fin 9,
        (((Finset.range K).filter fun k => Δ < U p k ω).card : ℝ) * Δ ≤ β + S := by
      intro p
      have hb := card_gt_mul_le_of_lindley (b := fun k => U p k ω)
        (J := fun k => max (Y ((.inl p, 0), k) ω + Y ((.inl p, 1), k) ω) 0) (D := 2 * Δ)
        hΔ.le (by linarith) (fun k => lindleyFrom_nonneg hβ _ _ k) (fun k => le_rfl) K
      have hmono := (episodeProcess_pairEpisodePath hD i j p).monotone ω
      have hterm : ∀ k : ℕ, max (Y ((.inl p, 0), k) ω + Y ((.inl p, 1), k) ω) 0
          = pairEpisodePath i j p (D ω) (t (2 * (k + 1)))
            - pairEpisodePath i j p (D ω) (t (2 * k)) := by
        intro k
        rw [hslot ω hGω p k]
        exact max_eq_left (sub_nonneg.2 (hmono (htmono (by omega))))
      have hsum : ∑ k ∈ Finset.range K, max (Y ((.inl p, 0), k) ω + Y ((.inl p, 1), k) ω) 0
          = pairEpisodePath i j p (D ω) (a₀ + 2 * K * Δ) - pairEpisodePath i j p (D ω) a₀ := by
        rw [Finset.sum_congr rfl fun k _ => hterm k,
          Finset.sum_range_sub (fun k => pairEpisodePath i j p (D ω) (t (2 * k)))]
        simp only [ht]
        push_cast
        ring_nf
      have hlt : pairEpisodePath i j p (D ω) (a₀ + 2 * K * Δ)
          - pairEpisodePath i j p (D ω) a₀ < S := by
        by_contra h
        exact hE₂ω (Set.mem_iUnion.2 ⟨p, not_lt.1 h⟩)
      have h0 : U p 0 ω = β := rfl
      simp only [h0] at hb
      linarith
    have hnot : ((Finset.range K).filter fun k => ω ∉ elig k)
        ⊆ Finset.univ.biUnion fun p : Fin 9 => (Finset.range K).filter fun k => Δ < U p k ω := by
      intro k hk
      simp only [Finset.mem_filter, helig_def, Set.mem_ofPred_eq, not_forall, not_le] at hk
      obtain ⟨hkK, p, hp⟩ := hk
      exact Finset.mem_biUnion.2 ⟨p, Finset.mem_univ _, Finset.mem_filter.2 ⟨hkK, hp⟩⟩
    have hcardnot : (((Finset.range K).filter fun k => ω ∉ elig k).card : ℝ) * Δ
        ≤ 9 * (β + S) := by
      calc (((Finset.range K).filter fun k => ω ∉ elig k).card : ℝ) * Δ
          ≤ ((Finset.univ.biUnion fun p : Fin 9 =>
              (Finset.range K).filter fun k => Δ < U p k ω).card : ℝ) * Δ := by
            gcongr
        _ ≤ (∑ p : Fin 9, (((Finset.range K).filter fun k => Δ < U p k ω).card : ℝ)) * Δ := by
            gcongr
            exact_mod_cast Finset.card_biUnion_le
        _ = ∑ p : Fin 9, (((Finset.range K).filter fun k => Δ < U p k ω).card : ℝ) * Δ :=
            Finset.sum_mul _ _ _
        _ ≤ ∑ _p : Fin 9, (β + S) := Finset.sum_le_sum fun p _ => hcardp p
        _ = 9 * (β + S) := by simp; ring
    have hind_sum : ∀ E : ℕ → Set Ω, ∑ k ∈ Finset.range K, (E k).indicator (fun _ => (1 : ℕ)) ω
        = ((Finset.range K).filter fun k => ω ∈ E k).card := by
      intro E
      simp only [Set.indicator_apply]
      rw [Finset.sum_boole]
      simp
    have helig_n : n ≤ ∑ k ∈ Finset.range K, (elig k).indicator (fun _ => (1 : ℕ)) ω := by
      rw [hind_sum]
      have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.range K)
        (fun k => ω ∈ elig k)
      rw [Finset.card_range] at hsplit
      have hreal : (((Finset.range K).filter fun k => ω ∉ elig k).card : ℝ) ≤ K - n := by
        have h1 : (((Finset.range K).filter fun k => ω ∉ elig k).card : ℝ) * Δ ≤ (K - n) * Δ := by
          nlinarith
        exact le_of_mul_le_mul_right h1 hΔ
      have hcast : ((((Finset.range K).filter fun k => ω ∈ elig k).card : ℕ) : ℝ)
          + (((Finset.range K).filter fun k => ω ∉ elig k).card : ℝ) = K := by
        exact_mod_cast hsplit
      have : (n : ℝ) ≤ (((Finset.range K).filter fun k => ω ∈ elig k).card : ℝ) := by linarith
      have h' : n ≤ ((Finset.range K).filter fun k => ω ∈ elig k).card := by exact_mod_cast this
      convert h' using 2
      ext k
      simp only [Finset.mem_filter]
    -- the flagged slots show the jitters waited for at strictly increasing indices
    have hinc : ∀ (k₁ k₂ : Fin K), k₁ < k₂ → ω ∈ succ k₂ → ∀ c, redraw c = true →
        (C ω).2.1 k₁ c < (C ω).2.1 k₂ c := by
      intro k₁ k₂ hlt hs c hc
      have hy := (show ∀ ι, Y (ι, (k₂ : ℕ)) ω ∈ slotSet redraw ι by
        simpa [hsucc_def] using hs) (.inr c, 0)
      simp only [slotSet, hc, ↓reduceIte, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one,
        Set.mem_Ici] at hy
      rw [hYG ω hGω] at hy
      simp only [Fin.val_zero, add_zero] at hy
      show ⌊path (.inr c) ω (t (2 * k₁ + 1))⌋ < ⌊path (.inr c) ω (t (2 * k₂ + 1))⌋
      rw [hpathG ω hGω, hpathG ω hGω, ← htsucc (2 * k₂)]
      have hk : (k₁ : ℕ) < k₂ := hlt
      refine floor_lt_of_inc (pairCount_monotone (hD.shaped ω) i j c) (htmono (by omega)) ?_
      rw [htsucc]
      exact hy
    have hinjl : ∀ c, redraw c = true →
        Set.InjOn (fun k => (C ω).2.1 k c) ↑(flagged (C ω).1) := by
      intro c hc k₁ hk₁ k₂ hk₂ heq
      have hs₁ : ω ∈ succ k₁ := by
        have h : ω ∈ elig k₁ ∧ ω ∈ succ k₁ := by simpa [hflagged, hC_def] using hk₁
        exact h.2
      have hs₂ : ω ∈ succ k₂ := by
        have h : ω ∈ elig k₂ ∧ ω ∈ succ k₂ := by simpa [hflagged, hC_def] using hk₂
        exact h.2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact (hinc k₁ k₂ hlt hs₂ c hc).ne heq
      · exact (hinc k₂ k₁ hlt hs₁ c hc).ne heq.symm
    have hinjm : ∀ l, Function.Injective ((C ω).2.2 l) := by
      intro l
      show Function.Injective (msg (clockValues Z' i ω) l)
      rw [hclockG ω hGω]
      exact hinj ω l
    rcases hω with hcard | ⟨c, hc, hni⟩ | ⟨l, hl⟩
    · apply hE₃ω
      refine ⟨?_, helig_n⟩
      rw [hind_sum]
      have e : ((Finset.range K).filter fun k => ω ∈ elig k ∩ succ k).card
          = (flagged (C ω).1).card := by
        rw [hflagged]
        simp only [hC_def, decide_eq_true_eq]
        rw [← Finset.card_map (Fin.valEmbedding)]
        congr 1
        ext k
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, Finset.mem_univ,
          true_and, Fin.valEmbedding_apply, Set.mem_inter_iff]
        constructor
        · rintro ⟨hk, h⟩
          exact ⟨⟨k, hk⟩, h, rfl⟩
        · rintro ⟨k', h, rfl⟩
          exact ⟨k'.isLt, h⟩
      convert e.trans_le hcard using 2
      ext k
      simp only [Finset.mem_filter]
    · exact hni (hinjl c hc)
    · exact hl (hinjm l)
  -- the bound
  set Ebad := {ω | ∀ k : Fin K, ¬ (Draw.QuietWindow (D ω) i j (a₀ + 2 * k * Δ) Δ ε redraw
        ∧ Draw.GoodMessages (D ω) i j ε
          (msg ((D ω).offset i, (D ω).logRate i, (D ω).wander i) 0 k)
          (msg ((D ω).offset i, (D ω).logRate i, (D ω).wander i) 1 k))} with hEbad
  have hmain : Ebad ⊆ (Gᶜ ∪ E₁) ∪ (Ebad ∩ (G ∩ E₁ᶜ)) := by
    intro ω hω
    by_cases hGω : ω ∈ G
    · by_cases hE : ω ∈ E₁
      · exact Or.inl (Or.inr hE)
      · exact Or.inr ⟨hω, hGω, hE⟩
    · exact Or.inl (Or.inl hGω)
  have hq := measure_le_of_indep_countable (hCm.mono hmS_le le_rfl) hindC hEa hcover hca
  have hPCB : P (C ⁻¹' B) ≤ P E₂ + P E₃ :=
    calc P (C ⁻¹' B) ≤ P ((Gᶜ ∪ E₂) ∪ E₃) := measure_mono hCB
      _ ≤ P (Gᶜ ∪ E₂) + P E₃ := measure_union_le _ _
      _ ≤ (P Gᶜ + P E₂) + P E₃ := add_le_add_left (measure_union_le _ _) _
      _ = P E₂ + P E₃ := by rw [hG0, zero_add]
  calc P Ebad
      ≤ P ((Gᶜ ∪ E₁) ∪ (Ebad ∩ (G ∩ E₁ᶜ))) := measure_mono hmain
    _ ≤ (P Gᶜ + P E₁) + P (Ebad ∩ (G ∩ E₁ᶜ)) :=
      (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
    _ ≤ (0 + P E₁) + (P (C ⁻¹' B) + (1 - freshProb f i j ε) ^ (r + 1)) := by
      rw [hG0]
      exact add_le_add_right hq _
    _ ≤ (0 + ∑ p : Fin 9, ENNReal.ofReal (Real.exp (-θ * β)))
        + ((∑ p : Fin 9, ENNReal.ofReal (Real.exp (pairEpisodeRate f i j p * (2 * K * Δ)
          * (M - 1) - θ * S)) + (1 - slotProbOn f i j Δ redraw / 2) ^ n * 2 ^ r)
          + (1 - freshProb f i j ε) ^ (r + 1)) := by
      gcongr
      exact hPCB.trans (add_le_add hPE₂ hPE₃)
    _ = _ := by
      rw [quietTailOn, Finset.sum_add_distrib]
      ring

/-- The bound of `streaming_no_quiet_pingPong_tail_le` on the probability that none of `K`
slots is quiet (`quietTail`). -/
noncomputable def quietTail (f : Member m) (i j : H) (θ M β S Δ ε : ℝ) (K n r : ℕ) : ℝ≥0∞ :=
  ∑ p : Fin 9, (ENNReal.ofReal (Real.exp (-θ * β))
      + ENNReal.ofReal (Real.exp (pairEpisodeRate f i j p * (2 * K * Δ) * (M - 1) - θ * S)))
    + (1 - slotProb f i j Δ / 2) ^ n * 2 ^ r + (1 - freshProb f i j ε) ^ (r + 1)

/-- The ping-pong exchanges of the slots `k < K` of a draw whose two messages are delivered
(`Draw.pingPongWindow`): the ping of slot `k` is sent at `a + 2 k Δ + Δ` as message `qi k` of
`i`, and the pong is message `qj k` of `j`. -/
noncomputable def Draw.pingPongWindow (d : Draw H R) (f : Member m) (i j : H) (a Δ : ℝ) (K : ℕ)
    (qi qj : ℕ → ℕ) : List ProbeExchange := by
  classical
  exact ((List.range K).filter fun k : ℕ => decide (¬ d.lost f i j (a + 2 * k * Δ + Δ) (qi k)
    ∧ ¬ d.lost f j i (d.observed f i j (a + 2 * k * Δ + Δ) (qi k)) (qj k))).map fun k : ℕ =>
      Draw.pingPongExchange d f i j (a + 2 * k * Δ + Δ) (qi k) (qj k)

omit [MeasurableSpace Ω] in
/-- An exchange of `Draw.pingPongWindow` is the ping-pong exchange of one of its slots. -/
theorem Draw.mem_pingPongWindow {d : Draw H R} {i j : H} {a Δ : ℝ} {K : ℕ} {qi qj : ℕ → ℕ}
    {x : ProbeExchange} (hx : x ∈ Draw.pingPongWindow d f i j a Δ K qi qj) :
    ∃ k < K, x = Draw.pingPongExchange d f i j (a + 2 * k * Δ + Δ) (qi k) (qj k) := by
  classical
  unfold Draw.pingPongWindow at hx
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
  exact ⟨k, List.mem_range.1 (List.mem_filter.1 hk).1, rfl⟩

omit [MeasurableSpace Ω] in
/-- The exchange of a slot whose two messages are delivered belongs to `Draw.pingPongWindow`. -/
theorem Draw.pingPongExchange_mem_pingPongWindow {d : Draw H R} {i j : H} {a Δ : ℝ} {K : ℕ}
    {qi qj : ℕ → ℕ} {k : ℕ} (hk : k < K) (h₁ : ¬ d.lost f i j (a + 2 * k * Δ + Δ) (qi k))
    (h₂ : ¬ d.lost f j i (d.observed f i j (a + 2 * k * Δ + Δ) (qi k)) (qj k)) :
    Draw.pingPongExchange d f i j (a + 2 * k * Δ + Δ) (qi k) (qj k)
      ∈ Draw.pingPongWindow d f i j a Δ K qi qj := by
  classical
  unfold Draw.pingPongWindow
  exact List.mem_map.2 ⟨k, List.mem_filter.2 ⟨List.mem_range.2 hk, by simp [h₁, h₂]⟩, rfl⟩

/-- **Two-window ping-pong tracking fails with small probability in the streaming model**
(`streaming_twoWindowPingPong_fail_le`). Under the hypotheses of
`streaming_no_quiet_pingPong_tail_le` on two windows of `K` slots each, starting at `a₁` and at
`a₂`, with half slots of length `Δ` at least the least round-trip time plus `ε` and long enough for
both messages of an exchange to access the wireless channel (`hTc`, as in
`Draw.pingPongExchange_clean_of_quiet`), let each world be built from its draw,
`κ = exp m.clockTolerance - 1 ≤ 1/100`, and let the send times `a + 2 k Δ + Δ` of the windows
satisfy the window geometry of `twoWindowPingPong_error_le` for
`δ = pingPongSpan κ bF bB ε maxLag` with the least delays `bF`, `bB` of the draw. The estimator is
given the delivered exchanges of the two windows (`Draw.pingPongWindow`). Then the probability that
the two-window ping-pong estimate at `i`'s reading of `t` is missing or misses
`C_j(t) - C_i(t) - asymOffset bF bB` by more than the bound of
`Draw.twoWindowPingPong_error_le_of_quiet` is at most twice `quietTail`. -/
theorem streaming_twoWindowPingPong_fail_le (hD : Prior m f P D)
    (hpart_meas : ∀ o p, AEMeasurable (fun ω => (D ω).part o p) P) {θ M : ℝ}
    (hsub : MemberSubExp f θ M) (hst : MemberStable f θ M)
    (hsubS : ∀ h, SubExpLaw (f.stormLaw h) θ M) (hstS : ∀ h, f.stormRate h * (M - 1) ≤ θ)
    (hsubC : SubExpLaw f.channelStormLaw θ M) (hstC : f.channelStormRate * (M - 1) ≤ θ)
    {Wd : Ω → World H R} (hW : ∀ ω, Devices m f (D ω) (Wd ω))
    (hκ : Real.exp m.clockTolerance - 1 ≤ 1 / 100) {i j : H} (hij : i ≠ j)
    {qi₁ qj₁ qi₂ qj₂ : ℕ → ℕ} (hqi₁ : Function.Injective qi₁) (hqj₁ : Function.Injective qj₁)
    (hqi₂ : Function.Injective qi₂) (hqj₂ : Function.Injective qj₂) (a₁ a₂ : ℝ)
    {Δ ε maxLag Wn t : ℝ} (hΔ : 0 < Δ) (hε : 0 ≤ ε) (hmax : 0 ≤ maxLag) (hWn : 0 < Wn)
    (hT : ∀ ω, Draw.leastDelay (D ω) f i j + Draw.leastDelay (D ω) f j i + ε ≤ Δ)
    (hTc : ∀ ω, Draw.leastDelay (D ω) f i m.sender ≤ Δ
      ∧ Draw.leastDelay (D ω) f i j + ε / 2 + Draw.leastDelay (D ω) f j m.sender ≤ Δ)
    (K n r : ℕ) {β S : ℝ} (hβ : 0 ≤ β) (hnK : n * Δ + 9 * (β + S) ≤ K * Δ)
    (h₁ : ∀ k < K, t - 2 * Wn ≤ a₁ + 2 * k * Δ + Δ)
    (hsep : ∀ ω, ∀ k₁ < K, ∀ k₂ < K, a₁ + 2 * k₁ * Δ + Δ
      + pingPongSpan (Real.exp m.clockTolerance - 1) (Draw.leastDelay (D ω) f i j)
        (Draw.leastDelay (D ω) f j i) ε maxLag + Wn / 2 ≤ a₂ + 2 * k₂ * Δ + Δ)
    (h₂ : ∀ ω, ∀ k < K, t - Wn ≤ a₂ + 2 * k * Δ + Δ ∧ a₂ + 2 * k * Δ + Δ
      + pingPongSpan (Real.exp m.clockTolerance - 1) (Draw.leastDelay (D ω) f i j)
        (Draw.leastDelay (D ω) f j i) ε maxLag ≤ t) :
    P {ω | ¬ ∃ v, twoWindowPingPongEst maxLag
          ((Draw.pingPongWindow (D ω) f i j a₁ Δ K qi₁ qj₁).map
            (·.pingPong ((Wd ω).clock i) ((Wd ω).clock j)))
          ((Draw.pingPongWindow (D ω) f i j a₂ Δ K qi₂ qj₂).map
            (·.pingPong ((Wd ω).clock i) ((Wd ω).clock j))) (((Wd ω).clock i).read t) = some v
        ∧ |v - (((Wd ω).clock j).read t - ((Wd ω).clock i).read t
            - asymOffset (Draw.leastDelay (D ω) f i j) (Draw.leastDelay (D ω) f j i))|
          ≤ 3 * pingPongExcess (Real.exp m.clockTolerance - 1) (Draw.leastDelay (D ω) f i j)
              (Draw.leastDelay (D ω) f j i) ε maxLag
            + 3 * (Real.exp m.clockTolerance - 1)
              * |Draw.leastDelay (D ω) f i j - Draw.leastDelay (D ω) f j i|
            + 3 * (Real.exp m.clockTolerance * m.driftBound)
              * pingPongSpan (Real.exp m.clockTolerance - 1) (Draw.leastDelay (D ω) f i j)
                (Draw.leastDelay (D ω) f j i) ε maxLag ^ 2
            + 21 / 5 * (Real.exp m.clockTolerance * m.driftBound) * Wn ^ 2}
      ≤ 2 * quietTail f i j θ M β S Δ ε K n r := by
  have hsubset : {ω | ¬ ∃ v, twoWindowPingPongEst maxLag
          ((Draw.pingPongWindow (D ω) f i j a₁ Δ K qi₁ qj₁).map
            (·.pingPong ((Wd ω).clock i) ((Wd ω).clock j)))
          ((Draw.pingPongWindow (D ω) f i j a₂ Δ K qi₂ qj₂).map
            (·.pingPong ((Wd ω).clock i) ((Wd ω).clock j))) (((Wd ω).clock i).read t) = some v
        ∧ |v - (((Wd ω).clock j).read t - ((Wd ω).clock i).read t
            - asymOffset (Draw.leastDelay (D ω) f i j) (Draw.leastDelay (D ω) f j i))|
          ≤ 3 * pingPongExcess (Real.exp m.clockTolerance - 1) (Draw.leastDelay (D ω) f i j)
              (Draw.leastDelay (D ω) f j i) ε maxLag
            + 3 * (Real.exp m.clockTolerance - 1)
              * |Draw.leastDelay (D ω) f i j - Draw.leastDelay (D ω) f j i|
            + 3 * (Real.exp m.clockTolerance * m.driftBound)
              * pingPongSpan (Real.exp m.clockTolerance - 1) (Draw.leastDelay (D ω) f i j)
                (Draw.leastDelay (D ω) f j i) ε maxLag ^ 2
            + 21 / 5 * (Real.exp m.clockTolerance * m.driftBound) * Wn ^ 2}
      ⊆ {ω | ∀ k < K, ¬ Draw.QuietSlot (D ω) i j (a₁ + 2 * k * Δ) Δ ε (qi₁ k) (qj₁ k)}
        ∪ {ω | ∀ k < K, ¬ Draw.QuietSlot (D ω) i j (a₂ + 2 * k * Δ) Δ ε (qi₂ k) (qj₂ k)} := by
    intro ω hω
    by_contra hno
    rw [Set.mem_union, not_or] at hno
    obtain ⟨hn₁, hn₂⟩ := hno
    have hq₁ : ∃ k < K, Draw.QuietSlot (D ω) i j (a₁ + 2 * k * Δ) Δ ε (qi₁ k) (qj₁ k) := by
      by_contra h
      exact hn₁ fun k hk hq => h ⟨k, hk, hq⟩
    have hq₂ : ∃ k < K, Draw.QuietSlot (D ω) i j (a₂ + 2 * k * Δ) Δ ε (qi₂ k) (qj₂ k) := by
      by_contra h
      exact hn₂ fun k hk hq => h ⟨k, hk, hq⟩
    obtain ⟨k₁, hk₁, hs₁⟩ := hq₁
    obtain ⟨k₂, hk₂, hs₂⟩ := hq₂
    have hd := hD.shaped ω
    have he₁ := Draw.quietExchange_of_quietSlot hd hΔ.le le_rfl hs₁
    have he₂ := Draw.quietExchange_of_quietSlot hd hΔ.le le_rfl hs₂
    obtain ⟨hl₁, hl₁', -, -, -⟩ := Draw.pingPongExchange_clean_of_quiet hd hε (hT ω) (hTc ω) he₁
    obtain ⟨hl₂, hl₂', -, -, -⟩ := Draw.pingPongExchange_clean_of_quiet hd hε (hT ω) (hTc ω) he₂
    apply hω
    refine Draw.twoWindowPingPong_error_le_of_quiet (hW ω) hd hκ hε hmax (hT ω) (hTc ω) ?_
      ⟨_, _, _, Draw.pingPongExchange_mem_pingPongWindow hk₁ hl₁ hl₁', he₁⟩
      ⟨_, _, _, Draw.pingPongExchange_mem_pingPongWindow hk₂ hl₂ hl₂', he₂⟩ hWn ?_ ?_ ?_
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨k, -, rfl⟩ := Draw.mem_pingPongWindow hx
        exact ⟨_, _, _, rfl⟩
      · obtain ⟨k, -, rfl⟩ := Draw.mem_pingPongWindow hx
        exact ⟨_, _, _, rfl⟩
    · intro x hx
      obtain ⟨k, hk, rfl⟩ := Draw.mem_pingPongWindow hx
      exact h₁ k hk
    · intro x hx y hy
      obtain ⟨k, hk, rfl⟩ := Draw.mem_pingPongWindow hx
      obtain ⟨k', hk', rfl⟩ := Draw.mem_pingPongWindow hy
      exact hsep ω k hk k' hk'
    · intro y hy
      obtain ⟨k, hk, rfl⟩ := Draw.mem_pingPongWindow hy
      exact h₂ ω k hk
  calc _ ≤ P ({ω | ∀ k < K, ¬ Draw.QuietSlot (D ω) i j (a₁ + 2 * k * Δ) Δ ε (qi₁ k) (qj₁ k)}
        ∪ {ω | ∀ k < K, ¬ Draw.QuietSlot (D ω) i j (a₂ + 2 * k * Δ) Δ ε (qi₂ k) (qj₂ k)}) :=
        measure_mono hsubset
    _ ≤ quietTail f i j θ M β S Δ ε K n r + quietTail f i j θ M β S Δ ε K n r :=
        (measure_union_le _ _).trans (add_le_add
          (streaming_no_quiet_pingPong_tail_le hD hpart_meas hsub hst hsubS hstS hsubC hstC hij
            hqi₁ hqj₁ a₁ hΔ ε K n r hβ hnK)
          (streaming_no_quiet_pingPong_tail_le hD hpart_meas hsub hst hsubS hstS hsubC hstC hij
            hqi₂ hqj₂ a₂ hΔ ε K n r hβ hnK))
    _ = 2 * quietTail f i j θ M β S Δ ε K n r := (two_mul _).symm

end QuietTail

/-! ## Pings scheduled by host `i`'s clock -/

section ClockSchedule

variable {H : Type} {R : ℕ} {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
  {P : Measure Ω} {D : Ω → Draw H R}

/-- The reading at true time `t` of host `i`'s clock with clock values `v` (its offset, its
log-rate and its wander bands), with the integral computed as a limit of Riemann sums
(`clockReadingOf`). -/
noncomputable def clockReadingOf (f : Member m) (i : H) (v : ℝ × ℝ × (ℕ → Time → ℝ))
    (t : Time) : ℝ :=
  v.1 + integralM (fun u => Real.exp (v.2.1 + ∑ k ∈ Finset.range f.scales,
    smoothBandM (f.wanderSize i k) (f.wanderTime i k) (v.2.2 k) u)) 0 t

/-- `clockReadingOf` is measurable in the clock values. -/
theorem measurable_clockReadingOf (f : Member m) (i : H) (t : Time) :
    Measurable fun v : ℝ × ℝ × (ℕ → Time → ℝ) => clockReadingOf f i v t := by
  unfold clockReadingOf
  refine measurable_fst.add (measurable_integralM (fun u => ?_) 0 t)
  exact Real.continuous_exp.measurable.comp ((measurable_fst.comp measurable_snd).add
    (Finset.measurable_sum _ fun k _ => (measurable_smoothBandM _ _ u).comp
      ((measurable_pi_apply k).comp (measurable_snd.comp measurable_snd))))

/-- On the clock values of a shaped draw, `clockReadingOf` is the reading of host `i`'s
clock. -/
theorem clockReadingOf_eq {d : Draw H R} (hd : d.Shaped f) (i : H) (t : Time) :
    clockReadingOf f i (d.offset i, d.logRate i, d.wander i) t = d.reading f i t := by
  unfold clockReadingOf Draw.reading
  congr 1
  have hfun : (fun u => Real.exp (d.logRate i + ∑ k ∈ Finset.range f.scales,
      smoothBandM (f.wanderSize i k) (f.wanderTime i k) (d.wander i k) u))
      = fun u => Real.exp (d.logRateAt f i u) := by
    funext u
    congr 1
    unfold Draw.logRateAt
    congr 1
    exact Finset.sum_congr rfl fun k _ => smoothBandM_eq (hd.wander_continuous i k) u
  rw [hfun]
  exact integralM_eq (Real.continuous_exp.comp (Draw.continuous_logRateAt hd i)) 0 t

/-- The number of the first tick at or after true time `A` of a timer that ticks whenever host
`i`'s clock, with clock values `v`, reads `c₀ + n Ptick` for an integer `n` (`tickAfter`). -/
noncomputable def tickAfter (f : Member m) (i : H) (c₀ Ptick A : ℝ)
    (v : ℝ × ℝ × (ℕ → Time → ℝ)) : ℤ :=
  ⌈(clockReadingOf f i v A - c₀) / Ptick⌉

/-- The message numbers of slot `k` when host `i` pings on its timer (`clockMsg`): the ping of the
first tick `n` at or after `a₀ + 2 k Δ + Δ` is message `qI n` from `i` to `j`, and its pong is
message `qJ n` from `j` to `i`. -/
noncomputable def clockMsg (f : Member m) (i : H) (c₀ Ptick a₀ Δ : ℝ) (qI qJ : ℤ → ℕ) {K : ℕ}
    (v : ℝ × ℝ × (ℕ → Time → ℝ)) (l : Fin 2) (k : Fin K) : ℕ :=
  ![qI, qJ] l (tickAfter f i c₀ Ptick (a₀ + 2 * k * Δ + Δ) v)

/-- `clockMsg` is measurable in the clock values. -/
theorem measurable_clockMsg (f : Member m) (i : H) (c₀ Ptick a₀ Δ : ℝ) (qI qJ : ℤ → ℕ)
    (K : ℕ) : Measurable (clockMsg f i c₀ Ptick a₀ Δ qI qJ (K := K)) :=
  Measurable.of_eval fun l => Measurable.of_eval fun _ =>
    (measurable_of_countable (![qI, qJ] l)).comp (Int.measurable_ceil.comp
      (((measurable_clockReadingOf f i _).sub_const c₀).div_const Ptick))

/-- **The ticks of later slots come later** (`clockMsg_injective`). In a world built from a shaped
draw, if the clock of host `i`, whose rate is within `κ = exp m.clockTolerance - 1 < 1` of one,
advances by at least the timer period `Ptick` over `2 Δ`, then the first ticks after the slots'
midpoints are distinct, so for injective `qI`, `qJ` the message numbers of the slots are
distinct. -/
theorem clockMsg_injective {d : Draw H R} {w : World H R} (hw : Devices m f d w)
    (hd : d.Shaped f) {i : H} (hκ : Real.exp m.clockTolerance - 1 < 1) {c₀ Ptick a₀ Δ : ℝ}
    (hPtick : 0 < Ptick) (hgap : Ptick ≤ (1 - (Real.exp m.clockTolerance - 1)) * (2 * Δ))
    {qI qJ : ℤ → ℕ} (hqI : Function.Injective qI) (hqJ : Function.Injective qJ) {K : ℕ}
    (l : Fin 2) :
    Function.Injective (clockMsg f i c₀ Ptick a₀ Δ qI qJ (K := K)
      (d.offset i, d.logRate i, d.wander i) l) := by
  have hC := Draw.hostRateBounds hw hd i
  have hread : ∀ t, clockReadingOf f i (d.offset i, d.logRate i, d.wander i) t
      = (w.clock i).read t := fun t => by rw [clockReadingOf_eq hd i t, hw.clock i t]
  have hmono : StrictMono fun k : Fin K =>
      tickAfter f i c₀ Ptick (a₀ + 2 * k * Δ + Δ) (d.offset i, d.logRate i, d.wander i) := by
    intro k k' hkk'
    simp only [tickAfter, hread]
    have hk : (k : ℝ) + 1 ≤ k' := by exact_mod_cast hkk'
    have hΔ0 : 0 ≤ Δ := by
      have : 0 < (1 - (Real.exp m.clockTolerance - 1)) * (2 * Δ) := lt_of_lt_of_le hPtick hgap
      have h1 : 0 < 1 - (Real.exp m.clockTolerance - 1) := by linarith
      nlinarith
    have hle : a₀ + 2 * k * Δ + Δ ≤ a₀ + 2 * k' * Δ + Δ := by nlinarith
    have hadv := (hC.read_sub_mem hle).1
    have hgap' : Ptick ≤ (w.clock i).read (a₀ + 2 * k' * Δ + Δ)
        - (w.clock i).read (a₀ + 2 * k * Δ + Δ) := by
      have h2 : 2 * Δ ≤ a₀ + 2 * k' * Δ + Δ - (a₀ + 2 * k * Δ + Δ) := by nlinarith
      have h3 : 0 ≤ 1 - (Real.exp m.clockTolerance - 1) := by linarith
      nlinarith [mul_le_mul_of_nonneg_left h2 h3]
    have hdiv : ((w.clock i).read (a₀ + 2 * k * Δ + Δ) - c₀) / Ptick + 1
        ≤ ((w.clock i).read (a₀ + 2 * k' * Δ + Δ) - c₀) / Ptick := by
      rw [div_add_one hPtick.ne', div_le_div_iff_of_pos_right hPtick]
      linarith
    calc ⌈((w.clock i).read (a₀ + 2 * k * Δ + Δ) - c₀) / Ptick⌉
        < ⌈((w.clock i).read (a₀ + 2 * k * Δ + Δ) - c₀) / Ptick⌉ + 1 := lt_add_one _
      _ = ⌈((w.clock i).read (a₀ + 2 * k * Δ + Δ) - c₀) / Ptick + 1⌉ :=
          (Int.ceil_add_one _).symm
      _ ≤ ⌈((w.clock i).read (a₀ + 2 * k' * Δ + Δ) - c₀) / Ptick⌉ := Int.ceil_mono hdiv
  fin_cases l
  · exact hqI.comp hmono.injective
  · exact hqJ.comp hmono.injective

/-- **Clock-scheduled pings find a quiet slot** (`streaming_no_quiet_clockSched_tail_le`). Under
the hypotheses of `streaming_no_quiet_window_tail_le`, let host `i` ping on a timer that ticks
whenever its clock reads `c₀ + n Ptick`, numbering the ping of tick `n` as message `qI n` and its
pong as message `qJ n` (injective), with `Ptick ≤ (1 - κ) 2 Δ` for `κ = exp m.clockTolerance - 1`.
Then the probability that for every slot `k < K` some exchange started in
`[a₀ + 2 k Δ + Δ, a₀ + 2 k Δ + 2 Δ - T]` with the messages of the slot's first tick
(`tickAfter`) is not quiet is at most `quietTailOn`. Host `i`'s clock sets which messages the slots
use; no conditioning on it is needed in the statement. -/
theorem streaming_no_quiet_clockSched_tail_le (hD : Prior m f P D)
    (hpart_meas : ∀ o p, AEMeasurable (fun ω => (D ω).part o p) P) {θ M : ℝ}
    (hsub : MemberSubExp f θ M) (hst : MemberStable f θ M)
    (hsubS : ∀ h, SubExpLaw (f.stormLaw h) θ M) (hstS : ∀ h, f.stormRate h * (M - 1) ≤ θ)
    (hsubC : SubExpLaw f.channelStormLaw θ M) (hstC : f.channelStormRate * (M - 1) ≤ θ)
    {Wd : Ω → World H R} (hW : ∀ ω, Devices m f (D ω) (Wd ω))
    (hκ : Real.exp m.clockTolerance - 1 < 1) {i j : H} (hij : i ≠ j) {qI qJ : ℤ → ℕ}
    (hqI : Function.Injective qI) (hqJ : Function.Injective qJ) (c₀ : ℝ) {Ptick : ℝ}
    (hPtick : 0 < Ptick) (a₀ : ℝ) {Δ T : ℝ} (hΔ : 0 < Δ)
    (hgap : Ptick ≤ (1 - (Real.exp m.clockTolerance - 1)) * (2 * Δ)) (ε : ℝ) (K n r : ℕ)
    {β S : ℝ} (hβ : 0 ≤ β) (hnK : n * Δ + 9 * (β + S) ≤ K * Δ) {redraw : Fin 6 → Bool}
    (hlev1 : ∀ c, redraw c = false → pairLevelLaw f i j c (Set.Iic (ε / 8)) = 1) :
    P {ω | ∀ k : Fin K, ¬ ∀ s, a₀ + 2 * k * Δ + Δ ≤ s → s + T ≤ a₀ + 2 * k * Δ + 2 * Δ →
        Draw.QuietExchange (D ω) i j s T ε
          (qI (tickAfter f i c₀ Ptick (a₀ + 2 * k * Δ + Δ)
            ((D ω).offset i, (D ω).logRate i, (D ω).wander i)))
          (qJ (tickAfter f i c₀ Ptick (a₀ + 2 * k * Δ + Δ)
            ((D ω).offset i, (D ω).logRate i, (D ω).wander i)))}
      ≤ quietTailOn f i j θ M β S Δ ε K n r redraw := by
  refine le_trans (measure_mono ?_) (streaming_no_quiet_window_tail_le hD hpart_meas hsub hst
    hsubS hstS hsubC hstC hij a₀ hΔ ε K n r hβ hnK hlev1
    (measurable_clockMsg f i c₀ Ptick a₀ Δ qI qJ K)
    fun ω l => clockMsg_injective (hW ω) (hD.shaped ω) hκ hPtick hgap hqI hqJ l)
  intro ω hω k hk
  apply hω k
  intro s hs₁ hs₂
  exact Draw.quietExchange_of_quietWindow (hD.shaped ω) hΔ.le hs₁ hs₂ hk.1 hk.2

/-- **True-time pings, waiting only for jitters that need a redraw**
(`streaming_no_quiet_pingPong_tail_le_redraw`): `streaming_no_quiet_window_tail_le` for fixed
injective message numbers `qi k` and `qj k` of slot `k`. A jitter `c` that is never redrawn but
whose level law is at or below `ε / 8` (for example a transmit jitter with `txJitterRate = 0` and
law `dirac 0`) is left out of `slotProbOn` with `redraw c = false`, so the bound decays. -/
theorem streaming_no_quiet_pingPong_tail_le_redraw (hD : Prior m f P D)
    (hpart_meas : ∀ o p, AEMeasurable (fun ω => (D ω).part o p) P) {θ M : ℝ}
    (hsub : MemberSubExp f θ M) (hst : MemberStable f θ M)
    (hsubS : ∀ h, SubExpLaw (f.stormLaw h) θ M) (hstS : ∀ h, f.stormRate h * (M - 1) ≤ θ)
    (hsubC : SubExpLaw f.channelStormLaw θ M) (hstC : f.channelStormRate * (M - 1) ≤ θ)
    {i j : H} (hij : i ≠ j) {qi qj : ℕ → ℕ} (hqi : Function.Injective qi)
    (hqj : Function.Injective qj) (a₀ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) (ε : ℝ) (K n r : ℕ) {β S : ℝ}
    (hβ : 0 ≤ β) (hnK : n * Δ + 9 * (β + S) ≤ K * Δ) {redraw : Fin 6 → Bool}
    (hlev1 : ∀ c, redraw c = false → pairLevelLaw f i j c (Set.Iic (ε / 8)) = 1) :
    P {ω | ∀ k : Fin K, ¬ (Draw.QuietWindow (D ω) i j (a₀ + 2 * k * Δ) Δ ε redraw
        ∧ Draw.GoodMessages (D ω) i j ε (qi k) (qj k))}
      ≤ quietTailOn f i j θ M β S Δ ε K n r redraw :=
  streaming_no_quiet_window_tail_le hD hpart_meas hsub hst hsubS hstS hsubC hstC hij a₀ hΔ ε K n r
    hβ hnK hlev1 (msg := fun _ l k => ![qi k, qj k] l) measurable_const fun _ l => by
      fin_cases l
      · exact hqi.comp Fin.val_injective
      · exact hqj.comp Fin.val_injective

/-- The true time at which clock `C` reads `c` (`tickTime`), when there is one. -/
noncomputable def tickTime (C : Clock) (c : ℝ) : Time := Function.invFun C.read c

/-- A clock whose rate is within `κ < 1` of one reads every value, at `tickTime`. -/
theorem read_tickTime {C : Clock} {ρ : ℝ → ℝ} {κ L : ℝ} (hC : RateBounds C ρ κ L) (hκ : κ < 1)
    (c : ℝ) : C.read (tickTime C c) = c := by
  have hu : 0 < 1 - κ := by linarith
  have hsurj : Function.Surjective C.read := by
    refine C.continuous.surjective ?_ ?_
    · refine Filter.tendsto_atTop_mono' Filter.atTop ?_ (Filter.tendsto_atTop_add_const_left
        _ (C.read 0) (Filter.Tendsto.const_mul_atTop hu Filter.tendsto_id))
      filter_upwards [Filter.eventually_ge_atTop 0] with x hx
      have := (hC.read_sub_mem hx).1
      simp only [id, sub_zero] at this ⊢
      linarith
    · refine Filter.tendsto_atBot_mono' Filter.atBot ?_ (Filter.tendsto_atBot_add_const_left
        _ (C.read 0) (Filter.Tendsto.const_mul_atBot hu Filter.tendsto_id))
      filter_upwards [Filter.eventually_le_atBot 0] with x hx
      have := (hC.read_sub_mem hx).1
      simp only [id, zero_sub] at this ⊢
      linarith
  exact Function.invFun_eq (hsurj c)

/-- **A tick in every interval of length `Ptick / (1 - κ)`** (`tickTime_mem`): for a clock whose
rate is within `κ < 1` of one and a timer that ticks when the clock reads `c₀ + n Ptick`, the first
tick at or after true time `A` comes by `A + Ptick / (1 - κ)`. -/
theorem tickTime_mem {C : Clock} {ρ : ℝ → ℝ} {κ L : ℝ} (hC : RateBounds C ρ κ L) (hκ : κ < 1)
    {c₀ Ptick A : ℝ} (hPtick : 0 < Ptick) :
    A ≤ tickTime C (c₀ + ⌈(C.read A - c₀) / Ptick⌉ * Ptick)
      ∧ tickTime C (c₀ + ⌈(C.read A - c₀) / Ptick⌉ * Ptick) ≤ A + Ptick / (1 - κ) := by
  have hu : 0 < 1 - κ := by linarith
  set n := ⌈(C.read A - c₀) / Ptick⌉ with hn
  have hτ := read_tickTime hC hκ (c₀ + n * Ptick)
  have h1 : C.read A ≤ c₀ + n * Ptick := by
    have h := Int.le_ceil ((C.read A - c₀) / Ptick)
    rw [← hn, div_le_iff₀ hPtick] at h
    linarith
  have h2 : c₀ + n * Ptick < C.read A + Ptick := by
    have h := Int.ceil_lt_add_one ((C.read A - c₀) / Ptick)
    rw [← hn] at h
    have h' := mul_lt_mul_of_pos_right h hPtick
    rw [add_mul, div_mul_cancel₀ _ hPtick.ne', one_mul] at h'
    linarith
  have h3 : C.read A + Ptick ≤ C.read (A + Ptick / (1 - κ)) := by
    have hle : A ≤ A + Ptick / (1 - κ) := le_add_of_nonneg_right (div_nonneg hPtick.le hu.le)
    have h := (hC.read_sub_mem hle).1
    rw [show A + Ptick / (1 - κ) - A = Ptick / (1 - κ) by ring, mul_div_cancel₀ _ hu.ne'] at h
    linarith
  constructor
  · by_contra hlt
    have := C.strictMono (not_le.1 hlt)
    linarith
  · by_contra hlt
    have := C.strictMono (not_le.1 hlt)
    linarith

/-- The delivered ping-pong exchanges of the ticks whose readings on host `i`'s clock `C` lie in
`[lo, hi]` (`Draw.tickWindow`): tick `n` sends its ping when `C` reads `c₀ + n Ptick`, as
message `qI n` from `i` to `j`, and its pong is message `qJ n` from `j` to `i`. -/
noncomputable def Draw.tickWindow (d : Draw H R) (f : Member m) (C : Clock) (i j : H)
    (c₀ Ptick lo hi : ℝ) (qI qJ : ℤ → ℕ) : List ProbeExchange := by
  classical
  exact ((Finset.Icc ⌈(lo - c₀) / Ptick⌉ ⌊(hi - c₀) / Ptick⌋).toList.filter fun n : ℤ =>
    decide (¬ d.lost f i j (tickTime C (c₀ + n * Ptick)) (qI n)
      ∧ ¬ d.lost f j i (d.observed f i j (tickTime C (c₀ + n * Ptick)) (qI n)) (qJ n))).map
    fun n : ℤ => Draw.pingPongExchange d f i j (tickTime C (c₀ + n * Ptick)) (qI n) (qJ n)

omit [MeasurableSpace Ω] in
/-- An exchange of `Draw.tickWindow` is the ping-pong exchange of a tick whose reading lies in
`[lo, hi]`. -/
theorem Draw.mem_tickWindow {d : Draw H R} {C : Clock} {i j : H} {c₀ Ptick lo hi : ℝ}
    (hPtick : 0 < Ptick) {qI qJ : ℤ → ℕ} {x : ProbeExchange}
    (hx : x ∈ Draw.tickWindow d f C i j c₀ Ptick lo hi qI qJ) :
    ∃ n : ℤ, lo ≤ c₀ + n * Ptick ∧ c₀ + n * Ptick ≤ hi
      ∧ x = Draw.pingPongExchange d f i j (tickTime C (c₀ + n * Ptick)) (qI n) (qJ n) := by
  classical
  unfold Draw.tickWindow at hx
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hx
  have hn' := Finset.mem_Icc.1 (Finset.mem_toList.1 (List.mem_filter.1 hn).1)
  refine ⟨n, ?_, ?_, rfl⟩
  · have h := (Int.ceil_le.1 hn'.1)
    rw [div_le_iff₀ hPtick] at h
    linarith
  · have h := (Int.le_floor.1 hn'.2)
    rw [le_div_iff₀ hPtick] at h
    linarith

omit [MeasurableSpace Ω] in
/-- The exchange of a tick whose reading lies in `[lo, hi]` and whose two messages are delivered
belongs to `Draw.tickWindow`. -/
theorem Draw.pingPongExchange_mem_tickWindow {d : Draw H R} {C : Clock} {i j : H}
    {c₀ Ptick lo hi : ℝ} (hPtick : 0 < Ptick) {qI qJ : ℤ → ℕ} {n : ℤ}
    (hlo : lo ≤ c₀ + n * Ptick) (hhi : c₀ + n * Ptick ≤ hi)
    (h₁ : ¬ d.lost f i j (tickTime C (c₀ + n * Ptick)) (qI n))
    (h₂ : ¬ d.lost f j i (d.observed f i j (tickTime C (c₀ + n * Ptick)) (qI n)) (qJ n)) :
    Draw.pingPongExchange d f i j (tickTime C (c₀ + n * Ptick)) (qI n) (qJ n)
      ∈ Draw.tickWindow d f C i j c₀ Ptick lo hi qI qJ := by
  classical
  unfold Draw.tickWindow
  refine List.mem_map.2 ⟨n, List.mem_filter.2 ⟨Finset.mem_toList.2 (Finset.mem_Icc.2
    ⟨Int.ceil_le.2 ?_, Int.le_floor.2 ?_⟩), by simp [h₁, h₂]⟩, rfl⟩
  · rw [div_le_iff₀ hPtick]
    linarith
  · rw [le_div_iff₀ hPtick]
    linarith

omit [MeasurableSpace Ω] in
/-- The pings of a tick window lie in true time between `t - U / (1 - κ)` and `t - V / (1 + κ)`
when the window takes the ticks whose readings lie in `[C t - U, C t - V]`, `V ≥ 0`, on a clock
whose rate is within `κ < 1` of one. -/
theorem Draw.sendI_mem_tickWindow {d : Draw H R} {C : Clock} {ρ : ℝ → ℝ} {κ L : ℝ}
    (hC : RateBounds C ρ κ L) (hκ : κ < 1) {i j : H} {c₀ Ptick t U V : ℝ} (hPtick : 0 < Ptick)
    (hV : 0 ≤ V) {qI qJ : ℤ → ℕ} {x : ProbeExchange}
    (hx : x ∈ Draw.tickWindow d f C i j c₀ Ptick (C.read t - U) (C.read t - V) qI qJ) :
    t - U / (1 - κ) ≤ x.sendI ∧ x.sendI ≤ t - V / (1 + κ) := by
  have hu : 0 < 1 - κ := by linarith
  have hκ0 := hC.kappa_nonneg
  obtain ⟨n, hlo, hhi, rfl⟩ := Draw.mem_tickWindow hPtick hx
  set τ := tickTime C (c₀ + n * Ptick) with hτdef
  have hτ := read_tickTime hC hκ (c₀ + n * Ptick)
  have hτt : τ ≤ t := C.strictMono.le_iff_le.1 (by rw [hτ]; linarith)
  have hb := hC.read_sub_mem hτt
  show t - U / (1 - κ) ≤ τ ∧ τ ≤ t - V / (1 + κ)
  constructor
  · have h : t - τ ≤ U / (1 - κ) := by
      rw [le_div_iff₀ hu]
      nlinarith [hb.1]
    linarith
  · have h : V / (1 + κ) ≤ t - τ := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [hb.2]
    linarith

/-- **Two-window ping-pong tracking on clock-scheduled pings fails with small probability**
(`streaming_twoWindowPingPong_clockSched_fail_le`). Let host `i` ping whenever its clock `C` reads
`c₀ + n Ptick` for an integer `n`, numbering the ping and the pong of tick `n` as messages `qI n`
and `qJ n` (injective), and let the estimator at true time `t` use the delivered exchanges of the
ticks with readings in `[C t - U₁, C t - V₁]` and in `[C t - U₂, C t - V₂]` (`Draw.tickWindow`),
with `κ = exp m.clockTolerance - 1 ≤ 1/100`, `0 ≤ V₁`, `0 ≤ V₂`, and the exchange time
`Δ - Ptick / (1 - κ)` at least the least round-trip time plus `ε` and long enough for both messages
of an exchange to access the wireless channel (`hfitc`, as in
`Draw.pingPongExchange_clean_of_quiet`). Take two families of `K` slots
`(a + 2 k Δ, a + 2 k Δ + 2 Δ]`, at `a = a₁` and at `a = a₂`, under the measurability,
sub-exponential and level hypotheses of `streaming_no_quiet_window_tail_le`. Suppose the ticks of
each family's slots fall inside its window for every clock within the tolerance (`hin₁`, `hin₂`),
and the true-time images of the windows satisfy the window geometry of `twoWindowPingPong_error_le`
with `W = Wn` (`hU₁`, `hU₂`, `hsep`, `hspan`). Then the estimate is missing or outside the bound of
`Draw.twoWindowPingPong_error_le_of_quiet` with probability at most `2 quietTailOn`. -/
theorem streaming_twoWindowPingPong_clockSched_fail_le (hD : Prior m f P D)
    (hpart_meas : ∀ o p, AEMeasurable (fun ω => (D ω).part o p) P) {θ M : ℝ}
    (hsub : MemberSubExp f θ M) (hst : MemberStable f θ M)
    (hsubS : ∀ h, SubExpLaw (f.stormLaw h) θ M) (hstS : ∀ h, f.stormRate h * (M - 1) ≤ θ)
    (hsubC : SubExpLaw f.channelStormLaw θ M) (hstC : f.channelStormRate * (M - 1) ≤ θ)
    {Wd : Ω → World H R} (hW : ∀ ω, Devices m f (D ω) (Wd ω))
    (hκ : Real.exp m.clockTolerance - 1 ≤ 1 / 100) {i j : H} (hij : i ≠ j) {qI qJ : ℤ → ℕ}
    (hqI : Function.Injective qI) (hqJ : Function.Injective qJ) (c₀ : ℝ) {Ptick : ℝ}
    (hPtick : 0 < Ptick) (a₁ a₂ : ℝ) {Δ ε maxLag Wn t U₁ V₁ U₂ V₂ : ℝ} (hΔ : 0 < Δ)
    (hε : 0 ≤ ε) (hmax : 0 ≤ maxLag) (hWn : 0 < Wn) (hV₁ : 0 ≤ V₁) (hV₂ : 0 ≤ V₂)
    (hfit : ∀ ω, Draw.leastDelay (D ω) f i j + Draw.leastDelay (D ω) f j i + ε
      ≤ Δ - Ptick / (1 - (Real.exp m.clockTolerance - 1)))
    (hfitc : ∀ ω, Draw.leastDelay (D ω) f i m.sender
        ≤ Δ - Ptick / (1 - (Real.exp m.clockTolerance - 1))
      ∧ Draw.leastDelay (D ω) f i j + ε / 2 + Draw.leastDelay (D ω) f j m.sender
        ≤ Δ - Ptick / (1 - (Real.exp m.clockTolerance - 1)))
    (K n r : ℕ) {β S : ℝ} (hβ : 0 ≤ β) (hnK : n * Δ + 9 * (β + S) ≤ K * Δ)
    {redraw : Fin 6 → Bool}
    (hlev1 : ∀ c, redraw c = false → pairLevelLaw f i j c (Set.Iic (ε / 8)) = 1)
    (hin₁ : (1 + (Real.exp m.clockTolerance - 1)) * (t - (a₁ + Δ)) ≤ U₁
      ∧ V₁ + Ptick ≤ (1 - (Real.exp m.clockTolerance - 1)) * (t - (a₁ + 2 * K * Δ - Δ)))
    (hin₂ : (1 + (Real.exp m.clockTolerance - 1)) * (t - (a₂ + Δ)) ≤ U₂
      ∧ V₂ + Ptick ≤ (1 - (Real.exp m.clockTolerance - 1)) * (t - (a₂ + 2 * K * Δ - Δ)))
    (hU₁ : U₁ / (1 - (Real.exp m.clockTolerance - 1)) ≤ 2 * Wn)
    (hU₂ : U₂ / (1 - (Real.exp m.clockTolerance - 1)) ≤ Wn)
    (hsep : ∀ ω, U₂ / (1 - (Real.exp m.clockTolerance - 1))
      + pingPongSpan (Real.exp m.clockTolerance - 1) (Draw.leastDelay (D ω) f i j)
        (Draw.leastDelay (D ω) f j i) ε maxLag + Wn / 2
      ≤ V₁ / (1 + (Real.exp m.clockTolerance - 1)))
    (hspan : ∀ ω, pingPongSpan (Real.exp m.clockTolerance - 1) (Draw.leastDelay (D ω) f i j)
      (Draw.leastDelay (D ω) f j i) ε maxLag ≤ V₂ / (1 + (Real.exp m.clockTolerance - 1))) :
    P {ω | ¬ ∃ v, twoWindowPingPongEst maxLag
          ((Draw.tickWindow (D ω) f ((Wd ω).clock i) i j c₀ Ptick
            (((Wd ω).clock i).read t - U₁) (((Wd ω).clock i).read t - V₁) qI qJ).map
            (·.pingPong ((Wd ω).clock i) ((Wd ω).clock j)))
          ((Draw.tickWindow (D ω) f ((Wd ω).clock i) i j c₀ Ptick
            (((Wd ω).clock i).read t - U₂) (((Wd ω).clock i).read t - V₂) qI qJ).map
            (·.pingPong ((Wd ω).clock i) ((Wd ω).clock j))) (((Wd ω).clock i).read t) = some v
        ∧ |v - (((Wd ω).clock j).read t - ((Wd ω).clock i).read t
            - asymOffset (Draw.leastDelay (D ω) f i j) (Draw.leastDelay (D ω) f j i))|
          ≤ 3 * pingPongExcess (Real.exp m.clockTolerance - 1) (Draw.leastDelay (D ω) f i j)
              (Draw.leastDelay (D ω) f j i) ε maxLag
            + 3 * (Real.exp m.clockTolerance - 1)
              * |Draw.leastDelay (D ω) f i j - Draw.leastDelay (D ω) f j i|
            + 3 * (Real.exp m.clockTolerance * m.driftBound)
              * pingPongSpan (Real.exp m.clockTolerance - 1) (Draw.leastDelay (D ω) f i j)
                (Draw.leastDelay (D ω) f j i) ε maxLag ^ 2
            + 21 / 5 * (Real.exp m.clockTolerance * m.driftBound) * Wn ^ 2}
      ≤ 2 * quietTailOn f i j θ M β S Δ ε K n r redraw := by
  set κ := Real.exp m.clockTolerance - 1 with hκdef
  have hκ1 : κ < 1 := by linarith
  have hu : 0 < 1 - κ := by linarith
  set T := Δ - Ptick / (1 - κ) with hTdef
  rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨ω₀⟩⟩
  · have hS : ∀ S : Set Ω, P S = 0 := fun S => by rw [Set.eq_empty_of_isEmpty S, measure_empty]
    exact (hS _).trans_le zero_le
  -- `hfit` at any draw bounds the timer period, since least delays are nonnegative
  have hgap : Ptick ≤ (1 - κ) * (2 * Δ) := by
    have hF := Draw.leastDelay_nonneg (hD.shaped ω₀) i j
    have hB := Draw.leastDelay_nonneg (hD.shaped ω₀) j i
    have h1 : Ptick / (1 - κ) ≤ Δ := by linarith [hfit ω₀]
    rw [div_le_iff₀ hu] at h1
    nlinarith [mul_pos hu hΔ]
  have htail₁ := streaming_no_quiet_clockSched_tail_le hD hpart_meas hsub hst hsubS hstS hsubC hstC
    hW hκ1 hij hqI hqJ c₀ hPtick a₁ (T := T) hΔ hgap ε K n r hβ hnK hlev1
  have htail₂ := streaming_no_quiet_clockSched_tail_le hD hpart_meas hsub hst hsubS hstS hsubC hstC
    hW hκ1 hij hqI hqJ c₀ hPtick a₂ (T := T) hΔ hgap ε K n r hβ hnK hlev1
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    ((add_le_add htail₁ htail₂).trans_eq (two_mul _).symm))
  intro ω hω
  by_contra hno
  rw [Set.mem_union, not_or] at hno
  obtain ⟨hn₁, hn₂⟩ := hno
  have hd := hD.shaped ω
  have hC := Draw.hostRateBounds (hW ω) hd i
  have hκ0 := hC.kappa_nonneg
  have hread : ∀ A, clockReadingOf f i ((D ω).offset i, (D ω).logRate i, (D ω).wander i) A
      = ((Wd ω).clock i).read A := fun A => by rw [clockReadingOf_eq hd i A, (hW ω).clock i A]
  -- a quiet slot of each family gives a quiet exchange in its window
  have hwin : ∀ (a U V : ℝ), (1 + κ) * (t - (a + Δ)) ≤ U
      → V + Ptick ≤ (1 - κ) * (t - (a + 2 * K * Δ - Δ)) → 0 ≤ V →
      (∃ k : Fin K, ∀ s, a + 2 * k * Δ + Δ ≤ s → s + T ≤ a + 2 * k * Δ + 2 * Δ →
        Draw.QuietExchange (D ω) i j s T ε
          (qI (tickAfter f i c₀ Ptick (a + 2 * k * Δ + Δ)
            ((D ω).offset i, (D ω).logRate i, (D ω).wander i)))
          (qJ (tickAfter f i c₀ Ptick (a + 2 * k * Δ + Δ)
            ((D ω).offset i, (D ω).logRate i, (D ω).wander i)))) →
      ∃ s q q', Draw.pingPongExchange (D ω) f i j s q q'
          ∈ Draw.tickWindow (D ω) f ((Wd ω).clock i) i j c₀ Ptick
            (((Wd ω).clock i).read t - U) (((Wd ω).clock i).read t - V) qI qJ
        ∧ Draw.QuietExchange (D ω) i j s T ε q q' := by
    rintro a U V hU hV hV0 ⟨k, hk⟩
    set A := a + 2 * k * Δ + Δ with hA
    set nk := ⌈(((Wd ω).clock i).read A - c₀) / Ptick⌉ with hnk
    have htick : tickAfter f i c₀ Ptick A ((D ω).offset i, (D ω).logRate i, (D ω).wander i)
        = nk := by
      simp only [tickAfter, hread, hnk]
    obtain ⟨hτ₁, hτ₂⟩ := tickTime_mem (c₀ := c₀) hC hκ1 (A := A) hPtick
    rw [← hnk] at hτ₁ hτ₂
    set τ := tickTime ((Wd ω).clock i) (c₀ + nk * Ptick) with hτdef
    have hτr := read_tickTime hC hκ1 (c₀ + nk * Ptick)
    have hquiet : Draw.QuietExchange (D ω) i j τ T ε (qI nk) (qJ nk) := by
      have h := hk τ hτ₁ (by rw [hTdef]; linarith)
      rwa [htick] at h
    obtain ⟨hl₁, hl₂, -, -, -⟩ := Draw.pingPongExchange_clean_of_quiet hd hε (hfit ω) (hfitc ω)
      hquiet
    have hkK : (k : ℝ) + 1 ≤ K := by exact_mod_cast k.isLt
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have hAt : A ≤ t := by
      have h1 : 0 < (1 - κ) * (t - (a + 2 * K * Δ - Δ)) := by linarith
      have h2 : 0 < t - (a + 2 * K * Δ - Δ) := by
        by_contra hc
        push Not at hc
        nlinarith
      have : A ≤ a + 2 * K * Δ - Δ := by
        simp only [hA]
        nlinarith
      linarith
    have hb := hC.read_sub_mem hAt
    have hmonoτ : ((Wd ω).clock i).read A ≤ ((Wd ω).clock i).read τ :=
      ((Wd ω).clock i).strictMono.monotone hτ₁
    have hceil : c₀ + nk * Ptick < ((Wd ω).clock i).read A + Ptick := by
      have h := Int.ceil_lt_add_one ((((Wd ω).clock i).read A - c₀) / Ptick)
      rw [← hnk] at h
      have h' := mul_lt_mul_of_pos_right h hPtick
      rw [add_mul, div_mul_cancel₀ _ hPtick.ne', one_mul] at h'
      linarith
    refine ⟨τ, qI nk, qJ nk, Draw.pingPongExchange_mem_tickWindow hPtick ?_ ?_ hl₁ hl₂,
      hquiet⟩
    · have hA1 : a + Δ ≤ A := by
        simp only [hA]
        nlinarith
      have h1 : (1 + κ) * (t - A) ≤ (1 + κ) * (t - (a + Δ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      rw [← hτr]
      linarith [hb.2]
    · have hA2 : A ≤ a + 2 * K * Δ - Δ := by
        simp only [hA]
        nlinarith
      have h1 : (1 - κ) * (t - (a + 2 * K * Δ - Δ)) ≤ (1 - κ) * (t - A) :=
        mul_le_mul_of_nonneg_left (by linarith) hu.le
      linarith [hb.1]
  have hq₁ := hwin a₁ U₁ V₁ hin₁.1 hin₁.2 hV₁ (by
    by_contra h
    exact hn₁ fun k hk => h ⟨k, hk⟩)
  have hq₂ := hwin a₂ U₂ V₂ hin₂.1 hin₂.2 hV₂ (by
    by_contra h
    exact hn₂ fun k hk => h ⟨k, hk⟩)
  apply hω
  refine Draw.twoWindowPingPong_error_le_of_quiet (hW ω) hd hκ hε hmax (hfit ω) (hfitc ω) ?_ hq₁
    hq₂ hWn ?_ ?_ ?_
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨n', -, -, rfl⟩ := Draw.mem_tickWindow hPtick hx
      exact ⟨_, _, _, rfl⟩
    · obtain ⟨n', -, -, rfl⟩ := Draw.mem_tickWindow hPtick hx
      exact ⟨_, _, _, rfl⟩
  · intro x hx
    have h := Draw.sendI_mem_tickWindow hC hκ1 hPtick hV₁ hx
    linarith [h.1]
  · intro x hx y hy
    have hx' := Draw.sendI_mem_tickWindow hC hκ1 hPtick hV₁ hx
    have hy' := Draw.sendI_mem_tickWindow hC hκ1 hPtick hV₂ hy
    linarith [hsep ω, hx'.2, hy'.1]
  · intro y hy
    have hy' := Draw.sendI_mem_tickWindow hC hκ1 hPtick hV₂ hy
    exact ⟨by linarith [hy'.1], by linarith [hy'.2, hspan ω]⟩

end ClockSchedule

/-! ## A pause-gated median filter of device timestamps -/

section PauseGate

variable {α : Type*} [Field α] [LinearOrder α]

/-- The least value of `r` over the blocks `j ∈ [b - Wenv, b]` (`slidingMinEnv`). -/
def slidingMinEnv (Wenv : ℕ) (r : ℕ → α) (b : ℕ) : α :=
  (Finset.Icc (b - Wenv) b).inf' ⟨b, Finset.mem_Icc.2 ⟨Nat.sub_le b Wenv, le_rfl⟩⟩ r

/-- **The sliding-envelope pause gate** (`pauseGateAccepts`): block `b` is accepted when the
residual `tcb b - b D` of its handing time `tcb b` exceeds the least such residual over the
blocks `[b - Wenv, b]` by at most `τ`. -/
def pauseGateAccepts (Wenv : ℕ) (τ D : α) (tcb : ℕ → α) (b : ℕ) : Bool :=
  decide (tcb b - b * D - slidingMinEnv Wenv (fun j => tcb j - j * D) b ≤ τ)

/-- **The pause-gated median estimator** (`pauseGatedMedianEst`): the median of the report
residuals `rep b - b Drep` over the blocks of a window that the pause gate accepts. -/
def pauseGatedMedianEst (Wenv : ℕ) (τ D Drep : α) (tcb rep : ℕ → α) (blocks : List ℕ) : α :=
  medianResidualEst ((blocks.filter (pauseGateAccepts Wenv τ D tcb)).map fun b => rep b - b * Drep)

end PauseGate

section PauseGateBounds

/-- The bound on the host pause backlog of an accepted block (`pauseGateBacklogBound`):
`δf + (τ + Wenv max 0 (D - (1 - κ) Dlo)) / (1 - κ)`. -/
noncomputable def pauseGateBacklogBound (κ τ D Dlo δf : ℝ) (Wenv : ℕ) : ℝ :=
  δf + (τ + Wenv * max 0 (D - (1 - κ) * Dlo)) / (1 - κ)

/-- **The pause gate bounds the backlog** (`backlog_le_of_pauseGate`). Let host clock `C` have rate
within `κ < 1` of one, let block `b` be handed at
`cb b = fifoMax (fun b' => trueEnd b' + jit b') b + backlog b` with nonnegative device jitters and
backlogs, and let the blocks end at least `Dlo ≥ 0` apart in true time. If the pause gate accepts
block `b` on the handing times `C (cb b)`, and some block `j ∈ [b - Wenv, b]` has no backlog and
a handing delay `fifoMax (…) j - trueEnd j` of at most `δf`, then the backlog of block `b` is at
most `pauseGateBacklogBound κ τ D Dlo δf Wenv`, whatever happened in between. -/
theorem backlog_le_of_pauseGate {C : Clock} {ρ : ℝ → ℝ} {κ L : ℝ} (hC : RateBounds C ρ κ L)
    (hκ : κ < 1) {Wenv : ℕ} {τ D Dlo δf : ℝ} {trueEnd jit backlog : ℕ → ℝ}
    (hjit : ∀ b, 0 ≤ jit b) (hDlo : 0 ≤ Dlo)
    (hend : ∀ j b : ℕ, j ≤ b → ((b : ℝ) - j) * Dlo ≤ trueEnd b - trueEnd j) {b j : ℕ}
    (hjb : b - Wenv ≤ j) (hjb' : j ≤ b) (hj0 : backlog j = 0)
    (hjf : fifoMax (fun b' => trueEnd b' + jit b') j ≤ trueEnd j + δf)
    (hacc : pauseGateAccepts Wenv τ D
      (fun b => C.read (fifoMax (fun b' => trueEnd b' + jit b') b + backlog b)) b = true) :
    backlog b ≤ pauseGateBacklogBound κ τ D Dlo δf Wenv := by
  have hκ0 := hC.kappa_nonneg
  have hu : 0 < 1 - κ := by linarith
  set cb : ℕ → ℝ := fun x => fifoMax (fun b' => trueEnd b' + jit b') x + backlog x with hcb
  have hacc' : C.read (cb b) - b * D
      - slidingMinEnv Wenv (fun x => C.read (cb x) - x * D) b ≤ τ := by
    simpa [pauseGateAccepts] using hacc
  have hmin : slidingMinEnv Wenv (fun x => C.read (cb x) - x * D) b ≤ C.read (cb j) - j * D :=
    Finset.inf'_le _ (Finset.mem_Icc.2 ⟨hjb, hjb'⟩)
  have hself : slidingMinEnv Wenv (fun x => C.read (cb x) - x * D) b ≤ C.read (cb b) - b * D :=
    Finset.inf'_le _ (Finset.mem_Icc.2 ⟨Nat.sub_le b Wenv, le_rfl⟩)
  have hτ : 0 ≤ τ := by linarith
  have hgate : C.read (cb b) - C.read (cb j) - ((b : ℝ) - j) * D ≤ τ := by
    have : C.read (cb b) - b * D - (C.read (cb j) - j * D) ≤ τ := by linarith
    linarith
  have hcbb : trueEnd b + backlog b ≤ cb b := by
    have := le_fifoMax (fun b' => trueEnd b' + jit b') b
    simp only [hcb]
    linarith [hjit b]
  have hcbj : cb j ≤ trueEnd j + δf := by
    simp only [hcb, hj0, add_zero]
    exact hjf
  have hbj : ((b : ℝ) - j) ≤ Wenv := by
    have : b ≤ j + Wenv := by omega
    have : (b : ℝ) ≤ j + Wenv := by exact_mod_cast this
    linarith
  have hbj0 : 0 ≤ (b : ℝ) - j := by
    have : (j : ℝ) ≤ b := by exact_mod_cast hjb'
    linarith
  have hEnd := hend j b hjb'
  have hmax : ((b : ℝ) - j) * (D - (1 - κ) * Dlo) ≤ Wenv * max 0 (D - (1 - κ) * Dlo) :=
    calc ((b : ℝ) - j) * (D - (1 - κ) * Dlo) ≤ ((b : ℝ) - j) * max 0 (D - (1 - κ) * Dlo) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) hbj0
      _ ≤ Wenv * max 0 (D - (1 - κ) * Dlo) :=
          mul_le_mul_of_nonneg_right hbj (le_max_left _ _)
  unfold pauseGateBacklogBound
  rcases le_or_gt (cb j) (cb b) with hle | hlt
  · have hread := (hC.read_sub_mem hle).1
    have h1 : (1 - κ) * (backlog b - δf) + (1 - κ) * (((b : ℝ) - j) * Dlo)
        ≤ (1 - κ) * (cb b - cb j) := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith) hu.le
    have h2 : (1 - κ) * (backlog b - δf) ≤ τ + Wenv * max 0 (D - (1 - κ) * Dlo) := by
      nlinarith
    have h3 : backlog b - δf ≤ (τ + Wenv * max 0 (D - (1 - κ) * Dlo)) / (1 - κ) := by
      rw [le_div_iff₀ hu]
      linarith
    linarith
  · have hnn : 0 ≤ (τ + Wenv * max 0 (D - (1 - κ) * Dlo)) / (1 - κ) :=
      div_nonneg (add_nonneg hτ (mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _))) hu.le
    have : trueEnd j ≤ trueEnd b := by nlinarith
    linarith

/-- **The pause-gated median survives host pauses** (`slidingPauseGateMedian_error_le`). Let the
blocks be handed as in `backlog_le_of_pauseGate`, and let each report be
`rep b = C (trueTime b) + g b + qn b + o b + bias * backlog b`: a Gaussian error `g b`, a
quantisation error `qn b`, a sparse outlier `o b`, and a bias `bias ≥ 0` per second of host
pause backlog. Suppose every block of the window that the gate accepts has a block without
backlog and with handing delay at most `δf` among its `Wenv` predecessors, every accepted block
without outlier has `|C (trueTime b) - b Drep - c| ≤ drift`, `|g b| ≤ G` and `|qn b| ≤ Q / 2`, and
fewer than half of the accepted blocks carry an outlier. Then the pause-gated median is within
`drift + G + Q / 2 + bias * pauseGateBacklogBound κ τ D Dlo δf Wenv` of `c`, however many
consecutive blocks a long host pause delays. -/
theorem slidingPauseGateMedian_error_le {C : Clock} {ρ : ℝ → ℝ} {κ L : ℝ}
    (hC : RateBounds C ρ κ L) (hκ : κ < 1) {Wenv : ℕ} {τ D Drep Dlo δf bias G Q drift c : ℝ}
    {trueEnd trueTime jit backlog g qn o : ℕ → ℝ} (hjit : ∀ b, 0 ≤ jit b)
    (hback : ∀ b, 0 ≤ backlog b) (hbias : 0 ≤ bias) (hDlo : 0 ≤ Dlo)
    (hend : ∀ j b : ℕ, j ≤ b → ((b : ℝ) - j) * Dlo ≤ trueEnd b - trueEnd j) {blocks : List ℕ}
    (hwit : ∀ b ∈ blocks, pauseGateAccepts Wenv τ D
        (fun b => C.read (fifoMax (fun b' => trueEnd b' + jit b') b + backlog b)) b = true →
      ∃ j, b - Wenv ≤ j ∧ j ≤ b ∧ backlog j = 0
        ∧ fifoMax (fun b' => trueEnd b' + jit b') j ≤ trueEnd j + δf)
    (hclean : ∀ b ∈ blocks, pauseGateAccepts Wenv τ D
        (fun b => C.read (fifoMax (fun b' => trueEnd b' + jit b') b + backlog b)) b = true →
      o b = 0 → |C.read (trueTime b) - b * Drep - c| ≤ drift ∧ |g b| ≤ G ∧ |qn b| ≤ Q / 2)
    (hfew : 2 * (blocks.filter (pauseGateAccepts Wenv τ D
        (fun b => C.read (fifoMax (fun b' => trueEnd b' + jit b') b + backlog b)))).countP
          (fun b => decide (o b ≠ 0))
      < (blocks.filter (pauseGateAccepts Wenv τ D
        (fun b => C.read (fifoMax (fun b' => trueEnd b' + jit b') b + backlog b)))).length) :
    |pauseGatedMedianEst Wenv τ D Drep
        (fun b => C.read (fifoMax (fun b' => trueEnd b' + jit b') b + backlog b))
        (fun b => C.read (trueTime b) + g b + qn b + o b + bias * backlog b) blocks - c|
      ≤ drift + G + Q / 2 + bias * pauseGateBacklogBound κ τ D Dlo δf Wenv := by
  classical
  set tcb : ℕ → ℝ := fun b => C.read (fifoMax (fun b' => trueEnd b' + jit b') b + backlog b)
    with htcb
  set B := pauseGateBacklogBound κ τ D Dlo δf Wenv with hB
  set acc := blocks.filter (pauseGateAccepts Wenv τ D tcb) with hacc
  set res : ℕ → ℝ := fun b => C.read (trueTime b) + g b + qn b + o b + bias * backlog b - b * Drep
    with hres
  set c' := c + bias * B / 2 with hc'
  set δ' := drift + G + Q / 2 + bias * B / 2 with hδ'
  -- every accepted block without outlier lies within `δ'` of `c'`
  have hin : ∀ b ∈ acc, o b = 0 → |res b - c'| ≤ δ' := by
    intro b hb ho
    obtain ⟨hbl, hacc_b⟩ := List.mem_filter.1 hb
    obtain ⟨j, hj₁, hj₂, hj₀, hjf⟩ := hwit b hbl hacc_b
    have hbB : backlog b ≤ B :=
      backlog_le_of_pauseGate hC hκ hjit hDlo hend hj₁ hj₂ hj₀ hjf hacc_b
    obtain ⟨h1, h2, h3⟩ := hclean b hbl hacc_b ho
    have hb0 := hback b
    have hbias1 : bias * backlog b ≤ bias * B := mul_le_mul_of_nonneg_left hbB hbias
    have hbias0 : 0 ≤ bias * backlog b := mul_nonneg hbias hb0
    have e : res b - c' = (C.read (trueTime b) - b * Drep - c) + g b + qn b
        + (bias * backlog b - bias * B / 2) := by
      simp only [hres, ho]
      ring
    rw [e]
    have ha := abs_le.1 h1
    have hb' := abs_le.1 h2
    have hc := abs_le.1 h3
    rw [abs_le, hδ']
    constructor <;> linarith
  have hmed : |medianResidualEst (acc.map res) - c'| ≤ δ' := by
    apply medianResidualEst_error_le
    rw [List.countP_map, List.length_map]
    refine lt_of_le_of_lt ?_ hfew
    gcongr
    refine List.countP_mono_left fun b hb hfar => ?_
    simp only [Function.comp_apply, decide_eq_true_eq] at hfar ⊢
    intro ho
    exact absurd (hin b hb ho) (not_le.2 hfar)
  have hlen : 0 < acc.length := lt_of_le_of_lt (Nat.zero_le _) hfew
  obtain ⟨b₀, hb₀⟩ := List.exists_mem_of_length_pos hlen
  have hB0 : 0 ≤ B := by
    obtain ⟨hbl, hacc_b⟩ := List.mem_filter.1 hb₀
    obtain ⟨j, hj₁, hj₂, hj₀, hjf⟩ := hwit b₀ hbl hacc_b
    exact (hback b₀).trans
      (backlog_le_of_pauseGate hC hκ hjit hDlo hend hj₁ hj₂ hj₀ hjf hacc_b)
  have hbB : 0 ≤ bias * B / 2 := by positivity
  show |medianResidualEst (acc.map res) - c| ≤ _
  calc |medianResidualEst (acc.map res) - c|
      = |(medianResidualEst (acc.map res) - c') + bias * B / 2| := by
        congr 1
        ring
    _ ≤ |medianResidualEst (acc.map res) - c'| + |bias * B / 2| := abs_add_le _ _
    _ ≤ δ' + bias * B / 2 := by
        rw [abs_of_nonneg hbB]
        linarith
    _ = drift + G + Q / 2 + bias * B := by ring

/-- **The pause-gated median fails rarely** (`measure_slidingPauseGateMedian_fail_le`). Let the
host clock, the block times, the device jitters, the backlogs and the report errors of
`slidingPauseGateMedian_error_le` depend on the outcome of a probability space, take the window
of the `M` blocks `blocks k`, and let the outliers of these blocks be independent events, each of
probability at most `p`. Then the pause-gated median over the window misses `c` by more than the
bound of `slidingPauseGateMedian_error_le` with probability at most the probability that an
accepted block has no clean predecessor within `Wenv` blocks, or an accepted block without
outlier lies outside the error band, or fewer than `2 h` blocks are accepted, plus
`C(M, h) p ^ h` for `h` or more of the window's blocks carrying outliers. -/
theorem measure_slidingPauseGateMedian_fail_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {C : Ω → Clock} {ρ : Ω → ℝ → ℝ} {κ L : ℝ} (hC : ∀ ω, RateBounds (C ω) (ρ ω) κ L)
    (hκ : κ < 1) {Wenv : ℕ} {τ D Drep Dlo δf bias G Q drift : ℝ} {c : Ω → ℝ}
    {trueEnd trueTime jit backlog g qn o : Ω → ℕ → ℝ} (hjit : ∀ ω b, 0 ≤ jit ω b)
    (hback : ∀ ω b, 0 ≤ backlog ω b) (hbias : 0 ≤ bias) (hDlo : 0 ≤ Dlo)
    (hend : ∀ ω (j b : ℕ), j ≤ b → ((b : ℝ) - j) * Dlo ≤ trueEnd ω b - trueEnd ω j)
    {M : ℕ} (blocks : Fin M → ℕ) (h : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hout : iIndepSet (fun k => {ω | o ω (blocks k) ≠ 0}) P)
    (hpk : ∀ k, P {ω | o ω (blocks k) ≠ 0} ≤ ENNReal.ofReal p) :
    P {ω | drift + G + Q / 2 + bias * pauseGateBacklogBound κ τ D Dlo δf Wenv
        < |pauseGatedMedianEst Wenv τ D Drep
            (fun b => (C ω).read (fifoMax (fun b' => trueEnd ω b' + jit ω b') b + backlog ω b))
            (fun b => (C ω).read (trueTime ω b) + g ω b + qn ω b + o ω b + bias * backlog ω b)
            (List.ofFn blocks) - c ω|}
      ≤ P {ω | ¬ ((∀ b ∈ List.ofFn blocks, pauseGateAccepts Wenv τ D (fun b => (C ω).read
              (fifoMax (fun b' => trueEnd ω b' + jit ω b') b + backlog ω b)) b = true →
            ∃ j, b - Wenv ≤ j ∧ j ≤ b ∧ backlog ω j = 0
              ∧ fifoMax (fun b' => trueEnd ω b' + jit ω b') j ≤ trueEnd ω j + δf)
          ∧ (∀ b ∈ List.ofFn blocks, pauseGateAccepts Wenv τ D (fun b => (C ω).read
              (fifoMax (fun b' => trueEnd ω b' + jit ω b') b + backlog ω b)) b = true →
            o ω b = 0 → |(C ω).read (trueTime ω b) - b * Drep - c ω| ≤ drift
              ∧ |g ω b| ≤ G ∧ |qn ω b| ≤ Q / 2)
          ∧ 2 * h ≤ ((List.ofFn blocks).filter (pauseGateAccepts Wenv τ D (fun b => (C ω).read
              (fifoMax (fun b' => trueEnd ω b' + jit ω b') b + backlog ω b)))).length)}
        + ENNReal.ofReal (M.choose h * p ^ h) := by
  classical
  set out : Fin M → Set Ω := fun k => {ω | o ω (blocks k) ≠ 0} with hout_def
  refine (measure_mono (t := {ω | ¬ ((∀ b ∈ List.ofFn blocks, pauseGateAccepts Wenv τ D
      (fun b => (C ω).read (fifoMax (fun b' => trueEnd ω b' + jit ω b') b + backlog ω b)) b
        = true → ∃ j, b - Wenv ≤ j ∧ j ≤ b ∧ backlog ω j = 0
          ∧ fifoMax (fun b' => trueEnd ω b' + jit ω b') j ≤ trueEnd ω j + δf)
      ∧ (∀ b ∈ List.ofFn blocks, pauseGateAccepts Wenv τ D (fun b => (C ω).read
          (fifoMax (fun b' => trueEnd ω b' + jit ω b') b + backlog ω b)) b = true →
        o ω b = 0 → |(C ω).read (trueTime ω b) - b * Drep - c ω| ≤ drift
          ∧ |g ω b| ≤ G ∧ |qn ω b| ≤ Q / 2)
      ∧ 2 * h ≤ ((List.ofFn blocks).filter (pauseGateAccepts Wenv τ D (fun b => (C ω).read
          (fifoMax (fun b' => trueEnd ω b' + jit ω b') b + backlog ω b)))).length)}
      ∪ ⋃ T ∈ Finset.powersetCard h (Finset.univ : Finset (Fin M)), ⋂ k ∈ T, out k)
      fun ω hω => ?_).trans ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
  · by_cases hbad : ¬ ((∀ b ∈ List.ofFn blocks, pauseGateAccepts Wenv τ D (fun b => (C ω).read
          (fifoMax (fun b' => trueEnd ω b' + jit ω b') b + backlog ω b)) b = true →
        ∃ j, b - Wenv ≤ j ∧ j ≤ b ∧ backlog ω j = 0
          ∧ fifoMax (fun b' => trueEnd ω b' + jit ω b') j ≤ trueEnd ω j + δf)
      ∧ (∀ b ∈ List.ofFn blocks, pauseGateAccepts Wenv τ D (fun b => (C ω).read
          (fifoMax (fun b' => trueEnd ω b' + jit ω b') b + backlog ω b)) b = true →
        o ω b = 0 → |(C ω).read (trueTime ω b) - b * Drep - c ω| ≤ drift
          ∧ |g ω b| ≤ G ∧ |qn ω b| ≤ Q / 2)
      ∧ 2 * h ≤ ((List.ofFn blocks).filter (pauseGateAccepts Wenv τ D (fun b => (C ω).read
          (fifoMax (fun b' => trueEnd ω b' + jit ω b') b + backlog ω b)))).length)
    · exact Or.inl hbad
    right
    obtain ⟨hw, hcl, hacc⟩ := not_not.1 hbad
    have hcard : h ≤ (Finset.univ.filter fun k => ω ∈ out k).card := by
      by_contra hlt
      have hlt' := not_le.1 hlt
      refine (not_lt.2 (slidingPauseGateMedian_error_le (hC ω) hκ (hjit ω) (hback ω) hbias hDlo
        (hend ω) hw hcl ?_)) hω
      have hsub := ((List.ofFn blocks).filter_sublist (p := pauseGateAccepts Wenv τ D
        (fun b => (C ω).read (fifoMax (fun b' => trueEnd ω b' + jit ω b') b
          + backlog ω b)))).countP_le (p := fun b => decide (o ω b ≠ 0))
      rw [List.countP_ofFn] at hsub
      have e : (Finset.univ.filter fun k => decide (o ω (blocks k) ≠ 0) = true)
          = Finset.univ.filter fun k => ω ∈ out k := by
        ext k
        simp [hout_def]
      rw [e] at hsub
      omega
    obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hcard
    simp only [Set.mem_iUnion, Set.mem_iInter]
    refine ⟨T, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hTcard⟩, fun k hk => ?_⟩
    simpa using hTS hk
  · calc P (⋃ T ∈ Finset.powersetCard h (Finset.univ : Finset (Fin M)), ⋂ k ∈ T, out k)
        ≤ ∑ T ∈ Finset.powersetCard h (Finset.univ : Finset (Fin M)), P (⋂ k ∈ T, out k) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _T ∈ Finset.powersetCard h (Finset.univ : Finset (Fin M)), ENNReal.ofReal (p ^ h) := by
          refine Finset.sum_le_sum fun T hT => ?_
          rw [hout.meas_biInter T, ← (Finset.mem_powersetCard.1 hT).2, ENNReal.ofReal_pow hp]
          exact Finset.prod_le_pow_card _ _ _ fun k _ => hpk k
      _ = ENNReal.ofReal (M.choose h * p ^ h) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]

end PauseGateBounds

end Unisono.Solutions.Optimal.V2
