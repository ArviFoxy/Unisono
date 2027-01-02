# unisono

Unisono streams uncompressed PCM audio over UDP from one sender to multiple
speakers. Each receiver has its own clock. The goal is to play the same sample
at the same time while keeping delay, tracking error, changes of speed and missed samples low.

The repository contains a **Rust audio system** and a **Lean research
controller**. The Rust system runs today with virtual devices and optional
Linux audio backends. The research controller runs in Lean. Porting it to
Rust and proving a tight end-to-end optimality gap are open work.

## Control and estimation

The fundamental tradeoff is that **latency buys resilience, synchronization
constrains how that resilience is distributed, and roughness constrains how
quickly it can be adjusted.**

**Control** chooses when each speaker plays and how to adjust playback
speed. A larger buffer gives late packets more time to arrive, reducing
the risk of missed samples. Slowing one speaker to
build up its buffer can put it out of sync. Slowing all speakers together
adds delay for everyone and can move playback away from the target
latency. Roughness penalizes how rapidly playback speed changes.

Each output sample without the stream costs one miss, including at
startup. Ten such samples cost ten misses however they are grouped.
A jump adds any extra skipped or repeated frames.

**Estimation** gives the controller the information it needs to make
those tradeoffs. Each host uses local timestamps and received messages
to estimate clock offset and drift, when the audio device will play a
sample, and the likelihood that a packet will arrive in time.

The [sender](lean/Unisono/Solutions/Adaptive/UnifiedAlgKernel.lean)
tracks the smallest forward delay, return delay and round trip in
each half of a sliding history. On every valid reply it combines
the current and previous fresh halves. It keeps the timestamp of
each directional minimum, which may come from a different reply.
The third half helps estimate clock drift. This takes constant work
and storage per peer. The [coverage proof](docs/theorems.md#which-probes-can-affect-a-timely-header)
shows why a fast reply still counts if the window rotates before
the next audio header.

### Admissible weight ratios (initial proposal)

**Target region.** Aim to cover the full range of reasonable listening
preferences, with uninterrupted playback as the priority. The inequalities
below are a first proposal. Revise them, or even the shape of the region,
when the listening tradeoffs warrant it. A difficult proof is no reason
to exclude a reasonable preference.

**Proved coverage.** For each guarantee, record where the proof applies.
A useful result on a smaller region is progress. Keep the rest of the
target visible as open work. If different control rules work best in
different regions, one controller can select a rule using the known
weights and deployment. To combine guarantees, specify the choice on
overlaps and boundaries and prove the same claim for every selected
rule under the full world prior. Coverage is then the union of those
regions. Track each component guarantee separately from the end-to-end gap.

**Use gaps to revisit both sides.** A reasonable preference that falls
outside proved coverage can motivate a better controller or a tighter
proof. Conversely, a proof boundary can expose a tradeoff we overlooked.
Check what playback would sound like on either side. If that changes
our understanding of the preferences, record why the target changed
and reassess coverage against it.

The [five objective weights](lean/Unisono/Spec/Objectives.lean) remain
symbolic. The simulator also accepts weights outside the target.

Multiplying all five prices by the same positive factor preserves the
ranking of playbacks. At nominal sample rate `f`, take nonnegative
weights `c` with `M = f × c.missed > 0`. Use the cost of one second
of missed audio at that rate as the unit. This leaves four ratios.

| Ratio | Definition | Listening tradeoff |
|---|---|---|
| L | `c.latency × ℓ / M` | Cost of `ℓ` seconds of extra mean delay |
| T | `c.tracking × e² / M` | Cost of `e` seconds RMS error relative to the target latency |
| S | `c.sync × s² / M` | Cost of `s` seconds RMS spread of playback times across speakers |
| W | `c.roughness × a² / M` | Cost of an RMS playback speed derivative of `a` per second |

The positive reference magnitudes `ℓ, e, s, a` are preference parameters.
The [example profiles](#which-playback-tradeoffs-does-the-sweep-test)
do not determine them. At full coverage, tracking includes both the
group’s error relative to the target and the spread across speakers.
For two speakers, `s` is half their RMS separation.

Count each silent output sample once. There is no fee for stopping or
restarting. Ten silent slots in a row and ten isolated silent slots
have the [same miss cost](docs/theorems.md#pricing-muted-outputs).
Skipping additional source frames at resumption or replaying frames
can add misses. The timing and roughness costs depend on how playback
actually changes.

If `g > 0` seconds of audio are missing in an interval of `H` seconds,
the silent slots cost `g / H` relative to continuous silence at the
nominal rate. Use two interval lengths to set a lower and an upper
reference fraction. Only total missing time enters these fractions.

```text
p_low  = g / H_long
p_high = g / H_short

p_low ≤ L + T
max(p_low, L) ≤ S
max(p_low, L) ≤ W
L + T + S + W ≤ p_high
```

Together the four reference costs cannot exceed the cost of losing
a fraction `p_high` of the audio. At the chosen magnitudes, desynchronization
and rapid speed changes each cost at least as much as extra delay.
Each of `S`, `W` and `L + T` also costs at least as much as losing a
fraction `p_low`. Low-latency playback can set `T = 0`, lip-sync playback
can set `L = 0`, and a mix can price both.

For fixed references the inequalities are linear in the four weight
ratios. They define a **projective polytope**. The [Lean definition
and feasibility proof](lean/Unisono/Bellman/Preferences.lean) use
`0 < g < H_short` and `3 × H_short ≤ H_long`. The factor three comes
from the lower bounds on `L + T`, `S` and `W`. Strict inequality leaves
room for a four-dimensional interior. Every split between latency
and tracking is feasible, including either endpoint. The intervals
describe tradeoffs. They imply no acceptable miss rate or guarantee
of good playback. Proved coverage of the target remains open.

## Run the Rust system

Build the command-line program with `cargo build --release -p unisono`.
For a loopback test, start the receiver in one terminal and the sender in
another.

```sh
target/release/unisono receive --listen 127.0.0.1:5000
```

```sh
target/release/unisono send --to 127.0.0.1:5000
```

The default virtual devices generate and consume a test signal without
audio hardware. Repeat `--to` for multiple receivers. For hardware, build
with `--features pipewire` or `--features alsa` and see `send --help` and
`receive --help`. Other entry points include the [C API](crates/unisono-c/include/unisono.h)
and Prometheus metrics via `--metrics`.

The runtime uses timestamp exchanges, optional peer links, clock filtering,
receiver reports, and a shared latency schedule. Receivers request missing
frames and conceal gaps that survive retransmission. See the [wire
protocol](docs/protocol.md), [real-time path](docs/realtime.md), and
[component design notes](docs/model.md).

## Evaluate the research controller

[UnifiedWorld](lean/Unisono/Spec/Models/UnifiedWorld.lean) is the single
probability model for end-to-end research. A deployment specifies the
hosts, speakers, device timing, rate, and bandwidth budgets. The prior
supplies hidden clocks, link and device disturbances, loss, outages, shared
contention, and switches in physical conditions. Hosts act on local events
and received messages. They cannot read the hidden parameters.

[WorldPrior](lean/Unisono/Spec/Models/WorldPrior.lean) specifies the
population distributions. **There is no default population.** No measurements
were used to fit the original inputs. Gaussian processes and random events
describe variation over time. A hyperprior supplies the distributions of
their amplitudes, correlation times and rates. For example, a target switch
draws a new latency `exp(log(target.median) + target.logSd × Z)` with an
independent standard normal `Z`. It stays constant until the next switch.
The time between switches is exponential conditional on the application's
own random switching rate.

Hosts, directed links and the shared channel have independent switching
clocks. Their rates and the correlation times of the Gaussian processes
have [separate population laws](docs/unified-world-audit.md). A switch
redraws the affected disturbance parameters conditional on persistent
scores. A link can change its jitter scale while keeping its propagation
floor. Queued work, clocks and audio timelines continue. Controller
forecasts use the supplied population law and local observations. They
cannot read the simulated environment's realized draws.

Lean proves [well-posedness](docs/theorems.md#world-and-cost) for any
supported population and finite deployment. All eight episode processes
have finite backlog almost surely, and each can be active at time zero
with positive probability. The controller's admissibility, the cost of
silence, the [device timestamp bound](docs/theorems.md#timestamps-on-played-frames)
and the [clock correction bound](docs/theorems.md#clock-correction-on-played-frames)
also accept the supplied law. So do the Bellman comparison and the
[physical arrival bound](docs/theorems.md#how-the-comparisons-fit-together).
The [remote outage bound](docs/theorems.md#blocked-remote-windows)
uses the same switched link law. The [clock-asymmetry comparison](docs/theorems.md#clock-shift-information)
and [service comparison](docs/theorems.md#packet-risk-at-release) accept
the same law. The latter accounts for successful retries and exhaustion
for any configured retry limit. The [delay and jitter bounds](docs/theorems.md#delay-and-jitter-in-a-probe-window)
also distinguish smooth propagation changes from sudden route changes.
The long-run service charge still needs a tight numerical bound.

The [native evaluator](lean/UnifiedEval.lean) runs the adaptive coded
controller on a three-host, two-speaker example. A packet or callback
between mesh points sees a [conditional Gaussian draw](docs/unified-world-audit.md#gaussian-values-between-mesh-points)
from the same path as earlier queries. The [queue sampler](docs/unified-world-audit.md#queue-arrivals)
reads this path at each candidate arrival time. The Lean specification
and controller accept arbitrary finite deployments. After setting up the
[build tools](#checking), run a short reproducible replay with

```sh
tools/lean-build.sh unified-eval
eval_bin=lean/.lake/build/bin/unified-eval
"$eval_bin" --self-test
"$eval_bin" --proof-prior --seed 1 --runs 1 --warm 1 --seconds 1 --drain 1
```

`--proof-prior` selects the [historical replay data](lean/fixtures/historical-prior.json)
and extra diagnostic reports. These inputs have no empirical calibration.
The research library contains no default population. The evaluator checks
the same schema for replay data and a supplied population. Remove
`selfRtt` and `selfSpread` from older files. The sender now samples the
shared channel when a packet leaves its host, so previous seeded results
can change. To inspect the format and supply your own inputs, use

```sh
"$eval_bin" --print-proof-prior > prior.json
"$eval_bin" --prior prior.json --limits-only
"$eval_bin" --prior prior.json --dev-win-half 8 --limits-only
"$eval_bin" --prior prior.json --seed 1 --runs 1 --warm 1 --seconds 1 --drain 1
```

Use `--world-only` to [inspect the physical assumptions](docs/unified-world-audit.md#what-service-does-the-prior-imply)
before choosing weights or testing a controller. The same sampler reports
outage and storm intervals, directed packet delays, the error of midpoint
clock synchronization and a necessary starting reserve for each speaker.

```sh
"$eval_bin" --proof-prior --world-only --seed 0 --runs 1 --warm 40 --history 0 --seconds 12 --drain 3
```

The packet probe uses one original transmission and an immediate echo.
A lost or late probe need not cause a missed output. A buffer can absorb
delay and the actual sender can retransmit. `WorldBuffer` uses physical
deadlines independently of the probe. Its threshold measures captured
audio ahead of the playhead, including audio still in transit.

The [prior guide and audit](docs/unified-world-audit.md) explain how to
replace individual assumptions with physical quantile ranges. Supply a
complete file. With `--limits-only` the evaluator shows the target and
callback fourth moments, [device report moments](docs/theorems.md#device-reports),
the [effect of host pauses on timestamps](docs/theorems.md#timestamp-error-from-host-pauses),
the [outlier majority probability bound](docs/theorems.md#outliers-in-a-median-window),
the [persistent bias envelope](docs/theorems.md#persistent-timestamp-bias), host
and link regime counts, the five queues' work and episode rates, and
the [packet risk at release](docs/theorems.md#packet-risk-at-release).
It separates ordinary packet drops from exhausted retries and bounds
[misses from the propagation gate](docs/theorems.md#misses-from-the-propagation-gate)
for each weight profile. The `gate rejection per remote` row gives a
probability interval for a remote speaker losing its entire stream
because the base round trip exceeds the synchronization limit. The
misses per second on this row average over all draws from the prior.
On a rejected route every output is silent. Other routes contribute
zero to this row and can still miss samples for other reasons.

A [stress replay](docs/theorems.md#clock-updates-across-a-rotation)
shows this limit in practice. One speaker stayed silent for all
575,999 output samples, despite regular replies. Its 433 ms base
round trip exceeded the HiFi admission ceiling. `AdmissionOffers`
counts such refusals in `declinedLongPath`. Only the evaluator sees
the true base delay. The sender decides from timestamps.

The sender uses spare bandwidth to [protect cached audio](docs/theorems.md#timing-a-copy-before-feedback)
when a gap report might arrive too late. It sends an immediate copy
first. If there is time and capacity, it also sends an older block whose
nominal playback deadline is approaching. The evaluator reports the
extra packets and credits immediate, scheduled and requested copies
separately. Only playback changes the score.

In the [warmed replays](docs/theorems.md#timing-a-copy-before-feedback),
scheduled copies reduced the pooled silent fraction from 3.392% to
3.326% and increased packet traffic by 21%. Mean loss rose for Monitor
and Stage and fell for LipSync and Video. These eight simulated worlds
illustrate a tradeoff. The long-run benefit remains unknown.

The evaluator also bounds [static propagation error](docs/theorems.md#static-propagation-error).
The `splitCap` input limits the standard deviation of the log odds of
the forward share of a round trip. Any positive value is valid. The
sender uses the observed delay interval without reading this input.
The `Bellman admission` row shows the sender's [clock uncertainty limit](docs/theorems.md#clock-correction-on-played-frames)
in milliseconds. The same cutoff applies to all remote speakers.
A peer can still play an older command even if its latest offer is
declined. The overlap row shows the resulting range of predicted
savings and the worst regret at the cutoff. `--sync-risk NUM DEN`
sets the modeled mean square per squared radius for both clocks.
The forecast adds their variances. The proof separately charges
actual separation beyond that forecast.
The evaluator uses the historical multiplier when the option is omitted.
Read the propagation miss bound alongside the timing bound. A smaller
radius limits clock error but can also prevent useful playback.

With `--windows`, `AdmissionOffers` counts one clock decision opportunity
per speaker per sender handover in the scoring window. `eligible` counts
current estimates with a schedule and a radius inside the latency horizon.
`declined` counts rejected eligible estimates. `positive` counts those
opportunities where reversing the decision could help at some price in
the timing model. `meanRegret` averages this potential gain over **all**
opportunities, including zero for missing estimates. Compare `largest`
with the uniform `peak` at the cutoff when the miss price is positive.
An offer can be counted even when there is no packet to change.

`dependentRegret` repeats this calculation at the **same cutoff**,
allowing the two clock errors to point in opposite directions.
Only the worst cost of accepting can increase. `decisionGap` is the
part the sender could avoid by choosing the better of the two actions
under that wider forecast. At positive miss price,

```text
0 ≤ decisionGap ≤ dependentRegret − meanRegret ≤ crossTerm
0 ≤ decisionGap ≤ decisionBound ≤ min(crossTerm, 2 × meanRegret)
```

The [decision bound](docs/theorems.md#clock-correction-on-played-frames)
charges twice the original forecast regret on acceptance. On a decline,
the wider forecast still favors declining, so it charges zero.
If the original forecast gives zero regret, the wider forecast cannot
favor reversing that decision, even if the forecast cost increases.
All columns average local forecast costs over the same opportunities,
in weighted units per speaker-second. A positive gap does not tell us
whether changing the action would improve the stream. Tightening the cutoff
can [silence a remote speaker](docs/theorems.md#clock-correction-on-played-frames)
for the entire run.

With a positive miss price, `moment` bounds `meanRegret` using the
observed clock radii capped at the cutoff. `inflation` shows the part
of that allowance above the cost of half the propagation round trip.
Only the evaluator sees propagation times. The [proof](docs/theorems.md#clock-correction-on-played-frames)
bounds the propagation contribution under the full prior. The
`admission propagation` row reports this part alone. The
`admission decision gap` row shows the corresponding two bounds for
the choice of action at a fixed cutoff. Its propagation figure still
needs twice the priced excess squared radius. The expected excess
and the effect on future playback remain open.

The `Bellman frames` row compares two ways to bound the cost of the
same playback. The separate calculation adds bounds for sync, latency,
tracking and skipped frames. The [joint calculation](docs/theorems.md#pricing-sync-and-latency-together)
uses the fact that when all speakers play at the same late instant,
latency can be high while sync error is zero. The reported shift moves
the reference time in the proof. The controller keeps its deadlines.
Only the cheaper frame charge enters the timing bound.

`Bellman credit per crossing` reports how much of the output charge
can be [deducted for covered source frames](docs/theorems.md#crediting-covered-frames).
Two consecutive plays cross at most two source frames. The
`Bellman run advance` line also accounts for the speed limit over
an entire uninterrupted run. All three calculations reserve enough
to repay the deduction on skipped frames. The `Bellman timing guard`
line uses the smallest resulting charge.

`Bellman carried pace` bounds the [change of playback speed](docs/theorems.md#speed-changes-across-gaps)
on the whole trace using the regulator and the two device clocks.
`Bellman forward jumps` reports a separate [limit on extra skips](docs/theorems.md#limiting-forward-jumps).
The receiver keeps one number per speaker for the remaining allowance.
After a gap it tries the ordinary speed-limited position first. If
that fails, a jump toward a later target can spend up to one buffer
of saved advance plus the allowance earned since the last command.
The same audio and timing checks apply to both attempts. Exhausting
the allowance can delay recovery when only a later position would pass.

`--jump-refill NUM DEN` sets the extra frames earned per output slot.
The replay default uses the worst relative clock slip `exp(2κ) − 1`,
where κ bounds the absolute log clock rate. This is a design choice.
The proofs keep the refill rate, buffer horizon, speed limit and
all five prices symbolic. The bound on misses still allows every
output slot to be silent.

`Bellman coverage` prices [actual muted outputs](docs/theorems.md#pricing-muted-outputs)
and limits restart skips using the source advance left after playback.
It reports the fixed cost per second, the additional cost per muted
slot and the mute rate that would suffice to beat silence. A rate of
`none` means the fixed cost already exhausts the budget. The full-prior
mute rate is still open. The threshold says nothing about audibility.

`Bellman command budget` combines the forecast of commanded mutes
with an allowance for play commands erased by device deadlines.
The cost of a muted output in this **bound** includes allowances
for skipped source frames and changes of speed across a gap.
The playback score uses the actual misses and changes of speed.

`carried command budget` charges speed changes independently of the
number of gaps. Its cost per predicted mute covers one silent output
and an allowance for skipped frames. The displayed rate is a sufficient
condition on a full-prior expectation that remains unknown.

`jump-limited command budget` uses the forward jump limit instead.
The fixed cost covers timing, roughness, extra skips and device
erasures. Each predicted mute costs one miss. The
[direct savings test](docs/theorems.md#combining-coverage-with-the-change-of-playback-speed)
counts issued play commands and silent slots up to the same physical
time. Proving savings requires a lower bound on the long-run value
of issued play commands under the full prior that exceeds the fixed cost.

`refill command budget` uses the same jump reserve. It charges the
speed allowance only against missed samples. Extra skips themselves
count as misses. [Solving for the skip count](docs/theorems.md#limiting-forward-jumps)
gives a cost of `c.missed / (1−u)` per predicted silent slot in the
bound, where `u` is the configured speed limit. When the receiver
plays most slots, the smaller fixed allowance can outweigh this
increase. The proof keeps the smaller total. The score is unchanged.

`Bellman uncovered frames` uses the fact that a speaker incurs no timing
cost on a source frame it never plays. The [combined bound](docs/theorems.md#sharing-the-timing-allowance)
uses that fact to reduce the allowance for misses and extra skips.
The `shared timing and misses` row shows how much credit remains per
issued play and the play rate sufficient to beat silence. A result of
`none` means this comparison cannot certify savings at those settings.
The calculation changes the bound only. The score still charges for
missed samples regardless of how they are grouped into gaps.

`Bellman joint skips` uses the same played samples to bound both
[extra skips and timing](docs/theorems.md#using-the-same-plays-for-skips-and-timing).
Over a prefix with K output slots and M misses, the speed limit adds
at most `u × min(K, M)` to the initial jump reserve and its refill.
M includes silent samples and any additional skips. The evaluator
checks this at each speaker, including warm-up, and keeps the smaller
of the valid long-run bounds. Both still allow silence.

A receiver can still be using a clock estimate from an earlier packet.
`playback clock shift` checks the [probe history at playback](docs/theorems.md#which-probes-cover-playback)
with one reply deadline. `playback deadlines` can use several. A late
reply may still meet the next deadline, so each failed test pays only
the increase in squared clock uncertainty up to the next deadline or
the admission cap. On paths too long for the last probe test, some
of the round trip must be spent in transit in both directions. That
reduces how much of it can be clock error. The evaluator reports
the upper estimate with and without this deduction for the same
deadlines.

The `playback margins` row counts probe slots up to the latest
possible clock reference at each deadline. A smaller margin can
reduce that count and increases the charge for reading errors
outside the margin. The `playback exposure` rows break down the price
for the best single deadline, which can differ from the first one
in the sequence. The evaluator checks that the window fits and the clock
allowance covers the credit for unplayed frames on every speaker.
It keeps the cheaper total. These deadlines affect the calculation
only. The receiver gets no extra observations.

A new header needs a recent clock reply. At playback the sender has
already combined replies from a full half-window. The evaluator tries
both observation lengths. A longer interval fits more probes but
requires looking further back, which exposes more possible delays.
In HiFi the calculation uses 7.5 seconds. It counts extreme jitter
only on routes inside the round-trip cutoff and compares two jitter
thresholds.

The `playback timing` row reuses those deadlines for latency and target
tracking. It keeps each speaker's own clock error, including frames heard
by only one speaker. Such frames pay zero for synchronization.

A pause that starts after a ping has left cannot delay its release.
When the sending host and link queue are clear at transmission,
[Lean checks three outgoing queues](docs/theorems.md#including-medium-and-shared-channel-storms)
within one timer period. The reply and shared channel still use the
whole attempt. Route variation and base round trip share a random
draw. Both the probe and packet bounds now keep the round-trip
cutoff when integrating over that draw. The last probe deadline
also uses the expected round trip contributed by routes below the
cutoff. At 48 kHz with the HiFi profile this reduces the
[Float upper estimate](docs/theorems.md#which-probes-cover-playback)
from 483,003 to **475,936 cost units/s**. Synchronization accounts
for 475,378. Silence costs about 48,000 units/s. This remains a
**coarse finiteness bound**. The separate
[savings calculation](docs/theorems.md#shared-budget-for-a-clock-probe-and-its-reply)
still needs bounds on foregone playback and excess clock error.

`PrefixSkips` checks a [bound on skipped source frames](docs/theorems.md#skips-from-requested-positions).
It uses the positions requested by the receiver. Ordinary speed-limited
steps contribute zero in exact arithmetic. A late callback can erase
an intermediate position and join two advances. The trace check reserves
`2u` extra frames per erased play, where `u` is the configured speed
bound. For the full-prior bound, a block with `n > 0` late outputs
needs at most `(n + 1)u` extra frames because adjacent erasures share
an advance. Each silent output still counts as one miss.

With `--prior FILE`, add `--static-runs N` to compare the bound with
`N` propagation draws, with or without playback. These draws also
estimate the outage contribution to the comparison at the same network
scores. A receiver overrun and an outage can affect the same sample.
The report gives these two costs separately. It lists
[interface delay](docs/theorems.md#interface-delay-at-the-propagation-gate)
in microseconds and its second moment in squared milliseconds. The
[clock drift diagnostic](docs/theorems.md#clock-drift-during-a-reply)
compares the probability bound with the fraction of draws where the
drift envelope exceeds base propagation during the allowed reply interval.
Over a fixed window of that duration it
[bounds beacon buffering](docs/theorems.md#beacon-buffering-and-jitter)
on each admitted forward link, including redraws within the window.

Use `--static-tilt N` to sample either tail of the global network score.
A negative integer emphasizes lower scores, which give short propagation
times when the delay slope is positive. `--net-tilt N` also shifts playback
draws. Each estimate reweights the mixture back to the same population.
The controller sees neither the shift nor the sampling weights.

Use `--dev-win-half H` to vary the device median window of `2H+1`
reports. The [timestamp breakdown](docs/theorems.md#combined-timestamp-window)
shows five RMS terms, the outlier majority probability and the combined
read-error cap. The evaluator also reports how capture and playback
timestamp errors combine with the clock correction on played frames.
For each speaker it separates network uncertainty, slope, drift and
sensitivity to the playback read. [Relative drift](docs/theorems.md#clock-correction-on-played-frames)
depends on the difference between the two clocks' persistent skews.
For example, if both run 7 ppm fast, the common skew cancels. The
bound still allows for time-varying drift on both hosts. The worst
allowed probe delay makes the clock estimate a coarse finiteness
bound. The [wander calculation](docs/theorems.md#wander-and-playback-roughness)
uses the amplitude and time distributions of both clock bands.

### Did playback stay uninterrupted?

Check `OutputGaps` first. Each row covers one speaker on one draw.
`mutedPct` is 100 times the number of silent output slots divided by
the actual number of slots on that device. `runs` counts contiguous
stretches of silence and `longestSlots` gives the largest one. Only
slots in the scoring window contribute, including the part of a gap
that overlaps a boundary. At 48 kHz, 240 consecutive slots last about
5 ms. The run count and longest gap describe what happened. Neither
affects the score. The evaluator also uses a count of breaks to bound
how much changes in speed across gaps could cost. The score uses the
actual speed changes.

`late` counts deadlines already lost when the device asked for audio.
Among the remaining slots, `noSync` counts those without fresh
synchronization. The controller classifies the other mutes as `fence`,
`startup`, `undelivered`, `cache`, `timing` or `catchup`. These eight
counts sum to `muted`. For `undelivered` the requested candidate positions
lacked audio. A short buffer or a late capture can also cause this.
The count alone cannot identify packet loss.

With `--windows`, read `Position` and `SlotChoice` together. The
`open` count uses a broad speed, timing and cache test on muted slots.
The second row partitions it into three counts.

* `limited` counts slots ruled out by the limit on speed changes, the
  allowed lag or the remaining jump allowance.
* `skipOnly` counts slots where every remaining play would skip at
  least one extra frame. Silence already costs one miss.
* `saveMute` counts slots with a choice that would cost zero misses.

On slots that played, `skipFloor` gives the minimum miss count when
silence is also allowed. `saveSkip` gives the excess over that minimum.
`weightedPerSec` prices `saveMute + saveSkip` per second for this speaker.
`information` counts the extra misses the same one-step comparison
would incur using the last issued position in place of the last
rendered one. It can overlap the other counts. Each comparison keeps
the incoming buffer and previous commands fixed. Changing the action
can affect future playback, timing and roughness, so these numbers
cannot predict the savings from switching policies.

There is a second comparison that lets the **entire playback history**
change. Hold the audio available at each request, clock estimates,
schedule and timing checks fixed. `locked` counts silent slots where
removing the previous command from the broad test makes at least one
position possible. The [ceiling on savings](docs/theorems.md#changing-the-playback-history)
for any receiver using those offers is `open + locked + skipped` misses,
where `skipped` comes from `OutputGaps`. Some of those plays may be
mutually incompatible. Changing the buffering schedule or estimator
can change the offers and therefore the ceiling.

Across [64 warmed HiFi replays](docs/theorems.md#playback-opportunities-on-the-warmed-hifi-draws),
the ceiling was 3,462 of 84,291 misses. The one-slot comparison found
85. Both figures describe the simulated traces. Of 73,727,991 output
slots, 84,228 were silent (0.11424%). There were 63 additional source
skips. Seed 0 accounted for 77,238 of the silent slots. Seed 16 played
every slot but had 8.74 ms RMS separation between speakers.

`PrefixSkips` includes warm-up and excludes the drain. For each speaker,
compare `actual` with `issued + allowance` in frames. `erased` counts
play commands that arrived too late. `peakDraw` is the largest
depletion of the forward jump reserve, in frames, after any command
in the prefix. `unseen` counts output slots whose
callbacks the simulation never reached. With `--windows --warm 0` and
all requests observed, `position estimate` reports savings relative to
silence per speaker-second. It keeps the four physical costs on the
rendered trace. The long-run transfer limit covers deadline effects.
The expected savings under the full prior remain open.

`carried receiver` combines the receiver's timing estimates with the
full speed-change allowance, predicted mutes and device deadlines.
For extra source skips it takes the smallest of four allowances based
on clock limits, issued positions, the forward jump limit and the
refill budget. This row mixes analytical bounds with finite-window
estimates of unknown rates. A positive margin here does not certify
savings over silence.

`barriers` counts timely callbacks where every continuous playback path
from the last rendered position would need a frame absent at the request.
The [buffer test](docs/theorems.md#when-the-callback-cannot-stay-in-play)
accounts for the speed limit and the resampler window. A different
earlier delay or transmission could change the result. An unflagged
miss might still be unavoidable.

`shortage` bounds misses beyond late slots across callbacks. It uses
the last callback ending in play and the audio available at each
subsequent request. The [bound](docs/theorems.md#when-a-shortage-spans-several-callbacks)
allows slowing down, waiting, replaying and jumping ahead. It covers
no misses before the first such playback position.

`callbackBill` prices slots already lost to the device deadline.
With `--windows`, `PaceReserve` checks what would have been possible
even with the earliest physical deliveries. From each rendered
position it projects forward at the minimum allowed speed. If the
projection reaches a frame before any callback could use it, some
misses are unavoidable **from that position**. A controller that
built up more delay earlier could have been in a different position.
`peakDeficitFrames` gives the largest excess of this projection over
an unavailable frame boundary. `nominalMs` converts those frames
at the nominal sample rate. Equality at the boundary already forces
a miss, so a reported zero alone cannot rule out a shortage.

The [three lower bounds](docs/theorems.md#minimum-playback-speed-and-earliest-delivery)
can explain the same missed samples. Read them per speaker.

* `inventory` counts late slots plus the larger of `barriers` and
  `shortage`.
* `arrival` allows a receiver to replay older audio to stay behind
  the first unavailable frame. Repeats can count as misses.
* `forward` counts silent slots alone. If the receiver always advances
  by at least the minimum step between plays, a silence lasting ten
  slots buys at most ten such steps of extra buffer. Lean proves that
  the controller maintains this advance even after a gap. For a policy
  that takes a shorter step, the calculation restarts at that position
  and retains only the count already earned.

Both physical tests start with a projection from zero. They can
therefore count startup losses before the first rendered position,
when `peakDeficitFrames` still reads zero.

`serviceReserve` prices the largest count. `forwardGain` is the increase
in that count over the stronger of `arrival` and `inventory`. Without
`--windows`, the evaluator prices only `inventory`. The evaluator uses
Float arithmetic. The proofs use real numbers. The controller receives
none of these diagnostics, and they add no cost to the objective.

`BufferCut` asks [how many misses a later decision could still prevent](docs/theorems.md#what-is-still-avoidable-at-a-buffer-decision).
It uses the playback history up to the cut and the physical delivery
deadlines through the end of the run. The deadlines are visible only
to the proof and evaluator. The first calculation allows every
admissible continuation after the cut. The second accounts for how
the receiver actually resumes.

* `origin` starts at the first output, `window` at the scoring window,
  and `blockN` at the handover of the latest block known at a buffer
  decision. `past` includes warm-up. `future` counts actual misses
  from the cut to the end of scoring, including extra source skips.
* `forced` counts compulsory mutes in the remaining slots. `shortage`
  counts additional misses the incoming position already requires.
  `maxSavedMisses` subtracts both counts from `future`. It is an upper
  bound on possible savings. A policy may be unable to attain it.
* `advancePrice` counts required future misses when the receiver keeps
  its minimum step across gaps. It includes `forced`. The implemented
  receiver keeps this step. For other receivers, `reliefFrames` sums
  any shortfalls left after charging for repeats and skips. Their
  individual times enter the price.
* `advanceSavedCap` subtracts the larger of the two prices from
  `future`. When relief is zero, this bounds how many misses a new
  command can save with the same receiver. An alternative that
  rewinds needs its own calculation. Neither price is a new cost.

`BufferSpend` explains [where the remaining misses enter](docs/theorems.md#what-does-advancing-the-playhead-cost).
For the current receiver, `committed + wait + advance + skips = future`.
Each slot that stays silent still counts exactly once. A wait can spend
a miss that a later deadline already required. An advance can make a
future miss inevitable before the silence occurs. The calculation uses
future deadlines offline. A controller would need to forecast them.

On the HiFi seed 0 replay, 77,296 misses follow the 40 s scoring boundary
across both speakers. At least 17,689 were required with arbitrary
restarts. Keeping the receiver's minimum advance raises that count to
35,391. Only 181 additional misses were committed by advancing, including
restarts. Most of the remaining charge came from waiting for audio.
On [LipSync seed 5](docs/theorems.md#does-a-higher-deadline-improve-playback),
the same test leaves at most 552 recoverable misses out of 4,830.
The extra 5.27 ms saved 253 of them. These are finite Float replays.
Predicting the risk from the sender's observations remains open.

The receiver tests availability and timing on every candidate.
There is no minimum profitable run length before it can play.

With `--windows`, `physical buffer rises` reports how much the best
play/mute cost falls when actual rejections during a delay increase
are removed. Late callbacks remain compulsory. `full` uses the entire
increase and `inner` leaves one timing tolerance at each edge.
Each value covers the scored window, while the corresponding charge
also includes warm-up. [The long-run allowance](docs/theorems.md#service-cost-during-a-buffer-increase)
applies to the prior average after the initial buffer cost vanishes.
It does not bound every replay or all misses.

The `command prediction squared error` row bounds a two-probability
predictor of the next play or mute command given past commands.
Its [Bayesian comparison](docs/theorems.md#predicting-the-next-command)
uses the same history. The row reports squared probability error per
slot. It cannot be read as a percentage of missed samples. The
predictor prices receiver service in the analysis. It does not
choose the playback command.

With `--windows`, the `issued playback estimate` row separates play
commands from the audio that reached the device. The lost credit counts
only late slots for which the receiver issued play. Low and high values
allow for requests still unseen at the drain. The net values deduct the
physical playback costs, including restart skips. The [long-run bound
on lost credit](docs/theorems.md#from-issued-plays-to-earned-credit)
uses the hardware contract and the population law. A request can be
late for the first sample and still serve the rest of the block.
`issued credit loss` sums the allowances for individual deadlines and
shows the whole-block charge for comparison. The rate of commanded
mutes remains open.

With `--windows`, the [service checks](docs/theorems.md#counting-service-from-request-inputs)
use the history of local clocks, schedules and available audio. The
evaluator checks guaranteed plays against commands before device
erasures.

* `ServiceIntervals` guarantees a play in a single slot or somewhere
  in a longer interval using the restart rule. It counts only complete,
  disjoint intervals inside the scoring window.
* `PaceEnvelope` uses the regulator's response to the target, including
  its limits on speed and speed changes. `forced` counts individual slots
  guaranteed to issue a command. Even when the target falls in a hole
  in the cache, the next command can only reach part of the buffer.
  The test keeps that restriction and allows an earlier restart after
  a gap. `additional` is the subset gained by
  tracking the remaining jump allowance and checking continuous playback
  and resumption separately. A zero gain disables both feedback tests.
  `credited` takes the larger of `forced` and the interval count per
  speaker because they can cover the same plays.
* `RestartService` checks for at least one command in the time between
  forced slots. If the receiver hasn't issued a command in that interval,
  it still has its old position, speed and jump balance. It can
  use all the elapsed steps to reach the buffered audio. Each successful
  check closes the interval and counts one command. `prior` is the
  previous `PaceEnvelope.credited` count. `added` is the increase over
  that count. `unresolved` counts commands the receiver issued that
  the proof hasn't accounted for. See `OutputGaps` for silent samples.
* `ConeBalance` checks whether the current guard has enough room
  given [earlier offers](docs/theorems.md#counting-service-from-request-inputs).
  Two numbers per speaker summarize the time between requests and
  which targets fit their guards. Rejected targets reduce how far
  the previous position could have advanced.
  `guaranteed` counts commands certified by this check.
  `fewerCertified` is the difference from `PaceEnvelope.forced`,
  including commands that require its retry test. These commands
  were issued. A smaller guarantee says nothing about audio loss.
* [`MotionBalance`](docs/theorems.md#playback-from-consecutive-reference-intervals)
  tests playback against a reference interval at each request. A fast
  change can make a position look reachable when the speaker cannot
  get there. `directSlots` charges for the larger violation of the
  two endpoint constraints at each step.
  `motionSlots` keeps two numbers per speaker and charges only when
  earlier constraints would extend outside the new interval. Lean
  proves this minimizes the movement charge for those fixed intervals.
  `issuedLowerPerSec` subtracts the allowance from the claims and
  reports commands per speaker per second before late callbacks.
  This affects only the proof. Each silent sample still costs one miss.
* [`RecoveryBalance`](docs/theorems.md#when-a-command-is-withheld)
  uses the fact that a silent request leaves the receiver's position
  fixed. Waiting lets a target catch up to a receiver that is ahead.
  A receiver that falls behind still faces the speed limit.
  `withheld` counts successful guard tests that produced no command.
  `allowance` bounds that count using the offers alone.
  `combinedLowerPerSec` takes the larger of this estimate of issued
  commands and the one from `MotionBalance` per speaker, then averages.
  A zero estimate means the proof gives no credit on that interval.
* [`JointService`](docs/theorems.md#when-a-command-is-withheld)
  keeps every command guaranteed by `PaceEnvelope`. Only recovery
  claims outside that set (`extraClaims`) can lose credit to the
  movement allowance. `issuedLowerPerSec` also keeps the interval
  guarantee. `freshLimitPerSec` bounds the cost of unused fresh slots
  on routes still awaiting delivery credit. `serviceLimitPerSec`
  takes the smaller of that bound and the `OfferBalance` upper cost
  on the same draw, before averaging.
* [`WindowBalance`](docs/theorems.md#how-much-offer-history-does-the-proof-need)
  uses the preceding window of offers and the current window so far.
  It checks the interval of possible positions and replays both receiver
  attempts, starting each new window with no guaranteed jump allowance.
  `additional` counts candidates found only by replay. `outside` counts
  candidates for which the receiver issued no command. Device deadlines
  are separate.

`service intervals /s` reports `RestartService.certified` per speaker per second.
For complete prefixes, `service comparison /s` prices the credit against
timing estimated on played frames, speed changes, extra skipped frames
and late callbacks. The `pace envelope gain` row uses the probe bound
for timing instead. With positive gain, its steady allowance is the
margin on each side of a target advancing one frame per slot from
startup. Its required play rate sets the remaining clock excess to
zero in both synchronization bounds. The full-prior service rate
and clock excess still need quantitative bounds.

The [single-block service bound](docs/theorems.md#from-source-blocks-to-issued-commands)
starts with the regulator's first proposed position at each slot.
`--windows` reports `BlockClaims` for each speaker. The **offered** count
asks whether the source block containing that position would suffice on
its own. The **visible** count requires that the block was already at the
receiver. Each such slot must have a play command. The **gross** count
also admits offers for overwritten blocks and lost originals. Lean deducts
upper bounds for those losses before converting gross opportunities into
issued-play credit. Each block contributes at most its frame count.

The printed `eventual transport supply` bound applies when the hardware
budget covers fresh audio. It counts frames by source time and allows
arbitrarily late arrivals. For a time limit, `ReceiptDeadline` uses the
last capture in the source block plus one minimum block duration plus
a transit budget. The example sets that budget to the speaker's request
lead. Lean allows any nonnegative budget per speaker.

* `sourceBlocks` counts source blocks in the proof prefix handed over
  within the scored window. `timely` counts those authorized by the
  deadline, including repairs.
* `kernelLate` counts delivered originals reaching the destination
  kernel after that deadline. `shortLate` counts the subset whose
  base round trip fits the transit budget.
* `usedSlack` counts originals whose transit took longer than the
  budget but reached the kernel by the deadline. An early capture
  callback leaves extra time for delivery. A kernel arrival exactly
  at the deadline qualifies. A receiver pause can still delay the
  application past the deadline.
* `matureSlots` counts receiver proposals in the scored window that
  pass the single-block test strictly after the deadline, before
  checking arrival. Each source block can contribute at most its
  frame count. This counts slots, while the preceding fields count blocks.

A slow return path can make the round trip long even when the audio
can arrive in time. `ForwardDeadline` splits the same `kernelLate` blocks
by the base delay from sender to receiver. `baseExceeds` counts those
whose forward propagation alone exceeds the budget. `residualLate` counts
the rest. Of those, `residualOnLongRTT` counts the ones whose round trip
exceeds the budget.

A packet can be late because of a queue the proof already accounts
for. `QueueDeadline` splits `residualLate` into two counts. `queueExposed`
means a capture callback spilled past one minimum block duration or a
checked queue was busy. The checks cover the sender at the clipped
callback, the receiver at the deadline, link pauses, outages and the
two storm processes. `quietLate` counts the remaining late originals.
It splits into `stallExposed` and `noStall` according to whether the
link's MAC queue held up the packet at release. Even on a free queue,
the packet can still incur retries and jitter.

When capture holds at least two blocks and the sender can send every
fresh block, the `transit` lines give a [full-prior delivery
bound](docs/theorems.md#delivery-without-an-assumed-late-packet-rate).
The transit budget defaults to the speaker lead. `--transit-us N`
uses a positive budget in microseconds for the analysis and enables
`--windows`. It leaves the hardware lead, receiver and score unchanged.
A later deadline makes delivery easier to prove and leaves more early
requests for the receiver analysis. The `joint deadline` line covers queues,
capture spill and losses. Add the MAC stall allowance and the chance
that propagation, jitter and other wire delays exhaust the budget.
With only one capture block the
[separate bound](docs/theorems.md#delivery-by-a-finite-deadline) still applies.

The `propagation layers` line shows how much time shorter routes leave
for jitter and retries. The initial calculation reserves the whole
round-trip cutoff for every route below it. Lowering that reference
by one millisecond gives an extra millisecond to every shorter route.
Only routes above the new reference can use up that extra time in
propagation. The proof charges them using the round-trip tail probability.
The evaluator tries `--cdf-pairs` interior thresholds, keeps the lowest
bound and caps the probability at one. The line reports frames per
second at the fallback cutoff. Its reduction is measured from the
capped initial calculation at that same cutoff.

The `directional` line shows how much the bound improves when a slow
return path accounts for part of the round trip. `full RTT` reserves
the entire trip for forward propagation. `central` uses the fact that
half the time, the forward path takes at most half the trip. `directed`
integrates several such cutoffs over the model's distribution of
forward shares. Only this last allowance enters `transit debit`.
All three numbers are bounds in frames per second. The controller
never sees the true direction split.

Each directed link uses the larger of the two host network scores.
The `shared RTT` line shows how the common network and route draws
affect the [chance of exceeding a round trip cutoff](docs/theorems.md#misses-from-the-propagation-gate).
When the route is good, both hosts are more likely to pass together.
The line compares the initial estimate, the shared route correction
and the result of integrating over the difference of the two host
scores. All three use the same fallback cutoff. The `directional`
calculation uses the best bound at each cutoff. Its result enters
`transit debit` once. The reduction can differ from the one at the
fallback cutoff.

The `transit marginal factors` line shows the multipliers used in
the first bound on each delay term. The `transit jitter moments` line
compares that bound with the selected one at the fallback cutoff.
Both numbers are dimensionless exponential moments including the
probability of meeting the cutoff.

A large difference between host scores makes the higher score more
likely to push the round trip over its cutoff. The
[joint bound](docs/theorems.md#delivery-without-an-assumed-late-packet-rate)
accounts for this effect when round trip increases with network
score. Link jitter uses the higher score. Each host's own jitter
contributes in either order. For each ordering of the two scores,
the cutoff is a straight line in the midpoint and difference
coordinates. The [strip calculation](docs/theorems.md#gaussian-probability-along-the-cutoff)
bounds how much probability lies on each side of that line. At every
cutoff the calculation keeps the smaller valid bound for each term.

The `transit` row bounds the mean delay of one original packet.
The [packet calculation](docs/theorems.md#delivery-without-an-assumed-late-packet-rate)
averages jitter at the time the packet encounters it. For example,
the receiver samples jitter at an arrival time that already includes
transmission delays and retries. Each smooth route fluctuation contributes
half its amplitude on average. Route jumps keep their full mean.
The separate probe calculation still bounds the peak over a time window.

For each remote speaker, the `retry` line compares two bounds on mean
retry delay in microseconds. Both count zero on paths above the round
trip cutoff. One uses the failure ceiling on every attempt. The other
averages over the failure odds while keeping the dependence between
slot lengths, failure probabilities and the round trip. The smaller
bound enters `transit`. The reported reduction holds the cutoff fixed.

The `retry drivers` line shows how the second bound accounts for link
and channel congestion. `mean factor` bounds their average multiplier
at the capture callback before pauses. `peak` assumes both signals
are at their worst. `backoff factor` accounts for the chance and length
of each successive retry. These factors are dimensionless. The
[derivation](docs/theorems.md#delivery-without-an-assumed-late-packet-rate)
also accounts separately for queue stalls and storms.

`prefix less debit` estimates the lower bound on frames available to
the application by their deadlines, per second averaged over speakers.
A zero means the calculation guarantees no positive rate. A positive
value still leaves the receiver's choice of what to play open. These
are Float evaluations of the symbolic bound.

A late packet may still be available by the time the receiver asks for
it. `RequestClaims` checks this at every scored output slot, including
requests for blocks handed over during warm-up. For a `quietLate` block,
`atRequest` counts visible proposals, including repairs. For other blocks
it takes the larger of the mature and visible counts. Both counts have
the same per-block cap. `shortfall` and `early` report decreases and
increases relative to the mature count. A zero shortfall can coexist
with many misses from queued or dropped packets. For actual silence
use `OutputGaps.muted`. The [request comparison](docs/theorems.md#credit-at-the-request)
deducts queue, loss and propagation allowances before crediting play
commands. Device callbacks can still erase issued audio.

`DirectDeadline` counts source blocks that meet the same deadline
without repairs. `original` uses the packet index chosen by the sender.
`fixed` evaluates the same handover using the source block number as
the packet index. The two counts can differ on a trace. With capacity
for fresh audio, Lean proves their expectations agree under the full
prior. The [direct deadline bound](docs/theorems.md#one-failure-per-original)
can deduct at most one block of playback credit per failure, even if
several queues were busy. Its window estimate cannot certify savings.

The [request buffer bound](docs/theorems.md#which-delivered-blocks-survive-until-the-request)
counts open output slots with a complete resampling window still in
the receiver's cache. It selects one source block by age at each slot.
The `request buffer` line reports the full-prior formula in slots per
speaker-second. Its `margin` is the budget left for unused windows and
clock error in the comparison with silence. A positive budget alone
doesn't certify savings.

With `--windows`, `RequestBuffer` reports counts per speaker. `closed`
counts slots whose device deadline had already passed. `available`
counts open slots with the selected block in cache, and `idle` counts
how many of those slots were silent. A cached position can still fail
the timing or speed checks. A speaker can also play from another
block.

The proof charges only `selected` slots, the first quota of each
interval whose original arrived on time, excluding closed slots.
`confirmed` counts those with a local clock or a recent, timely
sender update. The `request clock` line reports how many consecutive
intervals one admitted original protects against clock expiry. A later
repair or a standalone update can also keep the clock fresh.

`byProbes` counts selected slots where the local clock or the probe
history of the current original suffices to prove freshness. This test
can miss an older header that still works. The `request probes` lines
give the lower cutoff for the measured round trip at the longest peer
wait allowed by each deadline. They also show the slot rate before
deducting failed exchanges.

The `request savings test` shows how much failed exchanges and the
remaining playback and timing errors can cost together while still
beating silence. A route above the largest delivery cutoff already
costs a full block for every original. The proof can therefore omit
that route from the charge for stale clocks. The `request attempts`
lines report two allowances in output slots per second. One covers
base round trips above the probe deadline. The other covers a run
of extreme packet draws.

The line marked `including retry exhaustion` pays enough to rule out
exhausted link-layer retries as the sole cause of a remaining probe
failure. A short deadline can charge many routes for propagation.
A long deadline leaves fewer attempts in the same clock window.
The proof counts disjoint attempts in a sliding interval set by the
sender's stored minima and the age limit for a published clock
estimate. The finite log uses cells half this long to
certify coverage at any alignment. A gap in the log can therefore
leave the replay inconclusive even when the sender has enough replies.
The evaluator also checks the first deadline on its grid that covers
all remote delivery cutoffs. These deadlines only affect the proof.

The `request ordinary drops` line adds an allowance for packet loss
on either leg of a probe. The reported `release window` covers every
link regime that could affect a timely original's clock header. It
ends one synchronization window after capture plus allowances for
clock drift, sampling and delivery. A high drop probability and a
short round trip can be unlikely together because they share the same
network conditions. The evaluator shows an exponential moment bound
(`moment`) and a Gaussian bound on that joint event (`projected`).
The proof charges the smaller amount per speaker, then averages it
under `drop logits`. Read the private and drop allowances from the same
line because both depend on the cutoff for the packet's random draw.

The [`request repeated failures` rows](docs/theorems.md#repeated-probe-attempts)
hold that deadline and the packet cutoffs fixed. Read `required` as
the number of disjoint exchanges in one window that must fail despite
bounded packet draws for the window to remain unpriced. Raising it
charges more windows to private draws. The `span` is the minimum time
between the earliest and latest physical obstructions. One prolonged
outage can affect many exchanges.

The remaining cost per second is the budget left for those windows
and the joint cost of clock error and unused fresh audio. The threshold
is a proof parameter and has no effect on playback.

The [`request separate` rows](docs/theorems.md#pricing-service-and-synchronization-separately)
use both probe histories to price synchronization separately. The
remaining budget must cover unused fresh audio after credits, repeated
physical failures and the extra sync cost when both histories leave
uncertainty. `overlap limit` gives the largest clock error budget in
ms² if the first two costs vanish. Both calculations bound the same
controller. A positive budget alone cannot establish savings over
silence under the full prior.

The `request screened` rows refine that same calculation. When a route
can have an elevated packet loss probability, a second, stricter check
on the random packet draws can still rule out ordinary drops as the
cause of a failed exchange. The proof weights this second check by the
chance of encountering such a route. `threshold fraction` scales the
first cutoff. `saved slots/s` measures the reduction in the allowance
for ordinary drops, with the same physical failure test. Playback and
the five objective weights stay unchanged.

The `request cluster` rows ask how long the failures must persist.
Keep the same required count and pay an additional allowance for
windows where all exchanges with bounded packet draws fit in one
block of `width` consecutive attempts. Read the two `span` values
as the minimum separation of the first and last physical obstructions
before and after that test. At the 12.86 ms deadline in the HiFi
example, keeping nine failures and using width 15 raises the minimum
from 0.79 s to 1.58 s. One shorter outage alone can no longer explain
the remaining failures. Several short outages still can. The
[extra allowance](docs/theorems.md#repeated-probe-attempts) affects
only the proof.

The [`request sustained` rows](docs/theorems.md#sustained-link-outages)
use the time spent clearing link outages in both directions. For each
failure count in the width sweep, the evaluator reports the
width that leaves the most budget after this allowance. `work per leg`
bounds incoming outage work in seconds per second in one direction.
`inside cutoffs` counts that work only on routes whose base round-trip
time can meet both the probe deadline and the wire cutoff. The same
network conditions influence both the outage load and the round-trip
time. The bound integrates them together over the full prior.
`sustained slots/s` is the resulting allowance for both directions.
`saved slots/s` gives its reduction at the same width. See `Playback`
for simulated misses. The remaining budget must cover
unused fresh audio, clock error beyond the initial allowance and
failures that persist across a moment when both outage queues are
clear. The cost of those failures can also depend on the width.

The [`request recurrent` rows](docs/theorems.md#repeated-outages-in-a-probe-window)
show what it costs to cover shorter outages. Paying for less time
per outage increases the allowance for a given amount of work. In
return, more distinct failures are needed to exhaust it. For example,
with twelve failed probes and six paid steps, a remaining failure
requires at least three increases in outage work after the first
observation, or some probes must have failed when both link queues
were clear. A short outage can catch two adjacent probes.
`rise probability limit` is the largest average probability per
window the remaining budget could cover if all other open costs were
zero. The actual probability is still unknown. These proof parameters
change neither the receiver nor the five objective weights.

The [probe exposure analysis](docs/theorems.md#probe-slots-exposed-to-link-outages)
uses the same replies as playback. The 48 kHz HiFi example has a
15 s synchronization window and a 6 s age limit for published clock
estimates. Each reply must pass a separate 3.75 s age check.
The [header proof](docs/theorems.md#which-probes-can-affect-a-timely-header)
needs just **one timely response in the last 6 seconds**, once the
schedule is committed and the configured fence, floor and cost
checks pass. A new, slower response cannot erase it. At a 12.857 ms
probe deadline, the interval still contains 52 distinct attempts.
The [playback proof](docs/theorems.md#which-probes-cover-playback)
allows for uncertainty about which header a receiver used. Its
search starts 21 seconds before the shifted capture, down from 28.5.

The evaluator reports the [joint charge for packet draws and
queues](docs/theorems.md#joint-price-for-outages-and-packet-draws)
in equivalent output slots per second. It includes [network interface
stalls](docs/theorems.md#including-mac-stalls), [directed link pauses](docs/theorems.md#including-directed-link-pauses),
[host delays](docs/theorems.md#including-both-hosts) and
[shared channel storms](docs/theorems.md#including-medium-and-shared-channel-storms).
`request beacons` also reserves time for the interface and the
[beacon waits](docs/theorems.md#beacon-waits-on-admission-probes).
`request retries` accounts for the cost of excluding [long retry
sequences](docs/theorems.md#removing-retry-delays-from-the-remaining-probe-failures)
from the remaining probe failure event. `request overlap` uses the
[probes shared by adjacent intervals](docs/theorems.md#overlapping-probe-intervals).
These are steps in bounding the same five objectives.

The [`request delay` calculation](docs/theorems.md#shared-budget-for-a-clock-probe-and-its-reply)
uses a common round-trip cutoff for original audio and clock probes.
On a route already charged for an entire block, a stale clock cannot
consume that quota a second time. Lean proves this accounting and
allows a fast outbound probe to leave more time for its reply.
[`admissionOutage_le_evaluated`](lean/Unisono/Bellman/ProbePrice.lean)
bounds the remaining charge over the full prior. Jitter and the
base round trip depend on the same network conditions. Lean uses both
the mean and the second moment of delay on routes inside the cutoff.
It also counts extreme jitter only on these routes, including the
jitter already present when the window starts. The outbound and return
delays can be correlated.

Each packet uses the jitter and retry scales active at the time of the
event. The [window bound](docs/theorems.md#delay-and-jitter-in-a-probe-window)
allows any regime in the window to supply each scale. It sums their
squares to bound the squared delay. Route jumps can accumulate, so
the proof still accounts for the square of their sum.

[Lean counts only candidate intervals](docs/theorems.md#which-clock-history-can-still-matter)
between capture minus the probe interval and the latest possible
handover. The cost bound for an unobstructed interval accounts
for overlap between successive tests. The calculation then allows
for every possible number of probes blocked by queues.

At a 182.857 ms probe deadline, a 3.333 ms cutoff and two proof retries,
the HiFi calculation uses 20 distinct trials on 22 candidate slots.
Retaining the RTT cutoff for route variation raises the Float lower
estimate from 23,450 to **23,855 fresh cached slots/s**. These
slots have audio and a fresh clock. The receiver still needs a
feasible position to use them.

The **intermediate margin** against silence rises from +10,604 to
**+11,010 cost units/s**. This includes source credit and scheduled
synchronization. On the default six-pair HiFi grid, 157 of 280
proof settings have a positive margin, up from 153. The proof
settings affect the analysis only.

**Savings over silence are still unproved.** The cost of unused
service and excess clock error must fit within the margin plus spare
delivery credit under the full prior. In 64 earlier warmed HiFi
runs, no silent slots were attributed to a missing clock estimate. The largest
observed failures involved [unavailable audio and errors in relative
timing](docs/theorems.md#playback-opportunities-on-the-warmed-hifi-draws).

There is also a [joint test for clock error and playback](docs/theorems.md#paying-for-clock-error-with-playback-on-the-same-route).
The proof bounds how many playback commands a speaker issued before
any late callbacks erased them. The receiver's local information can
guarantee commands at specific slots or somewhere in a longer interval.
The number of distinct source frames reached during playback and the
speed limit give a third count. The proof takes the strongest count on
each route after accounting for unused quota. This avoids paying twice
for the same frame. `ClockBalance.intervalGain` reports how much extra
credit the intervals actually earn after this comparison. It can be
zero even when `RestartService` certifies more commands.

Lean bounds how much this estimate can overstate the service cost.
`ClockBalance.width` measures the error allowance and `limit` bounds
it using the larger of the interval and distinct playback counts per
speaker. Over the full prior, the long-run upper rate of the allowance
plus the lower rate of that combined credit is at most the cost of silence.
We still need a lower bound on sustained playback and an upper bound
on the timing cost to establish savings by this route.

The `joint budget` column at the 182.857 ms setting is **16,070 cost
units/s**. It must cover the full receiver clock charge and the remaining
service cost, after credit. Using the per-speaker estimates in
`playback timing` adds 6.91 units/s to that budget in HiFi.
The +11,010 margin above pays part of the clock cost up front.
Comparing those two numbers alone cannot tell us which bound is
better. Neither proves savings over silence.

[`PathBalance`](docs/theorems.md#separating-propagation-from-excess-clock-error)
splits off the propagation part of that receiver charge. At the
same HiFi setting it reserves **1,297 units/s** for propagation,
leaving **14,774 units/s** for service and excess clock error after
credit. The proof caps the credit spent on each distinct frame.
We still need the long-run rate of the remaining charge to show
savings over silence. The two budgets cover different costs.

The `ClockBalance` rows with a deadline and cutoff show the outstanding
charge (`due`) or unused credit (`spare`) for each simulation window.
On the default grid at 182.857 ms and gate 2/7, the outstanding
charge was zero on all 64 earlier warmed HiFi draws, yet 11 draws had silent
output. The comparison already charges for delivery failures, late
callbacks and jumps. These are replay checks. The full-prior rate of
the outstanding charge remains open.

The [receiver timing test](docs/theorems.md#paying-for-timing-from-receiver-estimates)
uses the delay estimate and uncertainty at each first crossing for
synchronization, latency and target tracking. `ReadingPrice` shows
those three charges separately. Their worst cases can disagree about
when the same speaker played a frame. `JointReading` prices all three
at the same two delays for each pair of speakers. It checks the four
corners of their delay intervals and keeps the smaller of the two
room bounds on each frame. A speaker playing alone still pays delay
and tracking. `ReadingBalance` combines the resulting timing charge
with delivery and playback credit on the same draw.

`RequestReading` asks how much of that allowance comes from uncertainty
about the clocks. It uses the actual signed error in the receiver's
clock estimate when it requested the block, then allows for drift
until output. The difference between the two speakers' clock errors
can either amplify or cancel the difference between their predicted
delays. The `interactionMs2` column measures this effect. The true
offset is available only to the offline analysis.

`RequestBalance` keeps the smaller timing charge on each frame with
the same delivery credit and device error allowance. Lean proves the
long-run unpaid rate can only fall and the credit rate can only rise.
The size of that improvement under the full prior is still unknown.
Read `Playback` and `OutputGaps` for the actual score and silent slots.

`ClockMidpoint` checks how much the receiver can infer from timestamps
it has already received. `originalMs2` and `adjustedMs2` measure the
squared error in the predicted difference between speakers on the
same played frames, with the synchronization objective’s normalization.
`oldSync` and `newSync` give the corresponding proof charges per second.
The proof takes the smaller room charge on each frame. A smaller
worst-case charge can coincide with a less accurate prediction on
a given draw. The controller still uses its original estimate.

On the default proof grid all eight profiles have a positive
`reading budget` somewhere. The largest HiFi allowance rose from
22,438 to **22,848 units/s**. It must still cover the unpaid cost
after credit under the full prior. The earlier `joint budget`
already paid latency and tracking up front, so the two columns
cannot be compared on their own. The weight region and five
objectives are unchanged.

On Video seed 0, **22.89% of output slots were silent** in a 12-second
window after 40 seconds of warm-up. One speaker went silent for about
2.77 seconds. Both routes had already been charged in full, leaving
zero due. Beating silence can still allow severe playback failures.

`BufferBalance` splits the silent selected slots into `stale` and
`freshIdle`. The first group lacks a fresh clock. The second passes
the clock check but still does not play. `removed` counts previously
charged slots outside the quota or associated with late originals.
The joint cost combines the narrower count with clock error, delivery
credit and buffer adjustments.

On the same quota, `PaceEnvelope.selected` counts forced plays.
`freshUnpriced` counts the fresh slots left over, including every
`freshIdle` slot and any plays the feedback test could not guarantee.

`QuotaBalance` caps each speaker's share of that calculation at the
number of slots credited to it. `capRemoved` counts the excess.
`coveredRoutes` counts paths above the last delivery cutoff.
`staleOnShort` counts stale slots on the remaining paths, and
`toProbes` counts how many of those slots the cap leaves to charge
to failed probes.

`FreshBalance` prices the unused fresh slots before and after credit.
`clockAbsorbedPerSec` shows how much of the clock price could also
be paid from spare credit in the joint calculation. These balance
rows are replay diagnostics. Every silent output sample still costs
one miss, regardless of how those samples are grouped.

[`OfferBalance`](docs/theorems.md#pricing-service-and-synchronization-separately)
bounds the fresh service cost before credit for buffer increases.
`forced` counts commands guaranteed by the playback rules. `possible`
counts slots with a usable position if we ignore speed and restart
limits. For each count, cap demand per speaker and pool spare credit
across speakers. The result is a range for `actualCostPerSec`.
`unconfirmedCostPerSec` shows the earlier upper bound that charges
every uncertain fresh slot on routes still awaiting payment.
Even a range of zero can coexist with misses covered by the delivery
allowance. These calculations do not change the playback score.

[`SourceBalance`](docs/theorems.md#using-delivery-credit-for-whole-slot-rounding)
checks how much the proof loses by rounding down to whole output
slots. With the default hardware it guarantees 239 slots per timely
240-frame block. The receiver can still play all 240. The proof uses
spare delivery credit to cover that difference first.
`recoveredPerSec` shows how much of the rounding cost it covers.
`upperCostPerSec` includes any unpaid part. `sparePerSec` counts
only credit left over. Each value is in weighted cost units per second.

The `ConeBalance` row prices the same source blocks using the simpler
guarantee from earlier offers. `differencePerSec` adds the increase
in unpaid cost and the decrease in spare credit. `limitPerSec` bounds
that change by one miss price per lost guarantee, averaged over speakers
and time. Neither value enters the playback score.

`WindowBalance` adds the cost of forgetting old offers before dividing
the balance into unpaid service and spare credit. Each speaker can lose
at most its candidate count. `openingSlots` covers uncertainty already
present at the start of a scored suffix. The evaluator resets after one
synchronization window and replays up to that many slots. The proof
allows arbitrary reset schedules, replay lengths and positive recovery
margins. These choices affect only the bound.

The row's `widthPerSec` compares that balance with a receiver allowed
to use any position in the current guard. It adds the difference in
unpaid service to the difference in spare credit. `limitPerSec` prices
each possible command outside the candidate set and adds the history
debit once.

The `confirmed` count uses two extra position limits from the full
offer history and a running estimate of the unpaid reset error.
An offer can qualify through those limits even when the replay still
owes a correction. `pending` counts candidates that neither argument
certifies. The evaluator checks `outside ≤ pending ≤ debitSlots`.
`confirmedCostPerSec` and `confirmedSparePerSec` use the confirmed
commands alone. They can only decrease the charge and increase the
credit, respectively. Both calculations leave timing, clock estimation,
device deadlines and the other decision costs open.

The [timestamp bound](docs/theorems.md#combined-timestamp-window)
allows for host pauses and persistent bias across regime changes.
Reports within one host regime share a noise scale. Work already in
the host queue and new arrivals also share a single backlog cap.
[Applying that cap once](docs/theorems.md#timestamp-error-from-host-pauses)
reduces the combined capture and playback RMS allowance on covered
frames from 5.19 to 4.96 ms in this HiFi example. The calculation
changes the bound on the same playback.

Before adding directed link pauses, the `request header` row has a
`full source` budget of 18,781.15 units/s plus the long-run lower rate
of spare credit. Rounding can consume the extra 199.90 units/s.
Proving savings still requires bounds on the remaining service
charge, probe failures and clock error over the full prior.

With `--windows`, `WindowClaims` checks both receiver attempts with the
full resampling window, including positions that need neighboring blocks.
The first four counts partition observed requests for that speaker.

* `ready` counts issued commands. A retry that finds buffered audio
  counts here, even when the first attempt failed.
* `charged` counts withheld slots for which a required block was still
  absent after its deadline. Each slot uses one block. Each block pays
  for at most its frame count across all requests.
* `excess` counts further requests against a block at that limit.
  The diagnostic `pending` counts requests within `charged` and `excess`
  assigned to an overdue block still waiting for capture handover.
  It adds nothing to the score or the slot total.
* `outside` counts the other withheld slots, including requests that
  fail the clock or timing checks.
* `unseen` counts output slots whose callbacks are still pending when
  the replay stops. They receive no credit. Including them brings the
  total to the number of scored output slots.

The [full-window bound](docs/theorems.md#whole-resampling-windows)
uses the network allowance for `charged`. It checks cached playback
first, then overdue blocks in fully handed-over windows, then blocks
still waiting for handover. An `outside` slot cannot have a first
proposal that passes the clock and timing checks with its full window
inside the deadline prefix, past all its deadlines and within cache
lifetime. The `full window /s`
row estimates the additional credit over the single-block calculation
for the same playback. Actual misses also include device erasures and
additional skips.

A buffer increase can leave a speaker waiting for its new playback time.
`RiseClaims` takes out withheld requests inside those intervals when the
device was on time, then reapplies each block's cap. `overlap` counts
the reduction in `charged` and `removed` counts the reduction in
`excess + outside`. Their sum counts each such request once, including
when two intervals overlap. This changes only how the proof accounts
for a miss. The score still charges the missed sample.

The [joint bound](docs/theorems.md#requests-during-buffer-increases)
pays for these intervals using the controller's limits on buffer
adjustments. `outside rises /s` estimates the remaining cost in a replay.
`after rises with probes /s` shows how much room the bound leaves for
that cost at zero probe outage cost, and separately for probe outages
if the remaining cost vanishes. A probe outage requires an interval
without a timely exchange. One lost ping alone need not cause one.
Both costs draw on the same budget.

`DeadlineBalance` adds up all speakers on **one draw**. Each original
that missed its deadline already costs a full block in the bound, even
if a repair arrived. The row compares two counts with the total of
issued commands, slots explained by delay increases and frames in
those late blocks.

* `output` counts the remaining shortfall against output slots. Compare
  it with `previous`, the cost in slots left after `RiseClaims`.
* `supply` counts the shortfall against the conservative source frame
  count.

`WireBalance` uses the [same delivery bound](docs/theorems.md#how-much-of-the-delivery-bound-covers-withheld-commands)
to cover part of the shortfall even when an original arrived on time.
For example, if forward propagation leaves 4 ms and the other wire
delays use 1 ms, the bound already allows a quarter of the block on a
short route. `onTimeAllowance` sums these fractions in frames across
the room. The remaining `output` enters the controller bound and
`supply` enters the comparison with silence. The receiver never gets
these measurements.

Both shortfalls can be zero even during silence if every original was
late. The bound still pays for those blocks. Read `OutputGaps` and
`Playback` for the actual misses. With a warm-up the rows compare
increments during the scored interval, so requests for earlier blocks
can cross its boundary. The proofs use prefixes from time zero.
The long-run supply shortfall and the [remaining cost of probe
failures](docs/theorems.md#when-both-probe-histories-leave-uncertainty)
still need full-prior estimates.

The `Output continuity` report summarizes how often an entire scored
window played without misses. Run counts and longest gaps are
diagnostics. Two silent samples cost two misses, whether adjacent or
separated. There is no charge for starting or ending a gap. Additional
source skips and repeats still count as misses.

### How well does the music play?

After checking for missed audio, read the `Quality` row before comparing
latency. Each row describes one draw. No audibility threshold is assumed.

* `pairRmsMs` and `pairPeakMs` give the RMS and largest time separation
  between speakers playing the same frame. Each pair contributes the
  duration of the frames it plays together to `pairSeconds`. A silent
  speaker cannot improve these measurements by adding zeroes.
  When there are no shared frames, the evaluator prints `n/a`.
* The existing `roughness` objective charges the squared change in physical
  playback speed divided by the elapsed time between step midpoints. This
  includes the change between continuous steps separated by a mute.

### Which playback tradeoffs does the sweep test?

The eight profiles run the **same controller on the same sampled worlds**.
Each row changes the prices used for decisions and scoring. All five weights
remain symbolic in the proofs. These are example preferences for the
48 kHz experiment, with no claim that they describe listener preferences.
The [initial proposal for admissible weight ratios](#admissible-weight-ratios-initial-proposal)
describes how to compare prices independently of this sweep.

Use `--weights` with a complete JSON object to set all five prices for
the controller, the scorer and the bound evaluator. It replaces the
named sweep. This example reproduces HiFi. Changing `latency` alone
changes the price of mean delay in seconds. Changing `sync` alone
changes the price of the variance of playback times in seconds squared.
Use `--score-as NAME` to evaluate playback under a named objective,
or `--score-as Custom` for the detailed breakdown under `--weights`.
Use `--score-weights JSON` to score under any other five prices without
changing decisions. With neither `--profile` nor `--weights`, this adds
the supplied prices as a controller called `Comparison` and compares all
playbacks under those prices. All prices must be finite and nonnegative.
Very large or small values can put intermediate results outside the
range of the native evaluator's floating-point arithmetic.

```sh
lean/.lake/build/bin/unified-eval --proof-prior --weights \
  '{"sync":50000000,"latency":10,"tracking":100,"roughness":1,"missed":1}' \
  --score-as Custom --warm 20 --history 20 --seconds 20 --drain 3 --seed 901 --runs 1
```

| Profile | Sync | Latency | Tracking | Roughness | Missed |
|---|---:|---:|---:|---:|---:|
| Unit | 1 | 1 | 1 | 1 | 1 |
| HiFi | 50,000,000 | 10 | 100 | 1 | 1 |
| Live | 10,000,000 | 2,000 | 100 | 1 | 1 |
| LipSync | 10,000,000 | 10 | 50,000 | 1 | 1 |
| Monitor | 10,000,000 | 48,000 | 0 | 1 | 1 |
| Video | 10,000,000 | 0 | 9,600,000 | 1 | 1 |
| Smooth | 10,000,000 | 2,000 | 100 | 8,640 | 1 |
| Stage | 10,000,000 | 240,000 | 0 | 1 | 1 |

Unit checks the scoring arithmetic. Equal numerical prices give very
different influence to seconds, squared seconds and sample counts.
For music, check missed audio first, then alignment
and speed variation, before comparing delay. None of the profiles
enforces that ordering. HiFi prices 1 ms
of RMS synchronization error at 50 missed samples per second. With two
speakers playing every frame, this means 2 ms of RMS separation. An
extra 100 ms of common delay costs one missed sample per second in
the latency term alone. These ratios describe the example objective.
They do not establish audibility limits or acceptable loss rates.

The following historical stress tests use a reference cost equal to
240 missed samples per second. This describes an exchange rate in the
objective. It gives neither a measured miss rate nor an acceptable loss
budget. The prices remain fixed when the device block size changes.

* **Monitor** charges for 5 ms of mean latency and ignores the target.
* **Video** charges for 5 ms of RMS target error and ignores absolute latency.
* **Smooth** changes only Live's roughness price. The reference RMS rate
  of speed change is the allowed excursion from unity divided by the
  block duration, or (1/1200) / 0.005 per second.
* **Stage** charges for 1 ms of mean latency. It increases Monitor's
  latency price fivefold and keeps the other four prices fixed.

In the full sweep, compare the five physical measurements across rows.
The evaluator pairs Monitor and Smooth with Live, Video
with LipSync, and Stage with Monitor. It subtracts the measurements
within each seed before calculating the mean change and standard error.
The paired rows use the network importance weights when requested.
Each weighted total uses its own objective, so the totals cannot rank
the profiles. The `--help` output lists the weights used by the binary.

### How low can latency get on a fast link?

For a stage monitor, try 48-frame capture and playback blocks and a
1 ms request lead. The default hardware uses 240 frames and 15 ms.
Both the controller and the bounds receive the same device contract.

```sh
lean/.lake/build/bin/unified-eval --proof-prior --profile Stage \
  --block-frames 48 --lead-us 1000 --net-tilt -3 \
  --seed 1 --runs 12 --history 20 --warm 20 --seconds 20 --drain 3
```

The historical prior has no measured Ethernet class. The negative
tilt samples more low network scores while retaining the full law
through importance weighting. Check the raw `Playback` rows for actual
link quality. `wireMedianMs` and `wireP95Ms` are one-way transit times
for delivered fresh audio packets across both links, before receiver
scheduling. `wireLost` counts losses out of those sends. The controller
sees none of these diagnostics. `playedLatencyMs` divides the latency
objective by covered source duration and is unavailable on silence.
Always read it alongside coverage and missed samples.

### Did the prices favor silence?

Start with the replay. For any prices and at least one speaker,
Lean proves that the current analytic upper bound still covers
the cost of silence. This limitation of the proof tells us nothing
about what the listener prefers or what the controller did.

First check whether the preferences make sense for the application.
At 48 kHz with nominal clocks and unit miss price, one second of
silence costs 48,000. For full coverage with all other costs zero,
Stage reaches that cost at 200 ms mean latency and Video reaches it
at about 70.7 ms RMS error from the target. A 1% miss charge alone
buys 2 ms of Stage latency or about 7.07 ms of Video RMS error.
These are exchange rates implied by the example weights. A listener
who prefers delayed audio to silence beyond these crossings has a
different objective.

The sender also uses the latency crossing as one limit on clock
uncertainty. With the example hardware and weights, this limits Stage
to a 200 ms radius. Monitor's latency crossing is one second, so its
squared clock price binds first. These tests use probe observations.
The controller only learns about delivery and playback through its
local observations and messages.

Use one objective to score playbacks generated with different preferences.
This command replays a difficult path with all eight settings and scores
each using Video's five prices. Run it again with `--score-as Stage` to
see how a change in the objective affects the ranking.

```sh
lean/.lake/build/bin/unified-eval --proof-prior --score-as Video \
  --net-tilt 3 --seed 14 --runs 1 --history 20 --warm 20 --seconds 20 --drain 3
```

The raw `saving` is the cost of muting every actual output slot minus
the cost of the observed playback per second. A positive value favors
playback. `trackingTie` is the tracking price at which that fixed trace
ties silence with the other four prices unchanged. A negative value
means even free tracking would cost too much overall. Zero tracking
error gives no unique crossing. Repricing never changes the decisions.

With `--score-as`, read the `FullTiming` rows even if no setting plays.
The evaluator prices every scored source frame with a separately chosen
delay and no sync, roughness or miss costs. `freeDelay` allows any
nonnegative delay. `earliest` also respects the sampled capture handover,
network arrival bound and first possible output request, allowing one
sample period for interpolation. Late arrivals are capped at the end
of the available history. Each price is an optimistic cost per second.
The individual delays may be impossible to realize together.

* If `earliest` exceeds `silence` on the `speaker=all` row, even this
  relaxation prices full coverage above silence. Partial playback
  could still win. Check each speaker for a single costly link.
* If `earliest` is lower, the test leaves room for full playback.
  A cheaper **observed** playback under identical prices gives stronger
  evidence of a missed opportunity.
* The `FullTiming` field `missedTie` divides this minimum timing bill by
  the actual output slots. `atLeastOneMiss` is the share of scored
  source duration whose minimum timing price per frame reaches one
  miss. Frames and output slots need not correspond one to one.

The [weight comparison](docs/theorems.md#separating-timing-prices-from-missing-audio)
shows how to test a range of latency and tracking prices on the
same draw. A high price for complete source coverage can explain
why some omissions save cost. It leaves open whether the controller
could play more audio and still improve the score.

`Playback` rows use the actual schedules and all five costs.
`missedTie` gives the price of one miss above which this playback
beats silence, holding all other prices fixed. Divide the cost of
the other four objectives by the misses saved relative to silence.
Skipped source frames count as misses, so the denominator can be
smaller than the number of played samples. `missedTieWithPending`
includes the allowance for unfinished speed changes. When playback
saves no misses both fields read `n/a`. Increasing the miss price
alone cannot make that trace cheaper than silence.

With `--score-as`, `SpeakerSaving` separates the benefit of playing
each output from the price of keeping the group in sync. It credits
the misses saved against that speaker's own silent slots and deducts
latency, tracking and roughness, including the allowance for
an unfinished speed change. `GroupSaving` averages these savings,
then subtracts the sync charge once. Its `residual` is the difference
from scoring the whole group directly with the same allowance.

`onlySpeakerLoss` keeps this speaker's recorded playback and counts
every other output as muted. The number of speakers stays fixed and
no pair contributes to sync. A value below `silence` with positive
coverage identifies a way to play some audio at the existing prices.
For two speakers the original pair, either speaker alone and silence
exhaust the ways to keep or mute whole outputs on that trace. For
larger groups the test omits intermediate subsets. It never changes
the network traffic or feeds this hindsight choice to the controller.

With the full sweep, `Observed comparison` checks each seed separately.
It reports a cheaper playback only when its loss plus `pendingCharge`
for unfinished roughness beats the observed loss of the requested
profile. The comparison includes silence at the actual slot count.
The report flags overlapping prices and distinguishes an all-muted
batch from one where playing cost more. These are finite-window
comparisons. Extra time after the drain can still reveal new crossings.

The `Repriced` and `Same objective` lines use the sampling weights.
The latter report paired savings relative to running the controller
with the specified objective. A cheaper alternative on one seed
identifies a missed opportunity on that path. If all tested playbacks
cost more than silence, a better policy may still exist. Choosing a
winner after seeing each path does not give a causal policy.

### Diagnosing forecasts and sender choices

Put `--prior FILE` or `--proof-prior` first. Append `--profile Live` to
select a single row, `--windows` to inspect sender decisions, and
`--trace-levels` to see level changes. With either prior input,
`--warm 0` reports the sender decision count and how much later decisions
could still save on the scored prefix. Add `--windows` to compare playback
to the arrival floor after subtracting misses before capture begins.
The sender treats a remote receiver as blocked when it has no delivery
reports and half its minimum observed round trip exceeds the sync budget.
That blocks the current clock offer. A buffer decision can last long
enough for another probe to succeed. If the usual delivery forecast
predicts miss fraction q, the sender prices the buffer at (1 + q) / 2.
This puts the price halfway between continued rejection and ordinary
delivery. It makes no assumption about the probability of recovery.
If half the configured round-trip floor already exceeds the budget,
the forecast remains one. Neither rule relaxes clock admission.

In `--trace-levels`, `riskChosen` gives the forecast at the chosen delay.
On a blocked row, `r0DeliveryRisk` gives speaker 0's ordinary forecast and
`r0ColdCredit` gives the value per second credited for possible recovery.
The [first-buffer comparison](docs/theorems.md#choosing-the-first-buffer)
explains which decisions this protects. At every decision the sender
credits latency and late tracking in proportion to predicted misses, up
to the miss price. Early tracking still counts. The resulting
`missFactor` multiplies the miss price. The [deadline comparison](docs/theorems.md#pricing-a-predicted-miss)
gives the remaining timing charge for any weights.

The sender uses the minimum observed round trip to estimate the shared
network conditions even before the first jitter report. It multiplies
the log ratio to the population median by a gain derived from the
population variances. Missing measurements give zero evidence. Longer
round trips can lead to more buffering, including at startup. A delay
that proves excessive can take time to drain. Unless the sender allows
a downward jump, each decision reduces the delay by at most the smaller
of `smoothRoom` from the synchronization gate and half the available
speed correction over the round.

The sender discounts the first fill because later rounds can reuse
buffered audio. The `opening fill comparison` row reports the most
that discount could cost per speaker if none of the fill is reused.
The [first buffer comparison](docs/theorems.md#choosing-the-first-buffer)
charges this amount at most once. A poor choice can still cause late
audio or excessive latency for many rounds. Those consequences remain
in the cost of later playback.

The sender uses the log of a measured round trip to estimate network
conditions. The model uses the worse of two endpoint scores. Each score
has mean zero, but their maximum has positive mean. This gives a way
to measure what the sender loses by fixing its intercept at zero.

The [`log RTT` rows](docs/theorems.md#estimating-network-conditions-from-round-trips)
compare estimators given **only the exact propagation round trip**.
Lean bounds the sender's excess mean squared error over the Bayesian
predictor on this input. For `--proof-prior`, the sender's error is
0.156118 squared score units. The best affine estimate achieves
0.153026 and every nonlinear estimate has error at least 0.150945.
The sender therefore has **between 0.003092 and 0.005173** squared
score units to recover from this observation.

The affine estimate is an analysis benchmark. In a trial, using it for
buffer decisions increased startup cost and the benefit after warm-up
depended heavily on a single outage. The sender still uses its original
gain, a measured minimum or the population median, and jitter reports.
The proof retains the discrepancy from exact propagation at every
decision. The effect on playback loss inside those error bands remains
open.

For a remote speaker, the sender mixes the observed fraction of
missed deadlines with a model forecast. It discounts the reports for
the possibility of a path change before a request in the next round.
This uses public mean switch rates for the two hosts, directed link
and shared channel. The sender cannot see the sampled rates. A
switch can leave propagation and queued work intact, so the resulting
prediction is approximate.

The current sender represents the model’s contribution as a whole
number of blocks. It chooses the count that gives the closest weight
to the intended mix. For two buffer choices this minimizes the
rounding error in each speaker’s predicted cost difference.
[The comparison](docs/theorems.md#weight-of-delivery-reports) also
explains why the sender does not infer report age from the duration
of the reported audio.

The `host pause prior` row describes the two host queues. Hosts with
higher pause odds contribute more to the duration forecast. Both
quantities depend on the same hidden host score. The [host pause bound](docs/theorems.md#host-pauses-in-the-delivery-forecast)
limits their direct contribution to a deadline decision. It leaves
errors in the synchronization margin and the rest of the delivery
forecast open.

The `channel prior load` row compares the sender's forecast of radio
congestion with a reference that averages over the channel's own
prior. In the model the channel score is independent of propagation
delays. Measured round trips also include queueing. The sender still
uses the route estimate for both congestion and coupling. Substituting
the reference in the controller made a severe underrun worse in replay.
The [comparison](docs/theorems.md#shared-channel-in-the-delivery-forecast)
limits the change in the deadline forecast while keeping the same
margins, commands and arrivals. Neither row limits the actual number of
missed samples.

The `remote forecast` row shows the weight given to a nominal round
of reports. In a `--trace-levels` row, a negative `timerGain` favors
the issued buffer. If its magnitude exceeds `timerRounding`, rounding
cannot have reversed that preference. An inaccurate prediction can
still cause a bad decision.

In `--windows`, compare `ordered delivery` and `scheduled delivery`
with the observed cost of missing audio. Those two checks use later
arrivals to score the requests the receiver made. The sender cannot
use that hindsight when it chooses a delay.

Use `--trace-levels` to inspect the sender's proposed and chosen
deadlines. Raising the delay requires building a larger buffer.
The sender compares the predicted gain with the estimated cost
of that transition. It limits how fast the buffer can drain.

A speaker can be behind its announced schedule while it is still
building the buffer. The research receiver reports the announced
delay, estimated lag of the next due position and last playback pace
in the newest feedback round. A gap increases the lag without necessarily
making the audio available. These three extra numbers are part of the
Lean algorithm. The current Rust wire format is unchanged.

The sender checks the proposal when a delay would rise from between
two delivery grid points. It estimates what the move would cost from
the reported playhead and pace, then subtracts what the same move
would cost from steady playback at the announced delay. Only that
difference adjusts the original forecast. The correction vanishes
when the starting states agree. A report must match the old delay
for every moving speaker in the round just closing. Otherwise the
sender uses the original forecast.

The motion calculation prices changes in pace and any remaining
delay change in missed samples. A receiver can move toward a new
delay for several rounds. Charging the full cost of reaching each
target in one round made playback worse on six of 64 replays and
improved none. The sender uses the calculation only to correct
the starting state.

During a review, the neighboring delivery estimates give an interval
of forecast savings for the whole group. The sender chooses
the smaller worst-case regret. A tie keeps the old schedule. Either
way the reports enter the next estimate.

In `--trace-levels`, `reviewLow` and `reviewHigh` give those savings
in weighted cost per second across the group. `reviewAccepted=false`
leaves the switch frame unchanged. `stockGainCost` is the difference
between moving and holding from the reported position. `referenceFee`
uses steady playback. Their difference, `feeCorrection`, is added to
`announcedMotion` to give `totalMotion`. The offline
`currentFee` recomputes it using the true timelines and the receiver's
memory at the review. `feeError` is the absolute difference. `errorCap`
uses both the measured state discrepancy and the size of the move.
`moveCap` uses the move alone. `currentChoice` changes only this price
in the original comparison. `reversalCost` reports the extra regret
beyond half the forecast interval. `reversalCap` uses the part of
`errorCap` that exceeds the distance to a change of decision.

The [review bound](docs/theorems.md#acquiring-the-proposed-delay)
separates delivery uncertainty, receiver report error and the remaining
forecast error. At every review at least one proposed delay lands on
the grid. With two speakers at most three of the four deadlines can
lie between grid points. This limits the cost of ambiguity within
the forecast to three quarters of the nominal miss price per speaker.
Only a reversal between `stockAccepted` and `currentChoice` can add to
that allowance. A price correction can change the cost of an action
even when it leaves the decision alone. In the [64 replays](docs/theorems.md#what-does-receiver-feedback-change)
the correction left playback unchanged. Repricing with the true
receiver state would have reversed three of 16 reviews.

A destination between grid points can only be a small downward step.
Using this fact bounds the combined uncertainty and report error
more closely than adding their separate worst cases. On the example
hardware the uniform allowance falls from 1.15 to about 0.95 times
the nominal miss price per unit of exposure. The gap between the
forecast and actual playback remains open. This allowance alone
cannot certify savings over silence.

The [receiver calculation](docs/theorems.md#overlap-between-delivery-and-refill)
counts each silent output once even when the audio is late and the
timing guard rejects the slot during a refill. The earlier experiment
that credited predicted overlap made four of 64 replay scores worse
and improved none. That credit remains disabled.

With `--windows --trace-levels`, the next packet tests one part of
that prediction. `deliveryShift` tells you how much the benefit of
switching would change if the model knew which deadlines the packet
would meet. The sender's reports and both commands stay fixed. Add
the shift to `timerGain`. If the preferred command changes, the size
of the revised gain is `deliveryRegret`. Otherwise the charge is zero.
Ties keep the issued command. `missedSwitch` counts only the cost of
overlooking a benefit from switching. The [delivery bound](docs/theorems.md#when-a-delivery-prediction-changes-the-decision)
uses that last quantity. These are replay diagnostics in weighted cost
per speaker-second. An unresolved receipt has no score.

At a timer commitment, `reviewLo` and `reviewHi` bound the gain of
the proposed buffer from the sender's perspective. Keep the forecast
of later rounds fixed and let the coming round's packets and requests
vary. For each speaker, anything eligible at the shorter deadline is
also eligible at the longer one. The sender can therefore compute
both limits before the round starts. With `--windows`, compare them
with `callbackReview` after the round resolves.

If both limits favor the same command, no eligible delivery pattern
can make the other one better in this comparison. Otherwise
`reviewRobust` gives the smaller worst-case loss of the two choices.
`reviewSignGap` is the extra worst-case loss for following the sign
of `reviewGain`, keeping the issued buffer on a tie. Both are weighted
costs per speaker-second. The [two-deadline bound](docs/theorems.md#what-the-sender-can-rule-out)
leaves the actual effect on future playback open.

For a complete round, `--windows --trace-levels` also reports the
cost of choosing the wrong sign with later values held fixed.
`emptyReview` prices the two commands with no usable blocks.
`forecastNet` is the extra value the timer expects from usable blocks.
`eligibleNet` uses the packets and qualifying requests on the replay.
When the limits straddle zero, `serviceRank` adds the forecast to
`emptyReview`. Otherwise the limits settle the choice. A positive
rank favors changing the buffer.

`serviceRegret` is the amount a sender who saw the coming round in
advance could have gained over that ranking. A perfect forecast of
the **mean** can still lose on an individual draw. The [Lean
comparison](docs/theorems.md#how-much-of-the-forecast-error-can-the-sender-avoid)
separates these two effects in expectation. These diagnostics leave
playback unchanged.

Compare `rawScore + fee` with `groupSilence` for the whole group.
The earlier `nominalSilence` field is per speaker. `deferredFill`
is the amount restored in the window accounting to cover the full
transition. The [sender comparison](docs/theorems.md#recovering-from-a-stalled-deadline)
explains why a forecast win can still lose on actual playback.

Use `--price-epoch N` to test a single noninitial timer commitment.
The alternative keeps the descent limit and takes the joint proposal
before switching fees. Both runs use the same world and resume normal
control after that event. In `EpochPrice`, `predictedPerSpeakerSec`
compares the feasible commands using the sender's forecast plus the
ordinary switching charge. A positive value favors the proposal.
`gainPerSec` uses all five realized costs over the scored window.
The forecast and realized average can cover different lengths of time.
For a visited decision, `altMissedPct` counts muted and skipped
samples against output slots across speakers. `altLongestSlots` is
the longest mute on any speaker.
Read `altPairRmsMs` together with `altPairSeconds` since synchronization
is scored only where speakers play together.
Include unchanged and absent decisions with zero gain in averages.

Use `--price-epochs FIRST LAST` to compare **when** to make one
change. Both endpoints are included. Each replay starts from the
same sampled world and changes just its own timer. For example,

```sh
lean/.lake/build/bin/unified-eval --proof-prior --profile LipSync \
  --seed 2 --runs 1 --history 0 --warm 0 --seconds 52 --drain 3 \
  --price-epochs 1 4
```

`EpochWait` reports a signed `mark` per speaker-second over the common
window. It caps each playback score at the physical miss rate and
limits the difference to one round of missed audio. `overlap` is the
positive saving also available by waiting for a later proposal.
`incremental` keeps the rest, including the full downside of a bad
mark. In `WaitPrice`, `separate` adds the original positive marks and
`peak` adds the positive increments. The latter equals the best
single saving on that draw, including the option of doing nothing.
`low` and `high` allow for unresolved roughness. This is a hindsight
diagnostic. The [proof](docs/theorems.md#pricing-a-single-change-across-timers)
retains the error of using these replays to price the live decisions.

To see why a buffer change looked worthwhile, read across a row of
`EpochPrice`. The unit is weighted cost saved per speaker per second
of one decision round. Positive numbers favor the proposal.

| Calculation | Sender forecast | On-time packets | On-time packets and eligible audio requests |
| --- | --- | --- | --- |
| First round including the move | `predictedPerSpeakerSec` | `receiptGain` | `callbackGain` |
| Include the frozen continuation | `reviewGain` | `receiptReview` | `callbackReview` |
| Most favorable possible later value | `forecastCeiling` | `receiptCeiling` | `callbackCeiling` |

Both replays keep the commands, timing prices and move charge fixed.
A timely packet can still be useless. The speaker must have the block
in its cache when it requests audio, pass the clock and timestamp checks,
have a capture reference and still have time to play. The request may
use the one block of time reserved in the packet deadline. These checks
are necessary for use within those deadlines. Playback also needs a
feasible position, speed and resampling window.

```text
callbackGain = unavailableGain + addedService − lostService + sharedTiming
```

Start with the gain if neither command could use any block. Add the net
value of newly available blocks, subtract the value lost, then account
for the timing price change on blocks available to both. Each replay
uses the original run. The sender never sees the future observations.
An incomplete round or pending test can leave a result `unresolved`.

A negative `callbackCeiling` means that even perfect knowledge of later
values cannot justify the proposal within this comparison. The ceilings
and the two replayed review values are clipped at the nominal miss price
in both directions. `minCallbackShortfallPerSec` shows how much positive
gain in the **whole scored window** remains unexplained after granting
that maximum credit. `minReviewShortfallPerSec` uses packets alone.
Both use the clipped playback difference. A later opportunity can count
toward both interventions on one draw, so do not add their gains.
The [timer comparison](docs/theorems.md#pricing-the-option-to-wait)
accounts for the opportunity to act later.

With `--windows --trace-levels`, `higherCount` gives the number of
shared grid deadlines strictly above every issued delay. The alternative
can be higher even while the live command is draining. Index zero
keeps the issued command. The comparison uses the spread about the
actual mean delay, so two identical fractional delays have zero spread.

* `higherPick` maximizes the sender's forecast after timing and motion
  costs. `higherPred` is its predicted saving per speaker-second.
* `higherEntry` is the smallest extra timing and motion cost of an
  increase. `higherAtRisk` is the forecast cost of unavailable blocks
  at the issued delays. If entry costs more, even perfect service
  at a higher delay cannot pay for the move under that forecast.
  `higherRecent` lists each speaker's current reporting window count.
* `higherBest` and `higherNet` repeat the search with the fractions
  of eligible requests observed on the original run. `higherRegret`
  is the extra saving over the forecast choice. A pending test at
  the largest deadline leaves the round unresolved.
* `higherObserved` reprices unavailable blocks at the issued delays.
  `higherFailed` counts failed speaker-block tests. `higherFirstMiss`
  gives the first block offset with a failure at any speaker, starting
  at zero. It equals `higherBlocks` if all tests pass. These tests
  concern cached requests. Actual missed output samples appear in
  `OutputGaps`.
* At `higherBest`, compare the forecast and replay service savings
  (`higherExpectedCredit` and `higherActualCredit`) with the extra
  timing and motion cost (`higherRequired`).
* `higherUp` and `higherDown` are the largest positive and negative
  corrections to a forecast saving, both reported as magnitudes.
  Their sum, `higherSpan`, bounds `higherRegret`. Lean proves that
  this span is at most the larger of `higherAtRisk` and `higherObserved`.
  `higherCeiling` bounds the clipped replay saving using only
  `higherPred` and the upward correction.
* `shortBest` and `shortNet` repeat the replay after withholding credit
  for blocks first received beyond `--transit-us`. A timely repair
  counts. `tailEligible` counts those later blocks still usable at the
  largest deadline. `tailCap` prices each once. `tailRegret` is the
  saving lost by using `shortBest` under the full clipped replay score.
  Both rankings use hindsight. Changing this cutoff leaves playback alone.
* `higherGrossBest` and `higherGross` ignore the change in motion
  cost. Subtracting `higherMove` gives `higherAtGross`, the saving
  at that same deadline after pricing the transition and retained delay.

The [Lean comparison](docs/theorems.md#higher-deadlines-during-a-descent)
separates avoidable forecast error from the advantage of seeing future
arrivals. In [64 fourth-review replays](docs/theorems.md#does-a-higher-deadline-improve-playback),
the extra search using the sender's forecast proposed nine increases.
Four lowered actual playback cost and five raised it. The search
remains a diagnostic. The effect on subsequent playback still needs a
full-prior bound.

These comparisons hold delivery and callback evidence fixed. To measure
all five playback costs, use `--price-higher N J` to replay grid index
`J` at epoch `N`. The fork keeps the issued command if the deadline
is too low. A deadline chosen after seeing the round uses hindsight.

The [late receipt bound](docs/theorems.md#how-much-do-late-receipts-change-a-deadline)
compares two decisions made from the same sender memory. One optimizes
the expected replay score with all receipts, the other with only early
receipts. The `timer receipt tail` line bounds this part of the decision
error per unit of exposure. Predicting the early receipts and accounting
for the effects on subsequent playback remain open.

Use `--price-rise N` to test a small increase to a held schedule, or
`--price-admission B R` to reverse the admission decision for
the host of speaker `R` at capture block `B`. Only that handover's
ready bit changes. Later decisions use the observations they receive
in each replay. The five `gain` fields on `AdmissionPrice` sum to the
change in weighted cost per second over the whole scored window.
Positive gains favor reversing the decision. `radiusMs` is the sender's
admission estimate. `intervalMs` gives the distance from its estimated
clock offset to the farther edge of the interval allowed by returned
probes and later timestamped packets from that host. Only the offline
check uses both clocks to compute `offsetErrorMs`. These replays test
individual choices on one draw.

Use `--price-recovery-at B` to let the sender choose a single host at
handover `B`, or `--price-recovery` to repeat the choice at every
handover, including warm-up. Every speaker must be remote and have a
fresh, in-range clock estimate that the current controller declines.
The sender considers only hosts with an audio packet already scheduled.
For each speaker it checks whether the announced delay covers the clock
radius and the device's startup allowance. If so, it prices latency and
target tracking together at that delay under a common timing error.
Otherwise it forecasts zero saving. A single ready bit affects every
speaker on a host, so the sender sums their signed savings and releases
the host with the largest positive total. A release changes only the
ready bit in that host's audio headers.

`RecoveryPrice` reports the first choice and counts changed handovers
through the requested drain, including warm-up. `firstSavingPerSec`
sums the forecast over speakers at the chosen host. `gainPerSec`
averages the realized improvement over all speakers and the whole
score window. An earlier release can still be playing when the
sender chooses again. The replay charges
all five costs, including synchronization on any overlapping frames.
The default controller keeps its original clock limit.

The [recovery comparison](docs/theorems.md#releasing-one-host-when-all-clock-offers-decline)
includes feasible releases the forecast declined. The `recovery forecast cap`
row bounds the predicted saving per unit exposure. A zero cap means
the rule always holds at those settings. A missed opportunity can still
appear in the posterior error term. Neither the forecast nor a single
replay establishes an improvement under the full prior.

The window report compares the sender's preferred common deadline with
the one it would choose if timing accrued only on delivery for all
receivers. It reports the share of scored blocks whose preferred
deadline changes and the price difference under both the forecast and
later arrivals. These figures describe deadline prices. Only the actual
controller produces the playback measurements. The window report separates
the change from forecasts to reports at the same prices (`priced prior`)
from the signed adjustment back to raw misses (`restored timing`). Only
the first term is bounded by the prior cap.

With `--limits-only`, the evaluator reports the [capture and tracking
floor](docs/theorems.md#capture-and-tracking), [clipping terms](docs/theorems.md#how-much-can-clipping-hide)
and [playback timing charges](docs/theorems.md#pricing-the-playback-guard).
The [capture and transit line](docs/theorems.md#capture-and-network-transit)
prices forward propagation to remote speakers. It shares the miss budget
with the wait for a complete source block. The [device lead lines](docs/theorems.md#device-request-lead)
also account for the time between a device asking for a block and playing
it. They deduct the credit that late requests can erase. This lower bound
applies on the same horizons as the accumulated Bellman losses.
The [late tracking line](docs/theorems.md#tracking-on-long-forward-paths)
charges long paths where even the earliest playback would overshoot
a low target. This works even with zero latency weight. The
`Bellman tracking price layers` row shows how much of the miss budget
can be charged at shorter delays. It compares the mean fraction of the
budget forced by propagation with the probability bound for reaching
the full price. The number of increments is `--cdf-pairs` plus one.

These comparisons let the policy skip its most expensive frames.
Their charges can overlap, so the evaluator takes the larger lower
bound. Add `--static-runs N` to sample the forward delay with and
without the same cap and count how often it reaches the full tracking
threshold. These estimates include links the controller rejects.

The Bellman output line compares a uniform charge per step with the
sum of two charges. The first covers mutes and speed changes
across a mute. The second covers speed changes on three consecutive
plays. These are the prices before credit for covered frames.
The latency line shows the sender's command limit and how the receiver's
playback guard converts it to a delay in true time. With a positive latency
weight and zero tracking weight, the limit is the last grid deadline
affordable at one speaker's miss price. At the Stage weights a 200 ms
delay costs as much as silence. The last affordable grid point is 192.2 ms.
The [proof](docs/theorems.md#pricing-the-playback-guard) caps every delay
and the common sync reference together. This can only bring them closer.
The limit survives holding an old command and changing it gradually.
With positive tracking weight the proposal bound depends on the target,
so the uniform limit across all targets stays at the configured horizon.

The coordination line bounds how far the sender's chosen delays can
spread by comparing the alternatives of giving all speakers the same
deadline. A common buffer increase adds latency. For synchronization,
the [proof](docs/theorems.md#pricing-the-playback-guard) measures the
spread around one midpoint on the sender clock before converting to
true time. This keeps the shared delay out of the sync charge even
when the sender clock drifts. Each receiver still pays for its own
timing uncertainty, playback gate and interpolation.

The Bellman sync line compares that estimate with an interval based on
the earliest possible playback. Interpolation can advance a frame by
at most one output period, so only the late end needs the fixed clock
allowance. Both calculations use one common center for the whole group
and charge for drift and timestamps. The lower group cost enters the bound.
The Bellman clock line shows how much of the fixed allowance is
reserved for skipped frames and how much can be deducted using the
population distribution of one-way propagation delays. The
`Bellman smaller share` line bounds the mean fraction of a round trip
spent in its shorter direction. It shows the
[combined estimate](docs/theorems.md#pricing-the-playback-guard)
and the estimate using RMS alone. The receiver has no access to either
realized delay.

The `Bellman clock deduction` line reports savings in squared
milliseconds. The proof takes the larger of the grid and moment
estimates. When the base round trip alone prevents playback, the
excluded term credits only the remaining clock allowance. The
missed samples still cost their full price. These changes affect the
bound only.

The [probe budget](docs/theorems.md#pricing-the-receivers-clock-correction)
shows how much clock uncertainty the silence comparison can tolerate
if the command forecast costs zero. With `--windows`, the probe cost
uses actual returned timestamps and the estimated command cost. Its
clock RMS measures uncertainty on covered frames. The pair RMS in the
playback report measures the desynchronization that actually occurred.

The [sender probe calculation](docs/theorems.md#pricing-the-senders-probe-history)
uses the reference time the receiver accepted. It looks for a fast
round trip in each part of the preceding clock history. The
`SenderProbes` row shows the resulting RMS allowance and how much
covered audio per second paid the full clock cap. Missing history
at startup can fill that allowance. A silent speaker contributes zero
here, so read `OutputGaps` and `Quality` alongside it. The proof uses the
cheapest valid timing bound and credits issued playback separately.
The reported limit on sender RMS assumes a specified issue rate.

[`ReceiverProbes`](docs/theorems.md#when-both-probe-histories-leave-uncertainty)
checks the same playback from the receiver's timestamps. A missing
sender probe can be harmless when the receiver already has a narrow
interval for the clock offset. Each field averages over speakers and
weights source frames by duration. Unplayed frames contribute zero.

* `rawMs2` uses the receiver's local clock interval. The first reply
  supplies both edges. Further replies can improve both. A ping, sync
  message or audio packet from the sender can raise the lower edge.
  Even a repair carries the time of transmission.
* `directedMs2` accounts for the minimum travel time in each direction
  and how fast the two clocks can drift apart on this draw. Only the
  offline check sees those path and oscillator parameters.
* `excessMs2` deducts the path allowance already in the bound, with a
  minimum of zero on **each frame**. It caps the extra squared error
  that failed probes can cost in this window.
* `sync` prices the tightened interval with the capture, device and
  controller allowances. The realized synchronization score is in
  `Playback`.

`JointProbes` checks which speakers played **the same source frame**.
For example, in a room with three speakers, a frame heard by only one
has zero synchronization cost. If two play it, only their pair counts.
The other speaker's missed samples still count in full.

* `directedMs2` weights the clock energy by the fraction of speakers
  playing each frame and uses zero when there is no pair.
* `excessMs2` deducts the combined path allowance of those speakers
  once per frame. Unused allowance on one speaker can cover another
  on that frame. It cannot be carried over to the next frame.
* `reductionMs2` is the decrease from `ReceiverProbes.excessMs2`.
  Both are finite-window estimates of upper bounds on the residual.
  Check `OutputGaps` alongside them since a silent room has no pairs.

[`GuardProbes`](docs/theorems.md#the-sync-guard-and-the-path-mean)
checks the bound that includes the receiver's synchronization tolerance.
It reports two caps on the extra squared clock error in ms².

* `pairedMs2` sums the individual excesses on frames with at least two
  listeners, averaged over speakers and time.
* `guardedMs2` also checks how much of the full path allowance the
  listeners used together. It takes the smaller cap on each frame.
* `reductionMs2` measures the decrease in this allowance. Playback,
  missed samples and the synchronization score stay the same.

The [delivery bound](docs/theorems.md#from-packet-delivery-to-clock-error)
uses a signed round-trip reading. A fast peer can report a wait
slightly longer than the sender's elapsed time. Lean proves that the
research estimator accepts every such reading consistent with the
clock bounds when the other checks pass. It applies a floor only to
the published round trip. The current Rust estimator still rejects
negative readings.
The `probe delivery sum` row uses one capture block as an example budget
for the two deliveries. Its packet share is the fraction of the extra
clock allowance that the comparison can afford at the stated issue rate.
Both the actual share and the issue rate still need full-prior estimates.

The [`shared propagation` row](docs/theorems.md#successive-probe-deadlines)
shows how much the clock bound improves when both directions take
time. For example, a 6 ms outward trip and a 4 ms return trip put the
midpoint 1 ms from the true offset, assuming perfect clocks and no
other delays. Half the round trip alone would allow 5 ms. The proof
averages this effect over the full prior. The receiver still sees only
local readings and messages.

The `excluded paths` row accounts for remote speakers whose base round
trip is so long that the sender can never admit them. They contribute
zero synchronization error and one miss per silent output. The row
gives a lower bound on the probability of such paths and deducts only
the part of the clock allowance left after the shared propagation
calculation. A single rejected handover does not imply that the path
is excluded.

The `directional clock` row compares that calculation with a second
bound on the same error. The second bound uses the difference between
the two directions, plus the uncertainty from testing a finite list
of deadlines. The grid intercept includes the case where the base
round trip exceeds the last deadline. For each speaker the proof keeps
the smaller bound. The two deductions above are already included in
the first bound and cannot be taken again.

The `clock mixed terms` row shows how the proof uses the mean
round trip and the expected imbalance between directions. Squaring
the clock error gives products with the fixed grid allowance. For
these products the mean delay can be much smaller than its RMS value.
The [calculation](docs/theorems.md#successive-probe-deadlines) allows
longer trips to have a wider range of directional splits. In the HiFi
example this reduces the known clock term from 23.30 to 17.99 ms².
The reported reduction in sync cost assumes zero remaining clock
error. It measures a change in the bound on the same playback.

The [`guard mixed` row](docs/theorems.md#the-sync-guard-and-the-path-mean)
uses that same mean for the product of a fixed receiver tolerance
and the path error. In HiFi the synchronization charge at zero
remaining clock excess falls from 13,264.28 to 12,510.57 units/s.
The row also reports the multiplier on excess squared error, 3.236
in this example. The proof keeps the earlier charge whenever it is
lower. Only the analysis uses the path distribution.

The `probe deadlines` row prices a sequence of longer waits. A reply
that misses the first deadline can still meet the next one. The
known cost uses the smaller of the two path bounds for each speaker.
If the base round trip fits a deadline, the cost of failed exchanges
at that deadline stays in the packet term.
The reported margin sets this term and the remaining receiver costs
to zero. A positive margin shows how much room the proof has left.
Actual savings still require bounds on both costs. These deadlines
only affect the analysis.

The [`probe draws` row](docs/theorems.md#repeated-probe-attempts)
counts how many exchanges fit at each deadline. It bounds the cost
of seeing an extreme random draw in every attempt. An attempt counts
the ping and, if its draws stay within budget, the first eligible
reply. The calculation counts overlapping extreme draws on a single
packet once. Other packets sent before the deadline add no charge. The fixed and
adjusted columns use a common threshold and a threshold per deadline,
respectively. Raising a threshold reduces this charge while leaving
more failures in the unresolved term. A single shared delay can still
spoil every exchange. The margin assumes zero cost for those remaining
failures and for the outstanding receiver requests.

With `--windows`, the [first-cover calculation](lean/Unisono/Bellman/Readout.lean)
uses the delay estimate at the accepted right endpoint of each source
frame's first crossing. Estimated spread measures how much those estimates
differ from their mean among the speakers playing that frame. Error measures
the difference between each estimate and its actual crossing delay. Both
RMS values use all speakers and the full scored duration, with zero on
uncovered frames. The controller never observes the actual crossing delay.

The three timing charges use the error on the same frame as the estimate.
Their full-prior rates enter `excess_le_settled_readout` and
`Reserved.readout_savings_le`. The [receiver proof](lean/Unisono/Bellman/Receiver.lean)
uses the same accepted position to price speed limits and retries after
a gap. `Readout.estimation_error` splits the expected squared error at a
fixed source frame into uncertainty given the local request history,
loss from compressing that history into state, loss from reducing the
state to the delay estimate, and error in that estimate given its value
and slot. All three conditional means benchmark the same selected slot
offline. The simulator measures the total error. A positive margin on a
sampled window does not establish savings over the full prior.

With `--windows`, [`CrossingBalance`](docs/theorems.md#paying-for-timing-on-each-source-frame)
compares that timing charge with the value of playing each source frame.
Each speaker earns credit once, reduced to allow for playback faster
than the source. The row reports both the timing cost above this credit
and the credit left over. Lean uses both on the same horizon to bound
the controller's cost and the accumulated Bellman losses. The sign of
the long-run saving under the full prior remains open. Use `Playback`
and `OutputGaps` for the actual loss and missed samples in the window.

[`ServiceReserve`](docs/theorems.md#from-timely-delivery-to-playback)
connects the network calculation to the same timing charges. It asks
how many timely output slots had a fresh clock and the reference audio
in cache, then checks which of those slots the receiver was guaranteed
to play. A symbolic share of playback credit pays for delivery and the
rest pays for timing. The share is a proof parameter. It changes no
playback decision or objective weight. The remaining errors are the
timing cost above that allowance and the cost of slots the feedback
test could not confirm. Lean proves that the initial wait contributes
zero to the long-run slot error. Later gaps still cost missed samples.

The `paired timing /s` line measures synchronization on frames heard by
both speakers of each pair. An equal clock error at both cancels. The
signed interaction between the predicted difference and its error can
either raise or lower the score. The [pairwise proof](docs/theorems.md#synchronization-from-two-local-readings)
bounds this interaction using the part of the error predictable from the
readings. The simulator uses the whole error for its conservative estimate.
Neither receiver sees the other speaker's readings.

The `request comparison /s` margins subtract timing, roughness, skipped
frames and callback losses from the same estimated credit. They use
different timing estimates for the same controller. The margins combine
finite observations with long-run charges, so they can exceed the
savings actually observed on a particular window. The rate of eligible
requests over the full prior remains open.

The tracking line reports the full playback interval, the minimum
allowance for skipped frames and the RMS radius before read errors.
It uses the target moments at capture only when the radius decreases
and the minimum allowance still pays for a skip.
The long-run comparison keeps the smallest valid upper bound. It
checks replay, timing, carried pace and the bounds that account for
skipped frames together with [clock uncertainty at playback](docs/theorems.md#which-probes-cover-playback).
Every one of these bounds still permits silence. The ratio to the
floor measures the gap between the formulas. The
[joint playback comparison](docs/theorems.md#crediting-actual-playback)
also credits accepted output slots and pays for skips at restarts.
On simulated draws, `joint playback estimate` uses each controller's own
prices, including when `--score-as` changes the separate playback report.
Its debit includes the other four costs and the pending roughness
allowance. Signed savings are averaged before making any comparison
to silence. The full-prior margin is still unknown. The evaluator uses
finite histories, time grids and `Float` arithmetic. A short run checks
behavior. Its observed costs and ratios are estimates, and do not certify
a bound over the whole prior.

## What Lean checks

| Entry point | Scope |
|---|---|
| [Research](lean/Unisono/Research.lean) | `UnifiedWorld`, the [adaptive solution](lean/Unisono/Solutions/Adaptive/UnifiedTightAlgorithm.lean), and comparisons under `unifiedMeasure` |
| [Production](lean/Unisono/Production.lean) | Properties of the Aeneas translation of `unisono-core` and its Lean event harness |
| [Components](lean/Unisono/Components.lean) | Individual results on clocks, estimators, buffering, and regulation under their stated assumptions |
| [Audit](lean/Unisono/Audit.lean) | Checks axiom dependencies across the three groups and verifies the key declarations are present |

The [Bellman comparison](lean/Unisono/Bellman/Settlement.lean) bounds
long-run excess cost using a finite sum of decision losses at each horizon,
an initial policy restriction, and the cost above a comparison cap.
[Overflow](lean/Unisono/Bellman/Overflow.lean) bounds that last term and
proves that it vanishes as the cap rises after the horizon limit.
The [receiver](lean/Unisono/Bellman/Receiver.lean) keeps the last
commanded pace across callback boundaries and gaps. It limits each change using the
[quadratic regulator](docs/theorems.md#wander-and-playback-roughness).
[Lean bounds physical speed changes](lean/Unisono/Bellman/Pace.lean)
over the full prior, including late device callbacks. The Bellman
comparison accounts for a change once both speeds are known. It still
needs bounds on the consequences of the decision for future playback. The
[forecast bound](lean/Unisono/Bellman/Forecast.lean) prices sender decisions
using the difference between two continuations. Its mean-square benchmark
is the conditional expectation given the sender's history. A
[receiver lower bound](docs/theorems.md#late-callbacks) prices misses forced
by callback jitter for every competing policy under the supplied law.
Bounding the controller's errors tightly enough to certify a useful
networked gap remains open. The [proof guide](docs/theorems.md) explains the assumptions and
links to the [specification](docs/specification.pdf).

`just rust-integration` runs the shipped Rust network and playback engines
on scripted clocks and links. These fixtures cover wire behavior and audio
regressions. Use `unified-eval` for simulation under the supplied prior.

## Repository map

| Directory | Purpose |
|---|---|
| [crates/unisono-core](crates/unisono-core) | Packet codecs, sender, receiver, clock estimation, and playback regulation |
| [crates/unisono-runtime](crates/unisono-runtime) | Network and audio threads, rings, retransmissions, and the latency schedule |
| [crates/unisono-dsp](crates/unisono-dsp) | Resampling, sample formats, fades, and concealment |
| [crates/unisono-sim](crates/unisono-sim) | Rust integration tests and reproducible impairment fixtures |
| [lean/Unisono/Spec](lean/Unisono/Spec) | Event semantics, coded transport, objectives, stochastic processes, and `UnifiedWorld` |
| [lean/Unisono/Bellman](lean/Unisono/Bellman) | Policy comparison, Bayesian prediction, and finite decision cutoffs |
| [lean/Unisono/Solutions/Adaptive](lean/Unisono/Solutions/Adaptive) | Shared computational kernels, controller, and proofs |
| [docs](docs) | Specification, proof guide, protocol, and design notes |
| [tools](tools) | Lean wrappers, translation, machine-code checks, and test tooling |

## Checking

The main tools are Rust via [rustup](https://rustup.rs), [just](https://just.systems),
Lean via [elan](https://github.com/leanprover/elan), and [opam](https://opam.ocaml.org).
Run `just proof-tools` to prepare [Aeneas](https://github.com/AeneasVerif/aeneas)
and `tools/lean-build.sh --lake exe cache get` for the mathlib cache. Use
the [locked Lean wrappers](CONTRIBUTING.md) in this checkout.

| Command | Checks |
|---|---|
| `just test` | Rust workspace, concurrency tests, and integration harness |
| `just prove` | Regenerate the core translation as needed, build all three Lean groups and audit them |
| `just translation-check` | Compare translated functions with Rust on matching inputs |
| `just unified-eval-check` | Native evaluator self-tests and a short sweep |
| `just check` | Full suite, including formatting, linting, cross-target builds, machine-code inspection, and PDF checks |

Full checks also need the cross-compilation targets in the [justfile](justfile),
PipeWire and ALSA development files, LaTeX, `latexmk`, and `pdfinfo`.
See [Contributing](CONTRIBUTING.md) and the [design principles](PRINCIPLES.md).

## Licence

Unisono is licensed under the [GNU Affero General Public License, version 3 only](LICENSE)
(`AGPL-3.0-only`). This includes the Rust code, Lean sources, documentation, and tools.
