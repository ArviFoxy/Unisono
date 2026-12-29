# unisono

Unisono streams uncompressed PCM audio over UDP from one sender to multiple
speakers. Each receiver has its own clock. The goal is to play the same sample
at the same time while keeping latency, speed changes, gaps, and breaks low.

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
the risk of missed samples and interruptions. Slowing one speaker to
build up its buffer can put it out of sync. Slowing all speakers together
adds delay for everyone and can move playback away from the target
latency. Roughness penalizes how rapidly playback speed changes.

**Estimation** gives the controller the information it needs to make
those tradeoffs. Each host uses local timestamps and received messages
to estimate clock offset and drift, when the audio device will play a
sample, and the likelihood that a packet will arrive in time.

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

The [six objective weights](lean/Unisono/Spec/Objectives.lean) remain
symbolic. The simulator also accepts weights outside the target.

Multiplying all six prices by the same positive factor preserves the
ranking of playbacks. At nominal sample rate `f`, take nonnegative
weights `c` with `M = f × c.missed > 0`. Use the cost of one second
of missed audio at that rate as the unit. This leaves five ratios.

| Ratio | Definition | Listening tradeoff |
|---|---|---|
| B | `c.discontinuities / M` | Extra seconds of missed audio equivalent to one interruption, beyond its duration |
| L | `c.latency × ℓ / M` | Cost of `ℓ` seconds of extra mean delay |
| T | `c.tracking × e² / M` | Cost of `e` seconds RMS error relative to the target latency |
| S | `c.sync × s² / M` | Cost of `s` seconds RMS spread of playback times across speakers |
| W | `c.roughness × a² / M` | Cost of an RMS playback speed derivative of `a` per second |

The positive reference magnitudes `ℓ, e, s, a` are preference parameters.
The [example profiles](#which-playback-tradeoffs-does-the-sweep-test)
do not determine them. At full coverage, tracking includes both the
group’s error relative to the target and the spread across speakers.
For two speakers, `s` is half their RMS separation.

Consider a gap of `g > 0` seconds with one interruption and no extra
skips. Repeating it every `H` seconds costs `(g + B) / H` relative to
continuous silence at the nominal rate, counting only misses and breaks.
Use two reference intervals, one for rare gaps and one for frequent gaps.

```text
p_low  = (g + B) / H_long
p_high = (g + B) / H_short

0 < B_min ≤ B ≤ B_max
p_low ≤ L + T
max(p_low, L) ≤ S
max(p_low, L) ≤ W
L + T + S + W ≤ p_high
```

The upper bound makes all four reference costs together no more expensive
than frequent gaps. At the chosen magnitudes, desynchronization and rapid
speed changes each cost at least as much as extra delay. The lower bounds
keep those costs and the combined timing price meaningful even against
rare gaps. Low-latency playback can set `T = 0`, lip-sync playback can set
`L = 0`, and a mix can price both.

For fixed references these are linear inequalities in weight ratios.
They define a **projective polytope**. One way to leave room for a
five-dimensional interior is to choose `0 < B_min < B_max`,
`H_short > g + B_max` and `H_long > 3 × H_short`. The factor three
comes from the three lower bounds on `L + T`, `S` and `W`. The gap
intervals express tradeoffs. They set no acceptable interruption rate
and make no guarantee about the controller’s performance.

**Example of partial coverage.** For a callback of `n > 2` samples, the
[receiver proof](lean/Unisono/Bellman/Preferences.lean) allows at most
one new run of playback commands when `f × B ≥ n − 1`. If this boundary
cuts through the target, keep both sides. Below it the proof allows
more starts, each at a lower break price. We can [combine the two
bounds](docs/theorems.md#interruption-cost-across-weight-ratios) to
cover the interruption cost across the target. The overall gap remains open.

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
for each weight profile. It also bounds [static propagation error](docs/theorems.md#static-propagation-error).
The `splitCap` input limits the standard deviation of the log odds of
the forward share of a round trip. Any positive value is valid. The
sender uses the observed delay interval without reading this input.
The `Bellman admission` row shows the sender's [clock uncertainty limit](docs/theorems.md#clock-correction-on-played-frames)
in milliseconds. The same cutoff applies to all remote speakers.
A peer can still play an older command even if its latest offer is
declined. The overlap row shows the resulting range of predicted
savings and the worst regret at the cutoff. `--sync-risk NUM DEN`
sets the offered speaker's modeled mean square per squared radius.
The evaluator uses the historical multiplier when the option is omitted.
Read the propagation miss bound alongside the timing bound. A smaller
radius limits clock error but can also prevent useful playback.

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

`Bellman callback output` uses the maximum number of breaks per
device callback. `Bellman run output` also uses the first deadline
in each callback. Even the smallest of the four fully evaluated upper
bounds is at least twice the cost of silence.

`Bellman coverage` prices [actual muted outputs](docs/theorems.md#pricing-muted-outputs)
and limits restart skips using the source advance left after playback.
It reports the fixed cost per second, the additional cost per muted
slot and the mute rate that would suffice to beat silence. A rate of
`none` means the fixed cost already exhausts the budget. The full-prior
mute rate is still open. The threshold says nothing about audibility.

`Bellman command budget` [prices each predicted stop once](docs/theorems.md#what-the-receiver-can-forecast).
It reports the fixed charge and how much room remains for the predicted
cost of mutes and interruptions. With `--windows`, the `variable command
charge` row estimates this second term on the simulated window. A small
window estimate cannot certify a long-run bound.

With `--prior FILE`, add `--static-runs N` to compare the bound with
`N` propagation draws, with or without playback. These draws also
estimate the outage contribution to the comparison at the same network
scores. A receiver overrun and an outage can affect the same sample.
The report gives these two costs separately. It also gives
[interface delay](docs/theorems.md#interface-delay-at-the-propagation-gate)
in microseconds and its second moment in squared milliseconds. It also
compares the [clock guard](docs/theorems.md#clock-drift-during-a-reply)
bound with the fraction of draws where the oscillator envelope can
exceed propagation during the allowed reply interval. Over a fixed window
of that duration it [bounds beacon buffering](docs/theorems.md#beacon-buffering-and-jitter)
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
sensitivity to the playback read. The worst allowed probe delay makes
the clock estimate a coarse finiteness bound. The [wander calculation](docs/theorems.md#wander-and-playback-roughness)
uses the amplitude and time distributions of both clock bands.

### Did playback stay uninterrupted?

Check `OutputGaps` first. Each row covers one speaker on one draw.
`mutedPct` is 100 times the number of silent output slots divided by
the actual number of slots on that device. `runs` counts contiguous
stretches of silence and `longestSlots` gives the largest one. Only
slots in the scoring window contribute, including the part of a gap
that overlaps a boundary. At 48 kHz, 240 consecutive slots last about
5 ms. Scattered gaps with the same total can interrupt playback many times.

`late` counts deadlines already lost when the device asked for audio.
Among the remaining slots, `noSync` counts those without fresh
synchronization. The controller classifies the other mutes as `fence`,
`startup`, `undelivered`, `cache`, `timing`, `catchup` or `deferred`. These nine
counts sum to `muted`. For `undelivered` the requested candidate positions
lacked audio. A short buffer or a late capture can also cause this.
The count alone cannot identify packet loss.

`barriers` counts timely callbacks where every continuous playback path
from the last rendered position would need a frame absent at the request.
The [buffer test](docs/theorems.md#when-the-callback-cannot-stay-in-play)
accounts for the speed limit and the resampler window. A different
earlier delay or transmission could change the result. An unflagged
break might still be unavoidable.

`callbackBill` is the minimum cost of missed slots and breaks under
device deadlines alone. `serviceReserve` also uses `barriers`. Both
use the controller's prices for one speaker over the whole scored
window. Divide by its duration for a cost per second. Neither number
measures savings available to another controller.

`deferred` means the receiver could play now and chose to wait.
It tests both restart candidates when available. Even the slowest
playback may hit a missing frame before earning the price of a break.
Also, if a run started in this callback has already failed, the
receiver may wait for the next cache refresh. This second decision
uses the remaining slots and the relative prices of misses and breaks.
Both tests let a continuing run play.
The [restart decision](docs/theorems.md#starting-a-run-from-the-receiver-cache)
row reports the cost of starting short runs and a separate allowance
for the risk of waiting. The comparison uses the cache seen at each
request. It cannot predict all the effects of changing earlier actions.

With `--windows`, `physical buffer rises` reports how much the best
play/mute cost falls when actual rejections during a delay increase
are removed. Late callbacks remain compulsory. `full` uses the entire
increase and `inner` leaves one timing tolerance at each edge.
Each value covers the scored window, while the corresponding charge
also includes warm-up. [The long-run allowance](docs/theorems.md#service-cost-during-a-buffer-increase)
applies to the prior average after the initial buffer cost vanishes.
It does not bound every replay or all interruptions.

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

The [uninterrupted window comparison](docs/theorems.md#uninterrupted-windows)
also prices the interruptions those commands imply. With `--windows`,
`clean playback credit` reports savings after charging actual skips,
brief starts, the exit break and the four timing and speed-change
costs. `command windows` shows how much of that credit disappears
when callbacks are late. The `closures` amount in the command budget
bounds this loss in the long-run prior average. It does not bound
each draw. The expected command credit remains unknown.

`delivery windows restored` counts uninterrupted stretches restored
by lifting delivery rejections while retaining the other rejections
on the recorded path. Every output slot can start a stretch. For
example, with an interruption priced at 240 misses, each newly clear
241-slot window earns one miss price. Windows end at the scoring
boundary. Changing a deadline could change later decisions, so these
credits alone cannot predict the gain from changing the controller.

`skipped` counts extra source samples skipped on resumption. The
objective's `missed` rate includes both muted slots and these skips.
`breaks` charges a discontinuity to the preceding played sample. A
break from the last scored sample into the drain (`exitBreak`) still
counts toward that price. `Output continuity` estimates the probability
that **every** speaker has output slots, zero mutes, zero skips and zero
breaks within the window, excluding that exit. Its muted percentage
pools the speakers' slots on each draw. With `--net-tilt`, these means
use unnormalized likelihood weights and can exceed the physical range.
Use the raw counts for individual playbacks.

### How well does the music play?

After checking for interruptions, read the `Quality` row before comparing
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

The nine profiles run the **same controller on the same sampled worlds**.
Each row changes the prices used for decisions and scoring. All six weights
remain symbolic in the proofs. These are example preferences for the
48 kHz experiment, with no claim that they describe listener preferences.
The [initial proposal for admissible weight ratios](#admissible-weight-ratios-initial-proposal)
describes how to compare prices independently of this sweep.

Use `--weights` with a complete JSON object to set all six prices for
the controller, the scorer and the bound evaluator. It replaces the
named sweep. This example reproduces HiFi. Changing `latency` alone
changes the price of mean delay in seconds. Changing `sync` alone
changes the price of the variance of playback times in seconds squared.
Use `--score-as NAME` to evaluate playback under a named objective,
or `--score-as Custom` for the detailed breakdown under `--weights`.
Use `--score-weights JSON` to score under any other six prices without
changing decisions. With neither `--profile` nor `--weights`, this adds
the supplied prices as a controller called `Comparison` and compares all
playbacks under those prices. All prices must be finite and nonnegative.
Very large or small values can put intermediate results outside the
range of the native evaluator's floating-point arithmetic.

```sh
lean/.lake/build/bin/unified-eval --proof-prior --weights \
  '{"sync":50000000,"latency":10,"tracking":100,"roughness":1,"missed":1,"discontinuities":1}' \
  --score-as Custom --warm 20 --history 20 --seconds 20 --drain 3 --seed 901 --runs 1
```

| Profile | Sync | Latency | Tracking | Roughness | Missed | Discontinuities |
|---|---:|---:|---:|---:|---:|---:|
| Unit | 1 | 1 | 1 | 1 | 1 | 1 |
| HiFi | 50,000,000 | 10 | 100 | 1 | 1 | 1 |
| Live | 10,000,000 | 2,000 | 100 | 1 | 1 | 1 |
| LipSync | 10,000,000 | 10 | 50,000 | 1 | 1 | 1 |
| Monitor | 10,000,000 | 48,000 | 0 | 1 | 1 | 1 |
| Video | 10,000,000 | 0 | 9,600,000 | 1 | 1 | 1 |
| Smooth | 10,000,000 | 2,000 | 100 | 8,640 | 1 | 1 |
| Continuity | 10,000,000 | 2,000 | 100 | 1 | 1 | 240 |
| Stage | 10,000,000 | 240,000 | 0 | 1 | 1 | 1 |

Unit checks the scoring arithmetic. Equal numerical prices give very
different influence to seconds, squared seconds and sample counts.
For music, check interruptions and missed audio first, then alignment
and speed variation, before comparing delay. None of the profiles
enforces that ordering. HiFi charges only one extra missed sample per
interruption. Continuity raises that price and also charges 200 times
as much as HiFi for a second of delay. HiFi prices 1 ms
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
* **Continuity** changes only Live's break price. One interruption per
  second incurs the reference cost in addition to any missing audio.
* **Stage** charges for 1 ms of mean latency. It increases Monitor's
  latency price fivefold and keeps the other five prices fixed.

In the full sweep, compare the six physical measurements across rows.
The evaluator pairs Monitor, Smooth and Continuity with Live, Video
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

Start with the replay. The current upper bound allows both a muted
output and a skipped source frame at every tick. For any prices and
at least one speaker, Lean proves that the bound is at least twice
the long-run cost of silence. That limitation of the proof tells us
nothing about what the listener prefers or what the controller did.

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
This command replays a difficult path with all nine settings and scores
each using Video's six prices. Run it again with `--score-as Stage` to
see how a change in the objective affects the ranking.

```sh
lean/.lake/build/bin/unified-eval --proof-prior --score-as Video \
  --net-tilt 3 --seed 14 --runs 1 --history 20 --warm 20 --seconds 20 --drain 3
```

The raw `saving` is the cost of muting every actual output slot minus
the cost of the observed playback per second. A positive value favors
playback. `trackingTie` is the tracking price at which that fixed trace
ties silence with the other five prices unchanged. A negative value
means even free tracking would cost too much overall. Zero tracking
error gives no unique crossing. Repricing never changes the decisions.

With `--score-as`, read the `FullTiming` rows even if no setting plays.
The evaluator prices every scored source frame with a separately chosen
delay and no sync, speed, break or miss costs. `freeDelay` allows any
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

`Playback` rows use the actual schedules and all six costs.
`missedTie` gives the price of one miss above which this playback
beats silence, holding all other prices fixed. Divide the cost of
the other five objectives by the misses saved relative to silence.
Skipped source frames count as misses, so the denominator can be
smaller than the number of played samples. `missedTieWithPending`
includes the allowance for unfinished speed changes. When playback
saves no misses both fields read `n/a`. Increasing the miss price
alone cannot make that trace cheaper than silence.

With `--score-as`, `SpeakerSaving` separates the benefit of playing
each output from the price of keeping the group in sync. It credits
the misses saved against that speaker's own silent slots and deducts
latency, tracking, breaks and roughness, including the allowance for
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

The following historical examples illustrate how to separate decisions
from prices using the command above. They predate the sender's adjustment
for path changes. With the current controller, check the printed choices
and prices for each seed before interpreting the result.

* With `--seed 40 --score-as Stage`, the previous sender (commit
  `e73114a`) requested zero delay despite having delivery reports.
  Playback from the Video run was cheaper at Stage prices. The revised
  Stage sender covers about 49% of the source and beats silence at
  the original prices. Even the optimistic full-coverage timing price
  exceeds silence. Compare the two speakers on the `FullTiming` rows.
* With `--seed 44 --profile Stage --score-as Stage`, playing both
  outputs costs more than silence. Output 1 alone beats silence at
  the same prices. In `SpeakerSaving`, its break-even miss price is
  below one while output 0's is above one. The recorded choice of
  which speaker to keep uses hindsight.
* With `--seed 54 --score-as Stage`, Stage has synchronization but
  plays nothing. Six settings play audio, all more expensive than
  silence at Stage prices. The cheapest uses Monitor for decisions.
  Read its `missedTieWithPending` to see how far the price of a miss
  would have to rise before that playback wins.
* With `--seed 36 --score-as Stage`, compare `noSync` and `slots`.
  Stage lacks usable synchronization throughout the scored window.
  The mute fraction alone would hide the cause.
* With `--seed 273 --profile Stage --score-as Stage --trace-levels`,
  Stage has synchronization but the audio misses every deadline.
  At the review near 20 seconds, the sender forecasts a saving of
  about 613 across both speakers by moving from 39.2 to 180 ms.
  The switch threshold is about 1,352. Both speakers stay at 39.2 ms
  despite a predicted miss probability of one. The trace explains
  the decision. It leaves the actual cost of a 180 ms command open.
* With `--seed 9 --score-as Video`, the revised Video sender plays
  audio but pays more than silence. In the Video `SpeakerSaving` rows,
  output 0 saves more misses than its timing and interruption costs.
  Output 1 spends more on timing alone than it saves in misses. Keeping
  only output 0 beats silence at the original prices. Compare the two
  `missedTieWithPending` values with the miss price. A different sequence
  of decisions can change both timing errors and misses.

Put `--prior FILE` or `--proof-prior` first. Append `--profile Live` to
select a single row, `--windows` to inspect sender decisions, and
`--trace-levels` to see level changes. With either prior input,
`--warm 0` reports the sender decision count and how much later decisions
could still save on the scored prefix. Add `--windows` to compare playback
to the arrival floor after subtracting misses before capture begins.
The sender treats a remote receiver as blocked when it has no delivery
reports and half its minimum observed round trip exceeds the sync budget.
In that case every deadline predicts a miss. A new round trip or
delivery report can change the next decision. At every decision the
sender credits latency and late tracking in proportion to predicted
misses, up to the miss price. Early tracking still counts. In `--trace-levels`,
`riskChosen` is the forecast and `missFactor` multiplies the miss price
after this credit. The [deadline comparison](docs/theorems.md#pricing-a-predicted-miss)
gives the remaining timing charge for any weights.

For a remote speaker, the sender now accounts for the possibility
that the path changes before a request in the next round. It reduces
the weight of recent delivery reports by an estimate of how much of
that round will pass before a switch. The estimate uses the population
mean rates for both endpoints, the directed link and the shared
channel. The sender cannot see the sampled switch rates. A switch
can leave propagation, queued work and shared conditions intact, so
this is an approximation to the prediction problem.

To estimate interruptions the receiver also reports pairs of adjacent
source blocks that arrived late together. They count as two missed
blocks, but the second need not start a new interruption. The
[price calculation](docs/theorems.md#pricing-a-predicted-miss) accounts
for bursts that split at a longer deadline. In `--windows` the
`play/mute forecast at request` row compares the estimate with actual
interruptions. Either sign of error is possible.

The `remote forecast` row gives the effective count for one nominal
round of reports and the [rounding bound](docs/theorems.md#weight-of-delivery-reports)
on a single deadline. Actual counts vary. In `--windows`, compare
`ordered delivery` and `scheduled delivery` with the observed cost of
missing audio and entering silence. Those two checks use later
arrivals to score the requests the receiver made. The sender cannot
use that hindsight when it chooses a delay.

On completed timer replays, `singleWindowChange` measures the effect
on the signed gain of using one length of uninterrupted receipts at
each tested deadline. `singleWindowLimit` adds the two error allowances
for each changed speaker and averages over the deployment. These tests
count source blocks. The receiver tests above count output samples.

To see why the sender kept a deadline, add `--trace-levels` to a
replay. After startup, `gridGain` is the reduction in forecast cost
from switching the previous grid levels to `bestMs`. The score sums
over speakers. When `largeProposal=true`, the first stage accepts a full switch for
`gridGain > jumpThreshold`. If the gain falls short or ties, the
sender tries a limited step and can keep the previous grid levels.
Small proposals go straight to the next comparison.

For a large proposal, `jumpMargin` is the gain minus the threshold
per speaker. `jumpPairRoom` bounds how far restoring missing pairs of
adjacent reports could move that comparison against the selected side.
`jumpPairRegret` is the positive part left after subtracting the
absolute margin. Small proposals bypass the test and show zeros.
These fields hold the proposal fixed. The later `pairDecisionError`
compares the actual issued command with the feasible alternative. It
can vanish even when the earlier decision is sensitive to missing reports.

An increase beyond the receiver's two timing gates can force a break.
The sender reserves half the price of one break per exposed speaker
in the jump threshold and in both ordinary and discounted caps.
This minimizes the largest pricing error between zero and one extra
break. A gap already in progress can absorb the change. The opening
buffer has no ongoing playback to interrupt.

The sender prices a delay increase halfway between two cases. Later
demand might absorb the increase immediately, or the sender might have
to drain all of it at the allowed pace. The [retention proof](docs/theorems.md#future-demand-for-the-same-buffer)
explains why this midpoint minimizes the worst pricing error for a fixed
pair. The cases need no assigned probabilities.

`carryRadius` measures the uncertainty in `timerGain` from this source.
`carryRegret` measures what can be lost by following the sign of that
gain. The sender can keep a command even when the alternative scores
better. `carryOpportunity` includes this possible gain too, capped at
the per-speaker price of missing the stream. `carryIncrement` gives the
part added by uncertainty. A zero leaves open errors in predicting
actual delivery, timing and playback.

When `recovery=true`, the sender considers spreading the cost of an
increase over the forecast holding time. Each discounted deadline
must **beat silence after fees**. If the previous command is forecast
to cost at least as much as silence, the proposal must improve that
forecast by a positive amount within the full switch threshold.

If the previous grid command already beats silence, recovery requires
gradual descent. The sender charges the larger of the posted transition
price and the discounted motion price, then adds the interruption
reserve. The joint proposal must strictly beat the previous command
at this fee. Passing the ordinary switch threshold leaves the shorter
offers available. The incumbent keeps its usual fee.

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
`gainPerSec` uses all six realized costs over the scored window.
The forecast and realized average can cover different lengths of time.
For a visited decision, `altMissedPct` counts muted and skipped
samples against output slots across speakers. `altBreaks` counts
interruptions and `altLongestSlots` is the longest mute on any speaker.
Read `altPairRmsMs` together with `altPairSeconds` since synchronization
is scored only where speakers play together.
Include unchanged and absent decisions with zero gain in averages.
With `--trace-levels`, each noninitial timer commitment reports
`timerGain` and `timerMargin` on the issued run. These isolate the
comparison before reserving for additional breaks. The margin is the
forecast advantage of keeping the command, clipped between zero
and the price of a second of missing audio. A zero margin still
allows a costly decision if the forecast was wrong.
The [timer proof](docs/theorems.md#selecting-a-delay-at-a-sender-timer)
explains what a paired replay can tell us about the Bellman comparison.

`reservedGain` includes the two break reserves. It equals
`limiterEffect + feeEffect − capMargin` per speaker-second, up to
rounding. The first term measures applying the descent limit, the second
restores full switching prices on both offers, and the third is the
advantage the selected offer already earned in the search.
`reservedOpportunity` clips this gain to the interval from zero to the
nominal price of silence. `capAllowance` bounds it using only the first
two terms. These prices describe the sender's forecast. The paired
replay measures how much audio actually played.

`reviewGain` asks how the comparison changes if the sender can reconsider
the same two buffers every round. It holds the evidence fixed. The
[continuation calculation](docs/theorems.md#reconsidering-a-buffer-command)
uses a separate feasibility test and movement cost in each direction.
This diagnostic leaves the issued command unchanged. In `EpochPrice`,
`reviewSelectedPerSec` is the actual clipped saving from following a
positive recommendation once, and zero on a hold. `reviewRegretPerSec`
is the saving missed relative to choosing the better replay in hindsight.
For the bound, `reviewCreditPerSec` scales the forecast to the score
window. `reviewSignedPerSec` keeps the signed effect of trying the
proposal on holds and the positive excess over credit on change
recommendations. Average over all draws before taking a positive part.

For an example of forecast error, replay the same timer with both
`--seconds 30` and `--seconds 60`.

```sh
lean/.lake/build/bin/unified-eval --proof-prior --profile Continuity \
  --seed 82485439069748 --runs 1 --history 20 --warm 20 --seconds 60 --drain 3 \
  --trace-levels --price-epoch 4
```

The sender compares 304.2 and 369.8 ms near 40 seconds. The forecast
favors holding. Moving to 369.8 ms increases loss by 132.58/s over
the shorter score and saves 192.18/s over the longer one. Future
delivery and changes to the issued schedule can reverse the comparison.
This single draw illustrates why the forecast stays diagnostic.

`paceIssued` and `paceProposed` price how much of each buffer increase
could be covered by slowing playback for half a round and returning to
normal speed. They deduct discounts already in the switching price.
`paceOpportunity` is the largest positive forecast advantage of the
proposal when the same fraction of each credit applies. These trace
fields leave playback unchanged. The [refill comparison](docs/theorems.md#pricing-a-refill)
separates this allowance from errors in predicting the actual continuation.

`timerIssuedRisk` and `timerProposedRisk` price one possible interruption
for each speaker whose delay increase exceeds the limit for adjacent
plays in one callback. They are averaged over speakers. An existing gap
can absorb the increase. `keepRegret` and `switchRegret` show the worst
forecast regret of each choice over the [range of possible costs](docs/theorems.md#when-can-a-delay-increase-interrupt-playback).
`keepGap` gives the excess of the issued command over the smaller regret.
`preferProposal` reports a strict improvement on this test. It does
not change the command. Use `--price-epoch` to check the effect on playback.

`baseMs` shows the result of that first choice, `rawMs` includes the
search over intermediate deadlines, and `chosenMs` includes the limit
on how fast a buffer can drain. A zero `jumpPrice` can mean a proposed
switch was too expensive. In that case `holdCharge` reserves the
positive forecast gain forgone by holding. Together these two charges
bound `rawScore − bestScore` in the [sender proof](lean/Unisono/Solutions/Adaptive/UnifiedTightDelivery.lean).
Use `Playback` for the actual cost after delivery.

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
sum of two charges. The first covers mutes, stops and speed changes
across a mute. The second covers speed changes on three consecutive
plays. These are the prices before credit for covered frames.
The latency line compares every sender proposal to requesting zero delay
for the whole group. It shows the resulting command limit, the allowance
for the receiver and the delay charged before read errors. With positive
tracking weight the zero-delay price depends on the target, so the
uniform command limit stays at the configured horizon.
The coordination line bounds how far the sender's chosen delays can
spread by comparing the alternatives of giving all speakers the same
deadline. It reports the allowance for forecast misses and the price
of holding a schedule, then adds the playback gate and clock stretch.
The Bellman sync line compares that estimate with an interval based on
the earliest possible playback. Interpolation can advance a frame by
at most one output period, so only the late end needs the fixed clock
allowance. Both calculations use one common center for the whole group
and charge for drift and timestamps. The lower group cost enters the bound.
The Bellman clock line shows how much of the fixed allowance is
reserved for skipped frames and how much can be deducted using the
population distribution of one-way propagation delays. The receiver
has no access to either realized delay.
The [probe budget](docs/theorems.md#pricing-the-receivers-clock-correction)
shows how much clock uncertainty the silence comparison can tolerate
if the command forecast costs zero. With `--windows`, the probe cost
uses actual returned timestamps and the estimated command cost. Its
clock RMS measures uncertainty on covered frames. The pair RMS in the
playback report measures the desynchronization that actually occurred.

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

The tracking line reports the full playback interval, the minimum
allowance for skipped frames and the RMS radius before read errors.
It uses the target moments at capture only when the radius decreases
and the minimum allowance still pays for a skip.
The long-run numeric comparison uses the smaller of the replay and
timing upper rates. It covers silence for every weight profile, so
the ratio only quantifies how loose these formulas are. The
[joint playback comparison](docs/theorems.md#crediting-actual-playback)
also credits accepted output slots and pays for skips at restarts.
On simulated draws, `joint playback estimate` uses each controller's own
prices, including when `--score-as` changes the separate playback report.
Its debit includes the other five costs and the pending roughness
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
The [receiver](lean/Unisono/Bellman/Receiver.lean) keeps the previous
pace across callback boundaries and limits each change using the
[quadratic regulator](docs/theorems.md#wander-and-playback-roughness).
Lean bounds the long-run cost of settled continuous changes within the
Bellman comparison. Decisions about gaps and the remaining continuation
costs still need bounds. The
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
