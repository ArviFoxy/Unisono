# Choosing a population for UnifiedWorld

The [population law](../lean/Unisono/Spec/Models/WorldPrior.lean) supplies
distribution parameters to one [world](../lean/Unisono/Spec/Models/UnifiedWorld.lean).
Time is in seconds and rates are per second. All logarithms are natural.
There is no implicit instance. The native evaluator accepts a complete JSON
object via `--prior FILE`. Run `unified-eval --print-proof-prior` for the
schema and the historical inputs. Those values are assumptions. They have
no empirical calibration or claim to be weakly informative.

The 91 top-level fields specify distributions, their dependence and
support, and the retry budget. For example, `target` describes the
distribution of the next setting. `targetSwitchRate` describes the
distribution of the rate at which that setting changes. The two
[storm duration means](../lean/Unisono/Spec/Models/UnifiedWorld.lean)
are redrawn at each channel switch. An individual storm duration is
then exponential conditional on the selected mean.

The [oscillator saturation limit](../lean/Unisono/Spec/Models/UnifiedWorldKernel.lean)
is a fixed physical envelope of ±500 ppm in log rate. The number of
oscillator bands, the two-component duration mixture and the choice of
Gaussian drivers are structural assumptions. The native example's
topology, sampling mesh and controller settings are experiment inputs.

## Specifying uncertainty

For a positive quantity, specify `median` and `logSd`, or supply `lower`,
`upper` and `z`. The latter are values at standard normal scores `−z` and
`+z` conditional on zero shared score. They are quantiles, so draws can
fall outside the interval. The kernel uses

```text
log median = (log lower + log upper) / 2
logSd      = (log upper − log lower) / (2 z)
log draw   = log median + slope × shared score + logSd × Z
```

`Z` is a fresh standard normal. A plain `Scale` omits the shared score.
An `Exposure` takes a slope. For a `Durations` field such as `channelStorm`,
give `first`, `second`, `logSd` and `slope`, or give one physical range,
a slope and `"exchangeable": true`. The latter gives the two exponential
means independent draws from the same conditional distribution. Neither
component is forced to be longer. The mixture weight and load get separate
draws. `Logit` gives the intercept, slope and standard deviation of a normal
driver before the indicated transformation.

All centers of positive quantities, standard deviations and widths must
be positive. Fractions and caps lie strictly between zero and one. The
retry limit counts link-layer retries after the first attempt and may be
zero. The chosen range determines how informative a prior is. Widening
it also changes moments and the frequency of extreme draws.

## Which process changes which quantities?

Each entity draws a Poisson intensity once. The waiting times between
switches are exponential conditional on that intensity. The switch
selects fresh Gaussian marks for the affected disturbance parameters.
Each modulating Ornstein–Uhlenbeck path draws its own correlation time.

| Entity | Switch rate law | Correlation time law | Examples of quantities redrawn at a switch |
|---|---|---|---|
| Host | `hostSwitchRate` | `hostModulationTime` | Pause and storm loads, duration means, transmit and receive jitter parameters |
| Directed link | `linkSwitchRate` | `linkModulationTime` | Outages, route changes, jitter, retries, drop probabilities |
| Shared channel | `channelSwitchRate` | `channelModulationTime` | Storm load, modulation strength, both duration means and the mixture weight |
| Audio device | Its host's clock | `deviceModulationTime` | Callback noise, report noise, outlier and bias parameters |
| Application | `targetSwitchRate` | No continuous modulation | A new positive value from `target`, held until the next switch |

To give the hosts, links and channel a common rate distribution, replace
their three fields in the JSON with `switchRate`. Likewise `modulationTime`
can replace all four modulation fields. Shared distributions still give
independent draws. The decoder rejects a shared key alongside any of its
individual keys. The target rate, pair propagation time (`pairTime`) and
device report time (`reportTime`) have separate distributions in either case.

Clock and audio paths, oscillator parameters, propagation floors, network
scores, correlation times and hardware quantization persist across
switches. These are structural assumptions. A switch changes the rate
of new work. It leaves existing queue work to drain.

## Propagation and the shared channel

The sender is the reference point for the shared RF process. A packet
from another host samples the channel after its propagation time to the
sender. This time uses the random round-trip floor and directional split
of that pair. The sender itself samples the channel at host departure.
The [Lean model](../lean/Unisono/Spec/Models/UnifiedWorld.lean) proves
`channelTime_sender` and positive round-trip propagation between distinct
hosts. Host pauses, interface delays and callback noise still apply.

Older population files must drop two fields. The former `selfSpread`
could never affect the symmetric split of a host with itself.
`selfRtt` used to advance the channel observation at the sender by
half its value. This could change which storms and packet losses a
trace encountered. The [queue accounting](../lean/Unisono/Solutions/Adaptive/UnifiedTightDisruption.lean)
now uses the same sender reference as the simulator.

## Evaluation and proofs

The [native evaluator](../lean/UnifiedEval.lean) integrates each redraw
rate between successive switches. It carries the unused part of each
exponential draw across the switch in units of integrated intensity.
A short regime inside one mesh interval can generate work. Finite
history, clock integration, sampling and floating-point error remain.

### What service does the prior imply?

Run the native evaluator without a controller. This command uses the
historical inputs, which have never been fitted to measurements.

```sh
tools/lean-build.sh unified-eval
lean/.lake/build/bin/unified-eval --proof-prior --world-only --seed 0 \
  --runs 512 --warm 40 --history 0 --seconds 12 --drain 3
```

Each draw has two remote speakers, 48 kHz audio, 240-frame blocks,
15 ms request lead, two-frame lookahead and speed tolerance 1/1200.
The 5 ms mesh and 128 integration steps per oscillator time scale are
numerical settings.
These are finite Float simulations. None of these values restricts the
Lean theorems. Use `--prior FILE` for a different population.

* `WorldQueue` and `WorldRoute` read the sampled queue completion times.
  Busy time includes carry-in and stops at the end of scoring. The
  longest run merges overlapping work. Peak residual work includes
  the part draining after the window. A directed outage blocks delivery.
  A shared storm affects different links through their own coupling,
  retry and loss processes. A second of channel work need not stop
  playback for a second.
* `WorldRoute` also sends a hypothetical indexed packet at each capture
  handover and an immediate reply at its release to the receiving host.
  The packet index is the block number. This does not simulate the
  algorithm's packet selection, sequencing, bandwidth or retransmissions.
  Forward delay includes the receiving host's pause. The clock probe
  compares source time at the echo with the midpoint of source send
  and return readings. The remote clock cancels in this offset error.
  The static directional bias includes propagation and the two network
  interfaces. Relative drift compares host clock increments over 12 s.
* `WorldBuffer` uses the earliest physical delivery and device request
  for each block independently of the probes. It reports unavoidable
  output mutes and the [strict inventory thresholds](theorems.md#what-does-advancing-the-playhead-cost)
  for the general and forward scans. Inventory is the captured frontier
  minus the corresponding incoming position at 40 s. This optimistic
  test allows future transmissions to use every physical opportunity.
  It cannot establish that a real receiver has the data.

For each quantity take the larger magnitude across speakers within
each draw, then the nearest-rank quantile across the 512 draws. Packet
quantiles are taken within each route first. Delay uses completed
forward probes and midpoint error uses completed exchanges.

| Quantity | Median | 95th percentile | 99th percentile | Largest |
|---|---:|---:|---:|---:|
| Longest shared channel busy interval (ms) | 0 | 110.31 | 709.75 | 2,797.64 |
| Longest directed forward outage (ms) | 0 | 295.60 | 980.71 | 2,694.89 |
| Median forward delay (ms) | 2.39 | 25.27 | 71.02 | 117.40 |
| 99th percentile forward delay (ms) | 5.26 | 184.65 | 875.19 | 2,375.60 |
| Static half-difference of directions (ms) | 0.14 | 4.44 | 11.12 | 37.74 |
| Absolute relative clock drift (ppm) | 24.16 | 61.35 | 85.08 | 109.22 |
| 99th percentile absolute midpoint error (ms) | 2.34 | 169.91 | 432.32 | 1,083.21 |
| General inventory threshold (nominal ms) | 37.54 | 444.54 | 1,613.05 | 2,747.54 |
| Forward inventory threshold (nominal ms) | 37.56 | 444.54 | 1,613.05 | 2,747.54 |

**Packets and playback answer different questions.** Of 2,457,600
forward probes, 2,311,426 met the diagnostic deadline, 132,070 arrived
later and 14,104 were lost. None remained pending. The deadline is the
last sample's capture time plus one block at the fastest permitted clock
and the transit budget, which defaults to the 15 ms request lead.
Use `--transit-us` to change only this diagnostic budget. Three draws
had no on-time probes on either route. On one of these, seed 92, the
HiFi replay played with 2,009.51 ms mean latency on played audio.
All 4,368 misses came from late device callbacks. A proof requiring
every original packet to meet the probe deadline would miss this service.

Across the full sample, 100,699 of 589,824,301 output slots (0.0171%)
were compulsory mutes from the callback or first-usable-audio check
alone. This gives a lower count in simulation. Actual playback can
lose additional samples.
The general scan required over 100 ms of inventory on at least one
speaker in 107 draws, over 500 ms in 24 and over one second in 10.
In 25 of the 107 draws neither the shared channel nor a forward outage
queue was busy in the window. Other delays and hardware deadlines also
matter. Seed 469 had a 2,695 ms directed outage. Seed 0 had a 2,798 ms
shared busy interval and no forward outage. The two mechanisms require
different information for forecasting and recovery.

**Implications for the setting.** Even the smallest threshold across
the 512 two-speaker draws exceeded 20 ms. The example hardware asks for audio
15 ms ahead and batches 5 ms of capture. Reducing a weight or improving
clock estimates cannot eliminate that scheduling requirement. A
lower-latency deployment should supply its actual lead and block sizes.
The queue load caps guarantee stability under the stated assumptions.
They impose no hard bound on individual busy intervals. Persistent
directional bias and transient midpoint errors also have very different
scales. Repeated observations of the same path can retain the bias.
Changing a duration or coupling prior to suppress these extremes would
require a physical justification independent of controller performance.

**Sensitivity to finite simulation.** For seeds 0–127, adding 40 s
of process history before startup moved the median forward threshold
from 37.23 to 36.43 ms and its 95th percentile from 452.23 to 323.34 ms.
This changes the sampled histories and event times. It does not isolate
an initialization bias. A short simulation is particularly uncertain
in the tail. These summaries provide neither calibrated frequencies nor
an infinite-horizon service guarantee.

### Gaussian values between mesh points

The [stationary Gaussian process](../lean/Unisono/Spec/Processes/StationaryGaussian.lean)
has unit variance and correlation `exp(−d/τ)` at lag d for a sampled
correlation time τ. Linear interpolation between samples d apart gives
their midpoint variance `(1 + exp(−d/τ))/2`. For a fast process this
loses nearly half the variance. It can change a report or a packet's
loss probability just because its timestamp lies between mesh points.

The [sampling kernel](../lean/Unisono/Spec/Processes/OUKernel.lean)
instead conditions on both neighboring values. For left and right
values L and R, set `a = exp(−d/(2τ))`. The midpoint is

```text
a (L + R) / (1 + a²) + √tanh(d/(2τ)) Z
```

where Z is a fresh standard normal. The evaluator bisects the interval
until it reaches the requested binary fraction. It assigns a seed to
each midpoint by process, cell and branch, so a repeated query
returns the same value regardless of the order of packet arrivals.
Changing the mesh changes the sampled realization.

The [conditional laws](../lean/Unisono/Spec/Processes/OUBridge.lean)
hold for every positive correlation time and interval length. Lean
proves that the mesh step uses a standard normal independent of the
past. For the midpoint it proves independence from the entire path
outside the open cell, including both endpoints. This verifies the
single-step laws in real arithmetic. The pseudorandom generator and
floating-point recursion remain numerical approximations. Run
`unified-eval --self-test` to check the second moment at the midpoint
and the covariance with other values inside and outside the cell.

### Queue arrivals

Freezing a queue's load at the start of a mesh interval can miss a
disturbance that starts and ends inside it. The [queue sampler](../lean/Unisono/Spec/Processes/CoxKernel.lean)
uses Poisson thinning. Let `C` be the supplied load cap, `w` the
mixture weight and `d₁`, `d₂` the two duration means drawn for this
regime. With `D = w d₁ + (1 − w) d₂`, propose events at rate `C / D`.
At each candidate time `t`, read the instantaneous load `ρ(t)` from
the same Gaussian path used elsewhere in the world. A fresh uniform
mark `u` selects an action.

| Mark | Effect on the queue |
|---|---|
| `u < w ρ(t) / C` | Add exponential work with mean `d₁` |
| `w ρ(t) / C ≤ u < ρ(t) / C` | Add exponential work with mean `d₂` |
| `ρ(t) / C ≤ u` | Discard the proposal |

MAC stalls and device bias episodes have constant load within a regime.
They use that load as the proposal cap and accept every event. A regime
switch changes the proposal rate while outstanding work continues to drain.
The six modulated queues can take more computation when the supplied cap
is large relative to the typical load.

The [Lean rate identities](../lean/Unisono/Spec/Processes/CoxBridge.lean)
integrate the selection rule under the uniform law. Substituting the two
resulting rates in the existing Cox construction recovers each of the
eight queues. This checks the intensities in real arithmetic. The full
law of the native event sequence remains unproved. The native self-test
checks arrivals and work for a pulse with known integrated intensity,
including equality of the events on two meshes with the same load path.

### Forecasts and population bounds

The sender uses the population means of the two host intensities, one
link intensity and the shared channel intensity for a remote path.
Its jitter sensitivity is the logarithmic derivative of total median
jitter at zero network score. A zero derivative gives no first-order
information. The sender uses both oscillator bands when forecasting
clock drift. These forecasts cannot see the sampled rates or paths.

The [scalar bridge](../lean/Unisono/Spec/Models/UnifiedWorldKernelBridge.lean)
checks the time and rate transforms over real scalars. The analytical
evaluator derives the queue, callback, retry and propagation terms from
the same population parameters. With `--proof-prior`, the evaluator reads
the [historical replay data](../lean/fixtures/historical-prior.json)
through the same decoder as `--prior FILE` and prints extra diagnostics.
With `--prior FILE`, the default report estimates playback. Add
`--limits-only` to evaluate the [population moments](theorems.md) instead.
This reports how five queues, callback jitter, ordinary drops and retry
exhaustion enter the [per-remote release formula](theorems.md#packet-risk-at-release).
The retry limit, network loadings, logit distributions and modulation
strengths all come from the supplied law.

`--warm 0 --windows` compares playback and physical arrival prices under
either input. In the [arrival calculation](../lean/Unisono/Solutions/Adaptive/UnifiedArrivalNetwork.lean),
a storm can delay a packet by at least its nominal coupling times
`exp(−|couplingMod|)` times the residual work, provided the regime persists.
The absolute value covers either sign of the OU coefficient. A switch
before the work can drain voids that witness. Host and channel backlogs
can drain simultaneously, so the bound allocates any extra waiting once.
Beacon, route and jitter witnesses also use the supplied distributions.
These terms feed the [Bellman comparison](theorems.md#how-the-comparisons-fit-together).

For any law satisfying `TimingSupport`, Lean checks measurability of the
trajectory and [well-posedness of the world](../lean/Unisono/Spec/Models/UnifiedWorldLaws.lean).
Each queue has a guard that discards a path if its accumulated work
decreases or if its past could leave infinite backlog. The proof shows
that the guard changes paths with probability zero, simultaneously for
every host, link and device in the deployment. Each process also has a
positive probability of backlog at time zero.

| Process | Load cap | Duration distribution |
|---|---|---|
| Host pause | `hostLoadCap` | `osPause` |
| Host medium storm | `hostLoadCap` | `mediumStorm` |
| Link pause | `linkLoadCap` | `linkPause` |
| Link outage | `linkLoadCap` | `outage` |
| Shared channel storm | `channelLoadCap` | `channelStorm` |
| Burst loss | `lossLoadCap` | `lossShort` and `lossLong` |
| Link-layer retry stall | `stallCap` | `stallDuration` |
| Device timestamp bias | `biasCap` | `biasDuration` |

The oscillator draws a persistent scale from `skew` and a separate
amplitude from `wander` for each of two bands. The time scales of the
bands come from `shortBand` and `longBand`. A device blends its own
oscillator with its host's using a sigmoid of a normal draw scaled by
`deviceCouplingWidth`. The [timestamp calculation](theorems.md#combined-timestamp-window)
allows the full range of this blend. It uses the amplitude distributions
to bound drift over the report window, regardless of the band time scales.
The [roughness bound](theorems.md#wander-and-playback-roughness) uses both
time distributions because the rate of change depends on them.

Each playback device starts at `startupStd × Z` seconds for a fresh
standard normal `Z`. The start time persists when disturbances switch.
The [startup calculation](theorems.md#startup-and-the-silence-comparison)
uses the same spread for the expected early output count and for scaling
the clock-shift coordinate. The [frame calculation](theorems.md#timestamps-on-played-frames)
uses the actual callbacks and capture references chosen by the controller.
The [clock correction](theorems.md#clock-correction-on-played-frames)
uses both hosts' oscillator laws. The [probe jitter proof](../lean/Unisono/Solutions/Adaptive/UnifiedTransportLaws.lean)
uses the same `packetJitter` scale and volatility transform as the
simulator. The NIC asymmetry estimate uses `nicShare` and `nicSplitWidth`.

The [permanent silence estimate](theorems.md#misses-from-the-propagation-gate)
uses `rtt`, `sharedNetwork`, `privateNetwork` and `routeRtt`. The two
endpoints share the global network draw, the route draw and the pair's
residual draw. The proof integrates those shared variables before
bounding missed outputs. The [static error on admitted paths](theorems.md#static-propagation-error)
uses the same draws, with a separate directional spread law given by
`split`, `routeSplit` and `splitCap`. Their effects can be correlated.
The prior draws a log-odds standard deviation ν between zero and
`splitCap`. A separate Gaussian innovation Z yields the forward share
`sigmoid(ν Z)` and its complement on the return path. Any positive
`splitCap` is valid. The [clock-shift calculation](theorems.md#clock-shift-information)
keeps the spread inside the population average. The sender has no access
to it.
In a run with `--static-runs N`, the evaluator samples the split and also
integrates over its final Gaussian innovation for each propagation draw.
The reported integration error excludes sampling and floating-point error.
The same draws also report [interface delay](theorems.md#interface-delay-at-the-propagation-gate)
using `nic`, `nicShare` and `nicSplitWidth`. Each link's forward and reverse
delays are averaged before taking either moment. The standard error uses
one observation per population draw, averaged across remote speakers.

The [reply drift diagnostic](theorems.md#clock-drift-during-a-reply) uses all
remote draws, including paths above the propagation ceiling. It weights
the same propagation law by the inverse squared round trip. Each host
contributes its persistent skew and both wander amplitudes. The sampled
frequency measures how often this envelope can exceed propagation,
without simulating the clock paths or assuming a ping was delivered.
The research estimator derives its lower cutoff from the observed
peer wait and the physical rate bounds. It never sees the sampled
drift envelope. The diagnostic adds no cost to the delivery bound.

The [beacon window](theorems.md#beacon-buffering-and-jitter) uses
`beaconPeriod` for the persistent period, `beaconLoad` for a new load
logit at each link switch, and `beaconCap` for its upper limit.
The evaluator uses the same link seed, switch generator, period and
regime marks as playback. It measures the largest buffering allowance
before applying the phase, on a deterministic interval. The jitter and
report modulation estimates share the supplied `volatilityCenter` and
`volatilityWidth`.

Each device draws its report correlation time from `reportTime` and
its hardware grid step from `quantization`. A host switch redraws the
report scale from `report` and the modulation strength using
`volatilityCenter` and `volatilityWidth`. The [report moment proofs](theorems.md#device-reports)
use these same inputs at capture and playback times. The time scales
affect correlations across frames. They drop out of the one-frame
Gaussian moments by stationarity and independence from the clock.

The [receiver miss floor](theorems.md#late-callbacks) uses the same
`callback` distribution and the device's host switch process. It
integrates over the regime mark at request time and the shared OS
score. The evaluator reports forced misses per second separately from
the finite playback estimate.

The host pause queue also affects device timestamps. Each host switch
redraws the response scale from `pauseBias` and a signed factor from the
hyperbolic tangent of an independent normal draw. The same OS score
enters `pauseBias`, `osLoad` and `osPause`. The [joint bound](theorems.md#timestamp-error-from-host-pauses)
keeps all three loadings together and includes work left from earlier regimes.

For timestamp outliers, the host OS score and a fresh regime mark
determine a logit under `outlier`. A device process with its own sampled
correlation time shifts that logit by up to `|outlierMod|`. Multiplying
the sigmoid by `outlierCap` gives the probability for a fresh uniform draw
on each block. The jump scale comes from `outlierSize`. The
[median-window estimate](theorems.md#outliers-in-a-median-window) uses the
supplied distribution and window length to choose its moment order.

A device draws its bias load from `biasLoad` conditional on the host OS
score, then draws an independent duration mean from `biasDuration` and
magnitude from `biasSize`. The sign is independent and symmetric. The
current regime's signed magnitude applies while the queue is busy.
A host switch can change this magnitude before old work drains.
The [window estimate](theorems.md#persistent-timestamp-bias) uses the host's
redraw law. Link window counts use `linkSwitchRate` independently.

The two host processes share a combined cap, as do link pauses and
outages. For stalls and timestamp bias, two independent event streams
split the intensity equally and use the same sampled duration mean.
The long-run release allowance covers the first five rows, callback
spill and background losses. A burst loss requires an active medium or
channel storm and is covered by that charge. The [remote outage comparison](theorems.md#blocked-remote-windows)
uses the same load cap and duration laws as the queue proof. Its window
length comes from `outage.first` and `outage.logSd`. The complete
[clock-shift comparison](../lean/Unisono/Spec/Models/UnifiedWorldGauge.lean)
uses the same population for shifts, path densities and the asymmetry
lower bound. The [Lean audit](../lean/Unisono/Audit.lean) checks the
imported research definitions for construction of a replacement
`WorldPrior` outside the schema module. It also checks that each top-level
population field occurs among the dependencies of `PathSample.buildWorld`.
This detects unused inputs but cannot establish how strongly an input
affects an outcome. The executable alone includes the replay file.
The [delay-window calculation](theorems.md#delay-and-jitter-in-a-probe-window)
uses independent marks and separate distributions for pair wander,
directional wander and route jumps.

The [packet service proof](theorems.md#packet-risk-at-release) averages
losses and first recoveries at the transmission selected by the controller.
It uses `failureCap` and `retryLimit` from the same population. Host,
link, channel and application switch rates can all differ in the proof of
the controller's revision prices.

## Historical audit at `8e3ed40`

This is an inventory of the model at `8e3ed40`. All values below describe
the code at that revision. None came from network or device measurements.
A draw can have continuous support and still express a strong prior.
For instance, at every target switch the prior puts about 95% of its mass
between 25 and 99 ms, independently of the application.

### Findings at the audited revision

1. **The world fixes the population.** The product measure provides independent
   standard random inputs. The map from those inputs to physical quantities
   embeds the centers, dispersions, correlations and caps below. No deployment
   can change them. An unconditional result under that law covers one choice
   of the population.
2. **Switches refresh only part of the hierarchy.** The regime-indexed
   random inputs change. The endpoint, route, OS and channel scores, oscillator
   hyperparameters, modulation timescales, switch rates, static propagation
   and NIC splits, beacon periods, report correlation times and quantization
   steps persist. Changing a link's noise amplitude and changing the population
   from which its timescale is drawn are distinct operations.
3. **The controller and cost bounds depend on these choices.** A change confined
   to the simulator would leave the controller forecasting with a different
   population. Several proofs contain the resulting moments as literal
   fractions. See the dependency list below.
4. **The evaluator approximates the process law.** The bridge at this revision
   has 18 named scalar equalities for 76 kernel definitions. That count measures
   direct coverage in that file only. Other proofs can use a formula by
   reduction. There is no full path-law or floating-point equivalence result.

### Physical assumptions at the audited revision

The line numbers refer to [UnifiedWorld](../lean/Unisono/Spec/Models/UnifiedWorld.lean)
at the audited revision. Times are in seconds unless marked. The table
gives the center at zero latent scores. A log spread multiplies a standard
normal before exponentiation. A logit is transformed by the logistic function.
The scores are dimensionless. Products such as a pause bias times a backlog
must carry the resulting physical units.

| Lines | Family | Fixed choices |
|---|---|---|
| 579–624 | Network and propagation | Shared and private weights 0.8 and 0.6 give distinct hosts correlation 0.64. The larger endpoint score drives the pair. Round-trip floor 1 ms with network coefficient 1.4, route coefficient 0.49, residual log spread 0.35. The self floor is 100 µs. Split spread has cap 0.9, logit intercept −1.2, network slope 1.4, route multiplier 0.4 inside that slope, residual 0.3. The self split spread 0.1 is unused in the self split. |
| 684–695 | NIC | 50 µs scale, network coefficient 0.5, log spread 0.4. Half the scale is split by a logistic draw of slope 0.5. |
| 700–735 | Oscillators | 15 ppm skew scale and 5 ppm wander amplitudes, log spread 0.4. Two bands centered at 300 and 1,200 s, spread 0.4. Host offset scale 1,000 s, spread 0.5. Device coupling is logistic of a unit normal. The 500 ppm log-rate cap is a separate wide physical bound. |
| 807–839 | Regimes and modulation | Host, directed link and channel median rates 1/300 per second, target 1/600, all with log spread 1. Modulation times 120 s or 180 s, log spread 0.6. Independent Poisson clocks given rates. Devices use their host's clock. |
| 845–889 | Host pauses and medium storms | Joint load cap ¼, logits −7 + 1.5 OS and −6.5 + 2 network. Residual 0.4 and logistic modulation slope 0.5. Mean durations 2/12 ms and 20/180 ms, OS or network slope 0.6 or 0.4, log spread 0.4. Mixture logits 1.5 with noise 0.5 and storm adjustment −network/3. |
| 899–950 | Link pauses and outages | Joint cap ¼, logits −6 + 1.4 network and −7 + 2 network. Residual 0.4 and logistic modulation slope 0.5. Duration centers 10/50 ms and 30/220 ms, network slope and spread 0.4. Same mixture structure as host episodes. |
| 953–981 | Loss bursts and shared interference | Loss cap ½, logit −5.5 + 2 network, 25/60 ms. Channel cap ¼, logit −6 + 1.8 channel, 45/350 ms with slope 0.4. Residual and duration spreads 0.4, modulation slope 0.5, mixture logit 1.5 with noise 0.5 and channel adjustment −channel/3 for interference. |
| 984–1015 | MAC stalls and beacon buffering | Stall cap ¼, logit −12 + 3 network + 0.4 noise, mean 5 ms with log spread 0.6. Beacon period 100 ms with spread 0.2. Amplitude cap 0.9, logit −12 + 4 network + 0.4 noise. |
| 1031–1055 | Persistent timestamp bias | Load cap ¼, logit −11 + 1.5 OS + 0.4 noise. Mean duration 2 s and magnitude 50 ms, log spreads 0.5. Equal sign probabilities. |
| 1059–1080 | Dynamic propagation | Pair, directional and jump scales 40/20/40 µs. Network slope 1.6 with extra directional route input 0.3, spread 0.35. Route jump rate 1/120 per second, spread 0.8. |
| 1096–1144 | Jitter | TX/RX and link redraw rates 10 and 15 per second with slope 0.5, spread 0.4. TX/RX, link and packet scales 80/100/80 µs, network slope 1.6, spread 0.35. Volatility logit −0.5 + 0.5 noise. |
| 1160–1211 | Retry, coupling and loss | Failure cap 0.6, logit −3.2 + 2 network + 0.5 noise, modulation 0.5 and ⅓, unit boosts for either storm. Five attempts and backoffs 0/1/2/4/8. Slot 0.5 ms, slope 1.1 and spread 0.35. Coupling logit −2.5 + 2.5 score, jitter boost log center −1 + 1.2 score, noise 0.4 and modulation 0.2. Independent drop logit −12.5 + 3 network + 0.8 noise, modulation slope 0.5. |
| 1315–1348 | Device reports and callbacks | Both scales 100 µs with log spread 0.4, callback OS slope 0.5, volatility as for jitter. Report correlation 2 s with spread 0.6. Quantization 0.5 ms with spread 0.5. Outlier cap ½, logit −5 + 0.4 OS + 0.3 noise + 0.5 bounded modulation. Outlier size 1 s with spread 0.6. Pause multiplier 0.005, OS slope 0.6 and spread 0.4 times a signed factor. |
| 1353–1365 | Target and startup | Target median 50 ms, log spread 0.35. It stays constant until the next target switch. Playback startup standard deviation 250 ms. The target GP, its timescale and target draw 1 have no effect. Only quantization phase 0 is used. |

### Which numbers encode a choice?

The number of independent inputs follows from a choice of factorization.
At this revision host indices 0–3 drive two loads and their modulation,
4–9 drive two pairs of means and mixture weights, 10–15 drive TX and RX
redraw rate, scale and volatility, and 16–17 drive storm coupling and jitter.
The link uses 30 coordinates plus two for MAC stalls and one for beacon
amplitude. Each device uses eight plus four for persistent bias. The channel
uses five. The target uses one of two allocated coordinates. The zero-based
indices specify identities. They carry no physical units.

Two exponential components, a shared channel, the choice of Gaussian drivers,
the maximum of endpoint scores and the independent coordinates are structural
assumptions. They need a rationale too. For the channel the log ratio of
the two means is `log(350/45) + 0.4 (Z₂ − Z₁)`. The common channel score
cancels, so the median ratio is 7.78 even after averaging over that score.

By contrast, unit variance for a standardized innovation and unit rate for
an event clock before time change are normalizations. The equation
`r₁ d₁ + r₂ d₂ = load` follows from splitting event intensity according
to the mixture weight. It determines the normalizing denominator. It
does not determine the two means, weight or load. Queue stability calls for
a load below capacity but does not single out ¼.

### Dependencies at the audited revision

- [Physics kernel](../lean/Unisono/Spec/Models/UnifiedWorldKernel.lean),
  [real-valued bridge](../lean/Unisono/Spec/Models/UnifiedWorldKernelBridge.lean)
  and [native sampler](../lean/UnifiedEval.lean). The sampler also encodes
  startup 0.25, the sender's channel offset 1/20000, fifth-power retry loss
  and the coordinate layout. Its finite history, empty initial queues,
  frozen rates per mesh cell, interpolated paths, block timelines and finite
  drain introduce separate approximation errors. The CLI's three hosts,
  two speakers, weights and algorithm settings are benchmark inputs.
- [Controller](../lean/Unisono/Solutions/Adaptive/UnifiedAlgKernel.lean).
  `deliveryPrediction` and `probeReference` use the zero-score propagation
  floor. `carryReference` uses the target second moment divided by its mean.
  `pathRenewalRate` and `decisionRenewalRate` use the rate means. Forecasts
  substitute zero for unobserved scores. These are prior assumptions,
  distinct from observing a sampled hidden state. The 0.1 slope floors,
  quarter-window cutoffs, age and slope margins also need separate review as
  controller choices.
- [Forecast and bound kernel](../lean/Unisono/Solutions/Adaptive/UnifiedBoundKernel.lean).
  Review `rttLogVariance` (2.3226), `rttZ`, the 0.9 split support, tilt
  coefficients, `backgroundLossCaps`, `densityLossCaps`, `disruptionMoments`
  and `medianLinkForecast`. Forecast floors of 1 µs for jitter, 0.01 for
  coupling and 0.1 for quiet time are separate algorithm choices.
- [Moment bounds](../lean/Unisono/Solutions/Adaptive/UnifiedFullPriorDisturbances.lean),
  [gauge](../lean/Unisono/Spec/Models/UnifiedWorldGauge.lean),
  [lower bounds](../lean/Unisono/Spec/Models/UnifiedWorldLower.lean),
  [distribution laws](../lean/Unisono/Spec/Models/UnifiedWorldLaws.lean),
  [target revisions](../lean/Unisono/Solutions/Adaptive/UnifiedTightRevisions.lean)
  and [Bellman tail](../lean/Unisono/Bellman/Overflow.lean) use specialized
  moments or bounds. For example, `200/9 + 20/7` in the channel rate bound
  is the sum of reciprocals of the 45 and 350 ms centers. The fourth target
  moment for median `a` and log spread `s` is `a⁴ exp(8s²)`.

A proper probability law on positive time scales cannot be uniform over
every decade without limits. Each decade would have the same probability
and the sum could never be one. The outer distribution therefore needs
explicit physical information. The inner processes should draw scales,
rates and dependencies from that distribution. An implementation should
expose the outer assumptions, share each transform between real analysis
and simulation, keep sampled values out of decisions and state which law
each guarantee covers.
