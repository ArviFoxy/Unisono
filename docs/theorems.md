# Lean proof guide

The [problem specification](specification.pdf) defines the streaming task.
[Research](../lean/Unisono/Research.lean) is the public Lean entry point.
The library also builds [Production](../lean/Unisono/Production.lean) and
[Components](../lean/Unisono/Components.lean). The [audit](../lean/Unisono/Audit.lean)
checks imported project declarations against the standard Lean axioms
`propext`, `Classical.choice`, and `Quot.sound`. A successful audit says
nothing about the numerical size of a bound. The audit also checks the
objective fields in the specification and the shared evaluator, and
checks that each enters the corresponding cost calculation.

**Current clock estimator.** [Clock updates across a rotation](#clock-updates-across-a-rotation)
compares the new rule with `e44b33f`. The [playback bounds](#which-probes-cover-playback)
and the tables of [remaining receiver costs](#paying-for-timing-from-receiver-estimates)
below use the new rule. Earlier worked examples, including the intermediate
charges for packet and queue failures, use the longer history of
`e44b33f` or the specific revisions identified with those experiments.
Their numerical values can change with the history length.

**Replay versions.** The [refill experiment](#overlap-between-delivery-and-refill)
compares a rejected change with the sender at `5d9f890`. The current
sender extends the [fractional delay review](#holding-a-delay-between-two-grid-points)
with an estimate of the lag and pace at each moving receiver.
The 64-draw HiFi tables and
the counts of 320 timer commitments in the older analyses below
predate that rule. The [scheduled copy comparison](#timing-a-copy-before-feedback),
the Video buffer examples and the four-profile reading balance below
use the sender with delayed copies. Older simulation examples in this
guide record earlier controller revisions. Adding a packet changes
the ordinals used by later draws, even on the same seed.

## 1. End-to-end research

### World and cost

[`Weights`](../lean/Unisono/Spec/Objectives.lean) has five independent
coefficients for synchronization, latency, tracking, roughness and
missed samples. Each non-source output counts once, wherever it occurs.
A position jump adds only the source frames skipped beyond those
already charged, or replayed. The roughness term still measures the
change in speed between consecutive continuous steps, including across
a gap. [`cost_eq_longRun_accruedCost`](../lean/Unisono/Spec/AccruedCost.lean)
forms the weighted sum on each prefix before taking the long-run rate.

The [world definition](../lean/Unisono/Spec/Models/UnifiedWorld.lean)
maps a deployment, a [population law](../lean/Unisono/Spec/Models/WorldPrior.lean)
and a draw from `unifiedMeasure` to event timelines. The measure supplies
standardized innovations. The law supplies their physical transforms.
`TimingSupport` checks the domain of those transforms.
The kernel equalities, expected switch counts and target moments accept
a supplied law. In particular, [`targetFourth_capture`](../lean/Unisono/Bellman/Overflow.lean)
integrates the fourth target moment at a frame's random capture time.
The clock construction is measurable and ignores the target marks.
For median `a` and log standard deviation `s`, the moment is
`a⁴ exp(8s²)`. This argument does not assume independence between frames.

[`unifiedWorld_wellPosed`](../lean/Unisono/Spec/Models/UnifiedWorldLaws.lean)
applies to any supported population and finite deployment. It proves
integrability of the propagation floor, target, packet jitter and callback
jitter at fixed arguments. For [all eight episode processes](unified-world-audit.md#evaluation-and-proofs),
the guarded paths equal the sampled ones almost surely. Each process
can leave a nonzero backlog at time zero with positive probability.
For a load cap `ρ` in `(0, 1)`, the proof tests cumulative work against
the intermediate rate `(1 + ρ) / 2` at times growing by a factor
`2 / (1 + ρ)`. The probability bounds on exceeding that rate are
summable. Monotonicity then controls the backlog between test times.

The [five queue proofs](../lean/Unisono/Solutions/Adaptive/UnifiedFullPriorDisturbances.lean)
bound expected added work and the probability of new work over any interval
for a supplied population. Let G be the stationary Gaussian driver
at a time independent of its path, and A the independent amplitude.
Reflecting G replaces exp(A tanh G) by cosh(A tanh G) in the mean.
Every nonconstant term in the cosh series contains at least two powers
of tanh G. Hence

    cosh(A tanh G) ≤ 1 + (cosh A − 1) tanh² G
    E[tanh² G] ≤ 1 − E[exp(−G²)] = 1 − 1/√3.

For any upper bound m on E[cosh A], the
[shared proof](../lean/Unisono/Solutions/Adaptive/UnifiedQueueModulation.lean)
bounds E[exp(A tanh G)] by H(m) = 1 + (m − 1)(1 − 1/√3).
Only the excess over one receives the discount. The argument permits
correlation across time. It applies to a sum or integral of pointwise
charges, while a maximum selected using the driver needs its own proof.

For queue modulation width w, reflecting the regime mark about zero
centers the sigmoid amplitude at 1/2. The sigmoid range and its
derivative give two bounds on the remaining cosh moment. Together
they give the following factor relative to peak modulation.

    α(w) = exp(−1) H(cosh(1/2) min(cosh(1/2), exp(w²/32)))

[`callbackFourth_capture`](../lean/Unisono/Solutions/Adaptive/UnifiedDeviceLaws.lean)
bounds the fourth moment of callback jitter at a random capture time by
`24 a⁴ exp(4 + 8(b² + s²))`, where `a`, `b` and `s` are the callback median,
host slope and log standard deviation. The capture clock ignores the
current exponential draw and the regime's scale mark.

[`longRun_allowance_le`](../lean/Unisono/Solutions/Adaptive/UnifiedTightDisruption.lean)
combines those moments under the full prior for any supported population.
For one destination it bounds the long-run expected charge in frames per
second before admission. A block can be charged for several busy queues
and for spilling beyond the callback deadline. The bound is

```text
α B exp(2κ) (L / g + 2J) + ν exp(κ) M r / g⁴,    g = exp(−κ) B / ν
```

Here `B` is the capture block size, `ν` the sample rate and `κ` the clock
log-rate bound. The [evaluator](../lean/Unisono/Solutions/Adaptive/UnifiedBoundKernel.lean)
computes the modulation factor `α`, peak work and episode rates `L, J`,
callback fourth-moment bound `M` and spill factor `r`.

### Device reports

The [report process](../lean/Unisono/Spec/Models/UnifiedWorld.lean) uses one
quantization grid and phase per device. For step median `q` and log spread
`s`, the [expected squared half-step](../lean/Unisono/Solutions/Adaptive/UnifiedTightDevMoments.lean)
is `(q/2)² exp(2s²)`. This bounds the squared quantization error at every
sample time, even if the phase repeats across the whole window.

Let `m, u` be the median and log spread of the Gaussian report scale and
`b, w` the center and width of the volatility logit. The OU report path
and its modulation path keep their own sampled correlation times. At each
host switch the device redraws the scale and the volatility mark. With
`σ` the sigmoid, the [sixth moment bound](../lean/Unisono/Solutions/Adaptive/UnifiedTightDevSharp.lean)
for this Gaussian error is

```text
a  = 6 w / 4
V  = H(min(cosh(6), cosh(6 σ(b)) (exp(a²/2) + a/2)))
M₆ = 15 m⁶ exp(18u²) V
```

The factor 15 is the sixth moment of a standard normal. The sigmoid has
slope at most 1/4. H applies the same stationary Gaussian bound as
for queues. For a standard normal mark `Z`, the change from the
center costs at most `exp(max(0, aZ))`. The inequality
`exp(max(0, aZ)) ≤ exp(aZ) + a(1−Z)²/4` gives the second branch inside H
without a grid. The first branch uses the sigmoid's range.

[`reportSixth_capture`](../lean/Unisono/Solutions/Adaptive/UnifiedTightDevClosedLoop.lean)
and [`reportSixth_playback`](../lean/Unisono/Solutions/Adaptive/UnifiedTightOutDevL2.lean)
establish a weighted form at each actual frame time. If `Xᵢ` is the
report error and `Zᵢ` its regime's standard normal scale mark, put
`Yᵢ = exp((6−q)u Zᵢ/2)`. Then

    E[Xᵢ⁶ / Yᵢ²] ≤ B(q) = 15 m⁶ exp(q²u²/2) V.

For at most `N` reports in a window of duration at most `W`, let
`A ≥ E[maxᵢ Yᵢ]`. Applying Young's inequality to the report with
largest squared error gives, for every positive `t`,

    E[maxᵢ Xᵢ²] ≤ 2t A/3 + N B(q)/(3t²).

Minimizing over `t` gives `(N A² B(q))^(1/3)`. At `q = 6`, all
weights equal one. At `q = 2`, each regime contributes one weight
`exp(2u Z)` to a sum bounding the maximum. The clock endpoints ignore
the scale marks and the switch process. With mean host switch rate
`λ`, the expected number of regimes is at most `1 + λ W`. Hence
`A = (1 + λ W) exp(2u²)` suffices. The
[window proof](../lean/Unisono/Solutions/Adaptive/UnifiedReportWindow.lean)
takes the smaller bound, allowing correlated reports.

    M(W) = 15 m⁶ V min(exp(18u²), (1 + λ W)² exp(6u²))
    E[maxᵢ Xᵢ²] ≤ (N M(W))^(1/3).

The evaluator also shows the single-report second moment cap `m² exp(2 + 2u²)` and the squared pause coefficient
envelope `p² exp(2(h² + v²))` for pause median `p`, OS slope `h` and log
spread `v`. A large OS score can make the response and backlog large
together. Multiplying their marginal moments would miss this dependence.

### Work already in the queue

At a report time, let `Y(s)` be the work arriving in the previous `s`
seconds. Backlog exceeds `x > 0` only if `Y(s) > x + s` for some `s`.
Fix the regime and intensity paths. With load bounded by `ρ < 1`,
the centered work must then cross `b(s) = x + (1 − ρ)s`.

The [maximal inequality](../lean/Unisono/Solutions/Adaptive/UnifiedQueueMaximal.lean)
scans the past on a grid of spacing `h`. At the first crossing it
charges one and stops. Otherwise it carries the squared centered work
divided by the squared boundary. The new centered increment is independent
of the work already examined, so the cross term integrates to zero.
A step from `s` to `s+h` adds at most its variance divided by
`b(s)b(s+h)`. Each interval enters once. The coefficients telescope by the identity

```text
h / (b(s)b(s+h)) = (1/b(s) − 1/b(s+h)) / (1 − ρ).
```

Rounding a lookback up includes all the original work. It increases
service by at most `h`, so every strict crossing is eventually detected
as the mesh shrinks and the grid extends into the past.
[The switched process](../lean/Unisono/Solutions/Adaptive/UnifiedFullPriorMoments.lean)
has the required independent increments at fixed intensities. The
[weighted bound](../lean/Unisono/Solutions/Adaptive/UnifiedTightDevSharp.lean)
averages over the random intensities, switches and observation times.
It keeps any shared OS mark in the variance calculation. If the mean
weighted variance per second is at most `2C` at every time, the weighted
tail is at most `2C / ((1 − ρ)x)`. Here the factor two comes from the
second moment of an exponential duration. Integrating this tail against
`2x` up to a cap `B` gives `4BC / (1 − ρ)` for the clipped second moment.

### Timestamp error from host pauses

Let `a, b, s` be the intercept, OS slope and logit spread of `osLoad`.
Let `d₁, d₂, g, t` be the two medians, OS slope and log spread of
`osPause`. Write `c` for the host load cap, `w` for the modulation width
and `λ` for the population mean host switch rate. With `p, h, v` as above,
the [joint moment proof](../lean/Unisono/Solutions/Adaptive/UnifiedTightDevBiasSharp.lean)
uses the following factors.

```text
D = (1 − 1/√3) p² exp(2v²)
P = c exp(a + 1 + ((2h + b)² + s²)/2)
A = P α(w)
V = c (d₁ + d₂) exp(a + 1 + ((2h + b + g)² + s² + t²)/2)
F = 2 / (1 − c)

M₀ = 2 B F V
M₁ = 2 B Wᵢ A
E[window envelope²] ≤ D (1 + λ Wᵣ) (√M₀ + √(M₀ + 2M₁))² / 4
```

The report must pass the backlog cap B. Let x be the backlog at the
start of the window, z = min(B, x) and y the total new work. Service
can only lower the queue, so every accepted report sees at most
q = min(B, x + y). Since q ≤ z + y and q ≤ B,

    q² ≤ q z + B y
    (2q − z)² ≤ z² + 4 B y.

After factoring out the common regime allowance, M₀ bounds the
weighted second moment of z and M₁ bounds the weighted mean of
2 B y. Both use the same host weight. Applying the L² triangle
inequality to 2q = z + (2q − z) gives the formula above.
This allows a large initial queue and a burst of new arrivals to
occur on the same host.

[`lintegral_pauseWorkSq` and `pauseWorkSq_saving`](../lean/Unisono/Solutions/Adaptive/UnifiedTightDevBiasSharp.lean)
prove the moment bound and its improvement over adding M₀ and M₁.
Before multiplying by the device and regime factors, the saving
is exactly (√(M₀ + 2M₁) − √M₀)² / 4. The capture and playback spans
can differ and neither calculation assumes a delivery rate.

For a standard normal mark `Z`, `tanh² Z ≤ 1 − exp(−Z²)` gives the
factor in `D`. The shared OS slopes add before squaring in `P` and
`V`. Old work uses the peak load and duration bound. New work uses
the average over the stationary modulation and its amplitude mark.

[`pauseWindow_capture`](../lean/Unisono/Solutions/Adaptive/UnifiedTightDevClosedLoop.lean)
and [`pauseWindow_playback`](../lean/Unisono/Solutions/Adaptive/UnifiedTightOutDevL2.lean)
apply this inequality at the clock-selected windows on each host. The
[shared span calculations](../lean/Unisono/Solutions/Adaptive/UnifiedAlgKernel.lean)
give the backlog cap `B`, regime-selection span `Wᵣ` and new-work span
`Wᵢ` in seconds. The capture buffer and the last playback block extend
the time for work to arrive after the last report mark has been chosen.
The evaluator prints the squared envelope in ms² and its square root in ms.
These are bounds on one timestamp error term. Combining them with the
other contributions to playback cost requires a common population.

### Outliers in a median window

An outlier majority needs at least `q = h + 1` corrupted reports among
`L = 2h + 1`, where `h = devWinHalf`. The uniform draws that trigger
outliers are independent. Their thresholds are correlated through the
host OS score, the regime marks and a continuous Gaussian process.
Let `c = outlierCap`, `a = outlier.intercept + |outlierMod|` and
`v = outlier.slope² + outlier.sd²`.

For any order `1 ≤ m ≤ q` and tilt `0 ≤ η ≤ 1`, the
[factorial moment argument](../lean/Unisono/Solutions/Adaptive/UnifiedTightDevL2.lean)
gives the following bound.

```text
P(at least q outliers) ≤ choose(L,m) / choose(q,m)
                         × cᵐ exp(a m η + v (m η)² / 2)
```

The proof uses `sigmoid(x) ≤ exp(η x)` and bounds the modulation by its
range. Jensen's inequality handles repeated marks across the window.
Counting subsets of size `m` gives the binomial ratio. The size of a
timestamp jump does not enter the probability of triggering it.

For each order the exponent is minimized at `η = clamp(−a/(m v), 0, 1)`.
The [evaluator kernel](../lean/Unisono/Solutions/Adaptive/UnifiedBoundKernel.lean)
accumulates consecutive binomial ratios in log space and keeps the
smallest bound, including one at order zero. `outlierMajority_isLeast`
proves the minimum over this family. The true majority probability can
be lower. The estimate applies to [playback](../lean/Unisono/Solutions/Adaptive/UnifiedTightOutDevL2.lean)
once the window is full. For [capture](../lean/Unisono/Solutions/Adaptive/UnifiedTightDevClosedLoop.lean)
the union bound covers up to `2D + 1` candidate windows with search
radius `D`, capped at one. Startup blocks retain their separate allowance.

### Persistent timestamp bias

At a host switch each device redraws a load, a duration mean and a signed
magnitude. The [moment bounds](../lean/Unisono/Solutions/Adaptive/UnifiedFullPriorDisturbances.lean)
integrate all three draws. Write `(b, a, s)` for the intercept, host loading
and residual spread of `biasLoad`, and `ρ` for `biasCap`. Let `(d, u)` and
`(m, v)` be the median and log spread of `biasDuration` and `biasSize`.

| Quantity | Population expression |
|---|---|
| Work per second, upper bound | `L = ρ exp(b + (a² + s²)/2)` |
| Episode starts per second, upper bound | `J = L exp(u²/2) / d` |
| Load times mean duration in seconds, upper bound | `C = L d exp(u²/2)` |
| Squared magnitude in seconds squared, expectation | `A = m² exp(2v²)` |

Short episodes increase the start rate. Long episodes leave more old
work. Both terms grow with log spread. Let `K = 2/(1−ρ)`. Start the
lookback `y` seconds before the window. For bias to be active, either
[earlier work](#work-already-in-the-queue) exceeds `y` or a new episode
starts in the next `y + W` seconds. The resulting bound is
`K C / y + J(y + W)`. Choosing `y = √(K C / J)` gives

```text
p(W) = min(1, 2 √(K C J) + J W)
```

The [window bound](../lean/Unisono/Solutions/Adaptive/UnifiedTightDevBiasSharp.lean)
on the expected squared envelope is `A p(W) (1 + λ W)`, where `λ` is the
mean host switch rate. The last factor accounts for the initial regime
and subsequent redraws. The activity factor can reach one near saturation.

The [shared evaluator](../lean/Unisono/Solutions/Adaptive/UnifiedBoundKernel.lean)
uses `biasWindow_fixed` at one nominal block duration for its diagnostic.
[`biasWindow_capture`](../lean/Unisono/Solutions/Adaptive/UnifiedTightDevClosedLoop.lean)
covers the actual search window at random capture times. It uses the
clock-rate limit to bound elapsed time and proves that the clock does
not depend on the episode or switch draws. Both statements average over
the full population. This term covers persistent bias only. Quantization,
pause-dependent errors and other report noise enter separately.

### Combined timestamp window

[`timestampWindow_capture`](../lean/Unisono/Solutions/Adaptive/UnifiedTightDevClosedLoop.lean)
and [`timestampWindow_playback`](../lean/Unisono/Solutions/Adaptive/UnifiedTightOutDevL2.lean)
bound the expected square of the error envelope used when the median
has a clean majority. The expectation is over the full law at any block.
No conditioning on a clean majority is used. A corrupted majority and
startup are charged separately in the controller analysis.

For a lognormal scale `d`, write `r(d) = exp(log d.median + d.logSd²)`.
The [clock proof](../lean/Unisono/Solutions/Adaptive/UnifiedTightDevL2.lean)
integrates the persistent skew times its standard normal driver and the
two bounded wander bands. A host and an independent device oscillator
each have log-rate RMS envelope at most `S = r(skew) + 2 r(wander)`.
The actual device follows a convex combination of the two rates. The
square of their maximum absolute value is bounded by the sum of their
squares. This gives the factor `√2` below without fixing the coupling.

Let `Q`, `P` and `B` be the squared quantization, host pause and persistent
bias bounds above. Write `κ` for the physical log-rate limit and `δ` for the
local block duration. The report noise uses the same time span `W` as the
bias window, bounded by `exp(κ) (N − 1) δ`. The
[shared kernel](../lean/Unisono/Solutions/Adaptive/UnifiedBoundKernel.lean)
uses Minkowski's inequality to sum the five RMS bounds in seconds.

```text
RMS ≤ √Q + (N M(W))^(1/6) + √P + √B + exp(2κ) d δ (1 + √2) S
```

| Window | Reports N | Extrapolation in blocks d |
|---|---:|---:|
| Capture with search radius D | 2D + 2h + 1 | 2h |
| Playback | 2h + 1 | 2h + 1 |

The helper `timestampRms_real` proves the identity with the evaluator's
formula over real numbers. The printed values use floating point.
`--dev-win-half H` sets `h` for both the simulation and the bound. A
longer window can reduce the outlier probability while increasing the
allowance for noise, pauses, bias and drift.

For the 48 kHz HiFi example, using the Gaussian second moment in
the report calculation reduces the capture noise allowance from
0.851 to 0.757 ms and playback noise from 0.546 to 0.485 ms.
The same refinement to queue loads reduces the pause allowance
from 1.167 to 1.135 ms on capture and from 0.355 to 0.351 ms on
playback. The combined RMS allowance on covered frames falls from
4.963 to 4.770 ms. These Float evaluations use the supplied replay
prior. They describe uncertainty in the timing proof.

Once the window is full, let `E` be the five-term RMS cap, `p` the
majority probability bound and `C` the deterministic cap on a bad
window. The reported read RMS cap is `√(E² + C² p)`.
[`captureReadSq_le`](../lean/Unisono/Solutions/Adaptive/UnifiedTightDevClosedLoop.lean)
and [`playbackReadSq_le`](../lean/Unisono/Solutions/Adaptive/UnifiedTightOutDevL2.lean)
prove the second-moment inequality for the respective read envelopes
at any fixed block after startup. They allow the bad event and the other
error terms to be dependent.

### Timestamps on played frames

For each covered frame, take the first adjacent sample pair that brackets
it. At each endpoint add the absolute errors of the two device reads
used by the controller. The capture error includes extrapolation from
the retained reference to the sample position. The playback error uses
the origin computed at that sample's callback, in the speaker host's
clock. Take the larger endpoint sum and square it. An uncovered frame
has zero timestamp charge and is accounted for separately as missed audio.

[`unifiedTightSolution_timestamp_longRun_sq_le`](../lean/Unisono/Solutions/Adaptive/UnifiedTightOutDevL2.lean)
bounds the long-run integral of this charge on accrued capture frames,
for each speaker under any supported law. The denominator is elapsed
time, with each frame weighted by its capture duration. This is different
from averaging over successful plays alone.

* [`unified_capDevErrSup_longRun_sq_le`](../lean/Unisono/Solutions/Adaptive/UnifiedTightDevClosedLoop.lean)
  bounds capture with incomplete initial windows, reference drift and rounding.
* For a playback block of length `L`, either endpoint can belong to the
  block. The first sample of such a pair has `L + 1` possible positions.
  Charging each frame once to the larger endpoint gives at most
  `(L + 1)(1 + u) + 1` frames, where `u` is the speed bound. After the
  clock conversion the coverage factor is `exp(κ)(1 + u + (2 + u)/L)`.
* The [shared evaluator](../lean/Unisono/Solutions/Adaptive/UnifiedAlgKernel.lean)
  uses `timestampFrameSq = (√captureFrameSq + √playbackFrameSq)²`.
  The two errors may be dependent. The native RMS display uses floating
  point and is subject to rounding.

`unifiedTightSolution_playTime_error_split` relates this device term to
playout time for every played remote frame and for local frames past the
initial scheduling window. It keeps the sender clock correction error,
the controller's guard tolerance, clock stretch and sample rounding
separate. A bound for device reads alone cannot certify synchronization.

### Clock correction on played frames

For a remote speaker, a valid probe has nonnegative reply lag and
finishes within one quarter of the synchronization window. The sender
also rejects round trips longer than twice the latency limit. It
compares half the stored round trip **plus** the magnitude of its
extrapolation against the admission budget.

The [controller](../lean/Unisono/Solutions/Adaptive/UnifiedAlgKernel.lean)
uses one cutoff t. The sender cannot infer that peers are silent from
the latest offers. A peer can still play the same frame on an earlier
announcement. With R speakers, admitting one speaker adds at most R−1
pairs. Dividing by R² in the group cost gives a coefficient of
`p = c.sync × (R − 1)/R` per offered speaker before the outer average.

Let x be the offered radius, k be `syncRisk` and B be `c.missed × rate`.
For two distinct remote hosts, [reflection of one static path split](../lean/Unisono/Solutions/Adaptive/UnifiedTightStatic.lean)
gives an exact identity before conditioning on playback. The mean
square of the difference of the two signed propagation offsets is
the sum of their mean squares (`staticOffset_pair_integral_eq`).
Shared hosts have identical static offsets. Selection by the sender,
queueing, clock extrapolation and later playback can change this
calculation.

The sender uses this sum as a forecast. It assigns k × x² to its
offered estimate and k × t² to a peer that may still have a valid
command. The forecast ranges from no overlapping peer to full
overlap. The predicted savings per speaker-second range from lo to hi.

```text
hi = B − c.latency × x − k × c.tracking × x²
lo = hi − p × k × (x² + t²)
```

Admitting risks losing `max(0, −lo)`. Declining risks losing
`max(0, hi)`. A nonnegative midpoint favors admission. For positive
miss price, t is the largest x in [0, maxLat] that passes this midpoint
test when x itself is the common cutoff.

```text
q = k × (c.tracking + p)
t × (c.latency + q × t) ≤ B
```

The [sender's admission calculation](../lean/Unisono/Solutions/Adaptive/UnifiedTightDeadline.lean)
uses a rationalized quadratic root.
The cold delivery forecast and the ready bit both use t. Freshness,
extrapolation and a nonempty schedule still matter at send time.

For any x in the latency horizon, the implemented comparison x ≤ t
minimizes worst regret between the two bits at the **fixed** peer limit t.
[`admissionOffer_regret`](../lean/Unisono/Bellman/Admission.lean)
gives its value `max(0, (hi − lo)/2 − |(lo + hi)/2|)`. There can be ties
even above t when the midpoint is constant. This is a timing proxy.
The [timing bound](../lean/Unisono/Bellman/Timing.lean) charges the full
admitted radius and allows overlap on every played frame.

**Dependence between clock errors.** Keep x, t and the decision fixed.
Among all joint forecasts satisfying the two mean-square budgets,
[`dependentOverlapPrice_isGreatest`](../lean/Unisono/Bellman/Admission.lean)
gives a largest pair price of p × k × (x + t)². Cauchy–Schwarz gives
the upper bound. The constant errors √k × x and −√k × t attain it.
The budgets themselves remain forecasts for the selected playback.

Write J for the worst regret over this wider interval. The decline
price stays fixed because its worst case is still zero overlap.

```text
J(accept)  = max(0, p × k × (x + t)² − hi)
J(decline) = max(0, hi)
increment  = J(chosen) − offerRegret
decisionGap = J(chosen) − min(J(accept), J(decline))
```

For positive miss price, `admissionOffer_decisionGap` proves
0 ≤ decisionGap ≤ increment ≤ 2pktx on admission. Both decisionGap
and increment vanish on a decline. The evaluator counts the cross term
2pktx only on admission. It averages all three values over the same
offers, with zeros for absent estimates. This comparison keeps the
peer limit fixed.

[`admissionOffer_decisionBound`](../lean/Unisono/Bellman/Admission.lean)
uses the cost of declining to bound the price of reversing an
acceptance. Write W = pk(x² + t²) for the original pair price.
The wider pair price is 2W − pk(t − x)². On acceptance, declining
would cost hi(x) ≥ hi(t) ≥ pkt², so

```text
decisionGap = max(0, pk(x + t)² − 2 hi(x))
            ≤ 2 max(0, W − hi(x)) = decisionBound
            ≤ 2pkx² ≤ 2pktx.
```

Thus zero original regret guarantees zero decision gap, even when
the wider forecast raises the cost. At x = t and hi(t) = pkt² the
factor of two is attained. On a decline both the gap and its bound
are zero. Missing estimates also contribute zero.

Tightening the common limit would also change future playback. For
example, replacing p by 2p in q above reduces the 48 kHz HiFi cutoff
from 102.29 to 72.33 ms. Under the unmeasured historical prior,
the Float estimates bound the chance of permanent rejection from
propagation alone at 0.0441–0.0476% per remote speaker with the
original rule and 0.0998–0.1080% with the stricter rule (rounded out).
These intervals come from the propagation formulas. They are distinct
from observed mute fractions. The controller keeps the original cutoff
and all five weights.

Before the sender accounted for recovery after a rejected probe
(commit `37f99e8`), the two limits gave identical output counts and scores in the 32
[warmed replays](#timing-a-copy-before-feedback). Two of 16 HiFi
stress replays differed. The table gives the raw outcome
over both speakers after 40 seconds of warm-up. Each scored interval
lasted 12 seconds. The stress runs used seeds 0–15 with
`--proof-prior --profile HiFi --net-tilt 3 --warm 40 --history 0 --seconds 12 --drain 3 --runs 1 --windows`.
Use `--trace-levels --score-as HiFi` for the initial choices and prices.
For the stricter limit, pass `--sync-risk 6611394215278851 18014398509481984`.
This is the Float ratio for k × (c.tracking + 2p)/(c.tracking + p)
with the example's two speakers and HiFi weights. At that commit it
reproduces both playback traces below. It changes the forecast prices reported by
`AdmissionOffers`, so use the original k for the fixed-limit comparison.
These deliberately tilted examples cannot estimate the population rate.

| Seed | Limit (ms) | Silent outputs | Pair RMS (ms) | Delay on played frames (ms) | Sync cost/s | Total cost/s |
|---:|---:|---:|---:|---:|---:|---:|
| 9 | 102.29 | 0.02969% | 45.25 | 2,012 | 25,583 | 26,006 |
| 9 | 72.33 | 50.86366% | no shared frames | 730 | 0 | 24,442 |
| 13 | 102.29 | 0.00790% | 8.71 | 2,018 | 947 | 1,366 |
| 13 | 72.33 | 3.90006% | 5.00 | 1,173 | 311 | 2,325 |

On seed 9 the stricter limit silenced one speaker throughout the scored
window. The pair charge disappeared, which outweighed the increased
miss cost under these particular HiFi weights. On seed 13 both rules
accepted all 4,800 eligible offers in the scored window. Their histories
had already diverged. At startup the measured round trips were 160.59
and 203.63 ms. The stricter cutoff triggered `coldSyncBlocked` for
both speakers. The sender chose zero delay instead of 2,000 ms.
At the first update in the scored window the choices were still
1,155.2 and 2,000 ms. The local regret calculation cannot price these
later effects by itself.

At the original cutoff, the wider forecast gave zero average
`decisionGap` in each of the 32 warmed replays. On those same
LipSync opportunities, worst regret rose from zero to 1,087.76
per speaker-second. A higher worst cost can leave the best action
unchanged. The two stress examples above had positive gaps of
39,529.77 and 17,119.42 in that forecast. These are comparisons
between two bits at a fixed cutoff, so they cannot predict the
benefit of changing the cutoff throughout a run.

#### When both forecasts agree and the stream still loses

With the controller at `be2f341`, all 64 warmed windows on seeds 0–7
across the eight weight profiles reported zero `decisionGap`. In 57
windows the original regret was already zero throughout. Agreement
between the two forecasts does not imply a good playback decision.

Repeating the 16 HiFi stress runs above on this controller changed
playback on the same two seeds. The stricter limit silenced speaker 0
on seed 9. On seed 13 neither run missed any samples, but pair RMS
rose from 7.33 to 10.38 ms under the stricter limit. These replays
used `--cdf-pairs 1`. For this version the equivalent cutoff test
uses `--sync-risk 1433623328740923 3906265625000000`. It reproduces
the playback results of doubling the peer coefficient in the cutoff
on these draws. Keep the default multiplier to measure the original
forecast regret.

For example, on HiFi seed 1 with `--net-tilt 3`, the sender rejected
all 4,800 offers in the 12-second scoring window. Both speakers stayed
silent. Reversing **one** rejection at handover 8,000 brought back
6.28 seconds of output on speaker 1. The other speaker stayed silent,
so the sync charge was zero. The two forecasts allowed for costly
overlap even though the stream never incurred it.

The table shows separate replays of each rejected clock announcement
at that handover on seeds where a speaker stayed silent. The baseline
uses the original cutoff. A positive gain means lower cost across all
five objectives, averaged over both speakers and the full window.
Restored output counts slots that were silent, before source skips.

| Seed | Speaker | Restored output (s) | Extra skips | Pair RMS after change (ms) | Added sync cost/s | Net gain/s |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 0 | 2.27 | 1 | No shared frames | 0 | 4,526 |
| 1 | 1 | 6.28 | 2 | No shared frames | 0 | 12,494 |
| 8 | 1 | 5.61 | 0 | 33.52 | 4,552 | 6,600 |
| 14 | 0 | 5.96 | 0 | 25.23 | 2,920 | 8,925 |

To reproduce a row, use `--proof-prior --profile HiFi --net-tilt 3
--seed S --runs 1 --warm 40 --history 0 --seconds 12 --drain 3
--cdf-pairs 1 --windows --price-admission 8000 R`, substituting the
seed for S and the speaker for R. Only the bit on that handover
changes. A receiver can keep using a ready estimate after later
announcements decline, until it expires or a newer estimate replaces
it. A useful forecast therefore needs to estimate how long the
decision will affect playback and which peers will play the same
frames. These selected stress draws give no population frequency or
guarantee for a different policy.

#### Releasing one host when all clock offers decline

The sender can test whether **every** speaker is remote and has a
fresh estimate within the latency horizon that fails the usual clock
limit. This is a statement about offers. A receiver may still be
playing with an older estimate.

On that event, each candidate host must have audio already scheduled.
The sender estimates a joint saving for the speakers at that host.
For speaker j let L be its announced delay, T the current target, x
the host's clock radius and dⱼ the startup allowance without transit.
This allowance includes the hardware lead, capture and playback block
lengths, resampler lookahead and configured padding, with a floor of
zero. The radius includes half the measured round trip and an allowance
for extrapolation. The test L ≥ dⱼ + x forecasts whether audio will
arrive in time. The speaker contributes zero if the test fails.

For a speaker passing this test, write λ for the latency weight, β
for tracking, B for the price of a second of missed output at the
nominal sample rate and k for the configured clock risk multiplier.
The forecast allows a common error ε in both timing costs with
E[ε²] ≤ v = k x². Expanding the two costs gives

```text
a = λ + 2β(L − T)
E[cost] = λL + β(L − T)² + a E[ε] + β E[ε²]
forecast saving = B − λL − β(L − T)² − |a| √v − βv.
```

[`ClockRecovery.timing_greatest`](../lean/Unisono/Bellman/ClockRecovery.lean)
proves that the price subtracted from B is the largest compatible
with the forecast second moment bound. A constant error of magnitude √v
in the direction of the slope attains it. When playback is early,
tracking can favor extra delay enough to cancel the latency slope.
The risk budget describes a forecast. The prior need not respect
that budget on frames selected for playback.

The sender adds **signed** savings because one ready bit covers the
whole host. It releases the first host with the largest strictly
positive total, changing only that host's scheduled audio headers,
including copies and repairs. Otherwise it holds. The default sender
continues to hold on this event. `--price-recovery-at B` tests a single
handover and `--price-recovery` repeats the decision including warm-up.
The replay scores all five objectives. Delivery errors, synchronization
within and between hosts, skips, speed changes and the duration of
the release can all change the realized saving.

**Replay results.** With the HiFi options above, replace
`--price-admission 8000 R` with `--price-recovery-at 8000` to test
the sender's choice. On seeds 1, 8, 9, 13 and 14 it changed only
seed 1, choosing speaker 1. Repeating the choice with
`--price-recovery` on seeds 0–15 also changed only seed 1.

| HiFi seed 1 | Misses across both outputs | Output restored on speaker 1 | Extra skips | Miss cost saved/s | Other cost added/s | Net gain/s |
|:--|--:|--:|--:|--:|--:|--:|
| Original | 100% | 0 s | 0 | 0 | 0 | 0 |
| One release at block 8,000 | 73.81% | 6.28 s | 2 | 12,568.63 | 74.43 | 12,494.19 |
| Repeated from startup | 58.89% | 9.87 s | 1 | 19,731.92 | 165.47 | 19,566.44 |

The repeated replay first changed block 215. Its added cost per
second was 156.91 for tracking, 8.56 for latency and less than 0.001
for speed changes. Speaker 0 stayed silent throughout, so there were
no shared frames on which to measure sync. This is still a severe
playback failure. With no tilt and the default CDF grid, the same
warmed replay on seed 0 made no change on any of the eight profiles.

For a startup check, use the tilted seed 1 options with `--warm 0
--seconds 6` and omit `--windows`. HiFi misses fell to 66.17%.
The other seven profiles held. In the earlier clock-only replay at
`4586f79`, Stage released 1,563 batches through the drain and still
missed every output. It had a clock but lacked audio on 217,994 slots.
Video first released during the drain. These individual draws do not
establish a population gain.

On the same tilted seed after 40 seconds of warm-up, the clock-only
Video rule released 9,245 batches including warm-up and drain. Over
the 12 scored seconds it saved 542.83 units per speaker-second on
misses but spent 1,927.66 more on tracking. The loss increased by
1,384.82. The joint forecast held on both Video and Stage. That
avoided the extra Video cost, but both profiles still missed every
output. A better ranking of two bad actions leaves a playback problem.

`ClockRecovery.choice_spec` proves the maximization for the shared
scalar kernel. `forecast_observable` shows that the selected value
uses only the sender's local information. Let F be the positive
winning value divided by the total number of speakers, or zero
when the rule holds.

**What this bounds.** `sender_split` separates the cost of holding
against feasible prescriptions allowed to release **any one scheduled
host** on this event. This includes a host that received a negative
quote. `proposal_mem` checks that the forecast selects from the same
actions. Both sides can reoptimize their future actions. Other sender
choices remain in `otherLoss`.

For exposure e put m = eF. For a pair of continuations let D be the
signed reduction in clipped average cost across all five objectives.
Let z be its conditional mean given the sender's history, and y the
smaller of z and m. Write A for the event z > m. Then

```text
Q(z) = max(0, E[max(0, z − m)] − E[max(0, −z)])
Q(z) ≤ max(0, E[D]) ≤ Q(z) + e E[F]
MSE(D, y) − MSE(D, z) = E[max(0, z − m)²]
Q(z) ≤ √Pr(A) × √(MSE(D, y) − MSE(D, z))
     ≤ √(MSE(D, m) − MSE(D, z)).
```

`cappedBayes_best` proves that y minimizes mean squared error among
local predictions bounded above by m. `cappedBayes_mse` subtracts
the irreducible posterior variance. Applying Cauchy–Schwarz on A
gives `error_le_shortfall`. The earlier two-sided bound follows
by dropping the probability factor and using m itself as the predictor.
The posterior is an analytical benchmark. Its value and the probability
of A have no numerical upper estimate here beyond the coarse bounds.

`release_bounds` and `surprise_le_shortfall` retain the optimization
over feasible policy pairs. The calculation can also use the error
charge given the sender's retained state. `surprise_sum_le` limits
the accumulated uncovered charges to one clipping cap per horizon
without assuming independent handovers.

**Forecast ceiling.** With positive miss price, let s be the largest
fraction of speakers on one host, t the usual clock cutoff and
v₀ = k t². Every contributing delay satisfies L ≥ t + dⱼ. At the
positive endpoint of the error interval, latency alone costs at least
λ(L + √v₀). Averaging both endpoints costs at least λL + βv₀. Thus

```text
Cⱼ = max(0, B − λ(t + dⱼ) − max(λ√v₀, βv₀))
C = max over hosts of the sum of their Cⱼ, divided by the speaker count.
```

The `recovery forecast cap` row evaluates C and the earlier clock
ceiling in cost units per second per unit exposure. For the 48 kHz
examples the Float caps are


| Profile | Clock | Timing C | Smaller cap |
|:--|--:|--:|--:|
| Unit | 0.00 | 23,998.56 | 0.00 |
| HiFi | 23,999.39 | 23,999.13 | 23,999.13 |
| Live | 23,771.89 | 23,647.81 | 23,647.81 |
| LipSync | 23,761.25 | 23,761.11 | 23,761.11 |
| Monitor | 19,102.60 | 16,355.69 | 16,355.69 |
| Video | 8,219.18 | 8,219.18 | 8,219.18 |
| Smooth | 23,771.89 | 23,647.81 | 23,647.81 |
| Stage | 8,077.20 | 0.00 | 0.00 |

When the joint cap is zero, `hold_of_zero` proves the sender holds
and `releaseLoss_of_zero` puts the entire Bellman cost of declining
into the posterior error term. The proof cannot lower that cost by
filtering out inconvenient alternatives.

In the [clock comparison](#synchronization-cost-of-admitting-a-speaker)
below, every speaker's clipped squared radius X equals t² whenever a
release is possible. Any fixed speaker i therefore witnesses that
event, even when the choice of host depends on all estimates.

```text
E[F] ≤ min(C, s × min(P, p k t²)) × Pr(all offers eligible and declined)
E[F] ≤ s × p k × (V + D(i, handover)).
```

With e = α/N over N possible handovers, `rate_le_propagation` pays
the propagation term α s p k V once, plus the corresponding long-run
average excess radius charge. In the two-host HiFi example, s = 1/2.
The Float propagation term per unit exposure is 79.87 cost units/s
from `admission propagation` of 159.74. This prices one part of
[`ClockRecovery.excess_le`](../lean/Unisono/Bellman/ClockRecovery.lean).
The excess radius and posterior error still need numerical bounds.
The theorem compares the deployed controller with feasible policies.
It gives no guarantee for continuously overriding the clock limit.

#### Allowing recovery in the buffer decision

The [first-buffer comparison](#choosing-the-first-buffer) changes the
forecast while holding the clock limit fixed. We replayed the same
HiFi command above with seeds 0–31 and `--trace-levels --score-as HiFi`,
comparing against `37f99e8`. Twenty-five logs were identical. Seven
draws encountered rejection without feedback, five at startup and two
later. In the last 12 seconds, two of those seven had fewer silent
outputs and a lower score. Three paid more for additional delay without
recovering any outputs. Two scores were unchanged.

For these seven draws we also scored all 52 seconds, including startup.
Use the same prior via `--print-proof-prior > prior.json`, then replace
`--proof-prior` by `--prior prior.json` and use `--warm 0 --history 0 --seconds 52`.
The total loss decreased on seeds 14, 20 and 22, increased on 8 and 19,
and stayed the same on 1 and 12. The following rows show raw costs per
speaker-second. Silent fractions use both speakers' output slots.
The additional seed 13 example uses the tighter cutoff above on both runs.

| Seed | Scored time | Silent before | Silent after | Total before | Total after |
|---:|---|---:|---:|---:|---:|
| 19 | Last 12 s | 6.505% | 4.322% | 5,590.01 | 5,225.65 |
| 19 | All 52 s | 4.930% | 4.819% | 4,252.62 | 4,920.41 |
| 20 | All 52 s | 65.426% | 55.249% | 31,621.82 | 26,875.53 |
| 13 (tighter) | Last 12 s | 3.900% | 0.009% | 2,324.73 | 1,831.68 |
| 13 (tighter) | All 52 s | 25.904% | 3.764% | 13,094.14 | 2,862.42 |

Seed 19 starts with 2,000 ms of buffering instead of 1,445 ms. Over the
full run the missed-sample cost falls by 54.03, while sync costs 545.97
more and latency plus tracking cost 175.85 more. Pair RMS rises from
11.77 to 13.42 ms. The shorter window reverses the ranking.
On seed 13 at the tighter cutoff, the final 12 seconds have 105 silent
outputs plus 398 additional skips, compared with 44,928 silent outputs
and no skips previously. Pair RMS rises from 5.00 to 10.58 ms in this
window. On seed 1 both speakers remain silent throughout all 52 seconds.
The forecast cannot admit a receiver whose clock keeps failing the test.
These finite stress draws do not establish a population improvement.

#### Synchronization cost of admitting a speaker

[`syncCost_without_speaker`](../lean/Unisono/Bellman/Admission.lean)
identifies the exact synchronization increment at fixed peer crossings.
For a pair with measured separation d the excess over the proxy is
`max(0, d² − k × (x² + t²))`. An absent crossing contributes zero.
`admissionSwitch_frame_le` adds the weighted excess only on admission.
`separationExcess_rate` bounds its accumulated group contribution for
one selected speaker per frame by the analytic synchronization allowance.
This is part of the same timing bill. Changing a sender bit can also
change which frames play, other speakers on the host and later actions.

For the full Bellman comparison, g is the largest signed gain from
reversing the bit under the proxy, scaled by the chosen exposure.
Only a disadvantage common to every price earns forecast confidence.
For posterior gain z on complete continuations and confidence m, write
E = switchError(m, z). [`admissionPrediction_error`](../lean/Unisono/Bellman/Admission.lean)
pays max(0, g) and keeps the uncovered charge R in `outsideCharge`.

```text
R = max(0, E − max(0, g)) ≤ 1[z > 0] × max(0, z − g)
d = exposure × increment if the alternative changes the sender action, 0 otherwise
R = min(d, R) + max(0, E − max(0, g) − d)
```

`admissionRemainder_le` shows that this retains the quadratic discount
in the switch charge and never exceeds the previous linear allowance.
`admissionRemainder_split` identifies exactly how much of R the wider
forecast can cover. This split does not identify the physical cause
of the loss. With total exposure α, `dependenceUsed_rate` bounds the
limsup of the full-prior sum of min(d, R) by 2αpkt², uniformly over
posteriors and continuations. That term is already included in R.
The part beyond both forecasts remains open and includes future
playback decisions, missing audio, source skips and changes of speed.
`admissionSwitch_le` integrates this charge and preserves credit for
harmful changes with either the full sender history or the retained state.

[`excess_le_overlap`](../lean/Unisono/Bellman/Admission.lean) carries
the local allowance into the infinite-horizon networked comparison.
At handover j for speaker r, write G for the largest gain from reversing
the bit in the timing proxy, before multiplying by the exposure.

```text
G = −lo(x) on acceptance, hi(x) on a decline, 0 without an eligible estimate
offerRegret = max(0, G)
admissionAllowance(r, j) = E[offerRegret] under the full prior
```

`offerRegret_observable` and `offerRadiusSq_observable` show that the
sender's history suffices to compute the local regret and its squared
radius allowance. For positive miss price, `offerRegret_min` proves
that the implemented decision attains the smaller of the two worst
regrets on every draw, using the actual radius x. Every candidate
that keeps the same action has zero gain from changing the bit. The
allowance can overcount if no packet to this host leaves the sender.

For positive missed-audio price, the regret of acceptance increases up
to t and that of a decline decreases above t. If a decline is possible
inside the horizon, continuity gives a tie at t. Since hi(x) ≥ hi(t)
on acceptance and hi(t) ≥ p × k × t², savings cover the peer's
forecast contribution even with full overlap. On a decline the
regret is at most hi(t) = p × k × t². This yields two bounds.

```text
P = max(0, 2 × p × k × t² − hi(t)) ≤ B
admissionAllowance(r, j) ≤ P × Pr(offerRegret > 0) ≤ P
admissionAllowance(r, j) ≤ p × k × E[X],   X = min(x², t²) on offers and 0 otherwise
```

For the second bound let T be the physical propagation round trip,
g the [propagation ceiling](#misses-from-the-propagation-gate), and
D the expected excess squared radius. The sender never observes T.
The proof uses the whole prior, including paths above g.

```text
V = truncatedRttSqUpper(g)/4 + t² × forcedMuteProbUpper(g)
D(r, j) = E[max(0, X − T²/4)]
E[X] ≤ V + D(r, j)
```

Below g, X costs at most T²/4 plus the excess. Above g, X costs
at most t². For N possible handovers the proof weights the selected
speakers' allowances by α/N, with zero charge at N = 0.
`overlapCharge_le_propagation` bounds the term in `excess_le_overlap`
by α × p × k times V plus the same factor times the limsup of
the averages of D. This holds even when the observations select
which paths get offers. `overlapCharge_le_peak` also bounds the
whole term by α × P.

[`excess_le_decision`](../lean/Unisono/Bellman/Admission.lean)
splits the admission part of that same comparison. For a proposed
switch, write a = exposure × decisionGap. The part of the widening
that remains even with the better bit is max(0, d − a). The proof
charges this part first, then retains everything beyond both forecasts.

```text
retained = min(max(0, d − a), min(d, R)) + max(0, R − d)
retained ≤ R ≤ retained + a
decisionRate ≤ 2 × overlapCharge ≤ 2αP
decisionRate ≤ 2αpk × (V + limsup of the selected handovers' mean D)
```

The inequalities for R hold pointwise. `decisionRate_le_overlap`
uses the full prior and the same α/N exposure at each handover.
The two formulas for `overlapCharge` above therefore bound the
decision term as well. The Bellman comparison preserves both the
full history and retained state comparisons. The new term goes
with `retainedWith`, which replaces `outsideResidual`. Adding it to
the previous residual would charge the decision twice. The original
`overlapCharge`, speed changes and receiver costs remain in the bound.
This split identifies an error that a better choice between the bits
could remove in the forecast. It does not certify the forecast's
mean-square budgets on selected playback.

The evaluator displays p × k × V as `admission propagation`.
`AdmissionOffers` reports finite-window averages of the local regret,
p × k × X and p × k × max(0, X − T²/4). The sample averages give
no certificate for the remaining full-prior cost of excess radii.
`outsideResidual` still includes posterior gains beyond the proxy,
all other sender choices and the unsettled receiver comparison.

Separately, `admissionResidual_rate` bounds the overhead of using the
confidence approximation by α × B relative to the original decision
loss. Setting α to zero leaves the posterior problem unsolved.

The nonnegative multiplier `syncRisk` is a controller input. At one
each error is priced at its full squared radius. At zero only
latency remains in the timing forecast for admission.
With zero missed-audio price the sender retains `maxLat` as its
synchronization radius.

The evaluator exposes this input as `--sync-risk NUM DEN`. For
reproducibility its benchmark keeps the former price of a unit log-odds
spread, `4 × splitVarianceCap(1)`. The factor four converts a price per
squared round trip to a price per squared half trip. This choice is
independent of the supplied population. The timing proof uses the
full admitted radius even when the multiplier is below one. The
threshold alone gives no guarantee of future playback.

The [probe proof](../lean/Unisono/Solutions/Adaptive/UnifiedSyncConcentration.lean)
keeps two one-sided offset constraints, one at each selected timestamp.
The forward and return minima can occur on different probes. Each
timestamp is at most `3 W / 2` old for window length `W`. The smaller
one-way propagation time, multiplied by `exp(−κ)`, can be deducted
from the uncertainty radius. Only the analysis uses that hidden value.

For a window with sum of one-way minima `q`, the [sender proof](../lean/Unisono/Solutions/Adaptive/UnifiedTightSyncInv.lean)
bounds the radius before this deduction by `min(B, q/2 + s F)`. Here
`B` is the admission budget, `s` the absolute slope cap and `F` the fence
age limit. The movement since the last update is paid once. The
[window invariant](../lean/Unisono/Solutions/Adaptive/UnifiedTightSyncWin.lean)
relates the sum to received probes or identifies a gap without valid
probes. Bounding the frequency of such gaps remains important.

The [per-frame calculation](../lean/Unisono/Solutions/Adaptive/UnifiedAlgKernel.lean)
uses the worst allowed round trip in place of `q` and drops the
propagation deduction. Let `A` be the age bound at the output sample,
`L` the latency limit, `P` the RMS bound on relative clock rate, and
`C` and `D` the capture and playback RMS allowances above.

```text
Q = max(rttFloor, min(2 L, W / 4))
M = min(B, Q / 2 + s F)
J = 3 W / 2 + A
clock RMS ≤ (M + s J + (J + F) P + s D) / (1 − s)
timingFrameSq(d) = (clock RMS allowance + d (C + D))²
```

The [affine correction proof](../lean/Unisono/Solutions/Adaptive/UnifiedTightClockCorrection.lean)
subtracts the raw playback error before bounding clock error. This
leaves only `s D` in the numerator. A speaker on the sender pays zero
for clock correction.

For host h and sender j let X denote persistent log-rate skew and W
the sum of the two wander amplitudes on each host. Let m be the
mean of a single amplitude, with [scale RMS](#combined-timestamp-window)
r as above. Write v for its variance.

```text
G = |Xₕ − Xⱼ| + Wₕ + Wⱼ
relative rate envelope = min(exp(2κ) − 1, exp(2κ) G)
d = √2 r(skew)
m = wander.median × exp(wander.logSd² / 2)
v = r(wander)² − m²
distinct = (d + 4m)² + 4v
shared   = (4m)² + 8v
P = min(exp(2κ) − 1, exp(2κ) √(max(distinct, shared)))
```

The [clock proof](../lean/Unisono/Solutions/Adaptive/UnifiedSyncConcentration.lean)
subtracts the two log rates at the same instant. The clamp can only
shrink the difference. Converting to physical rates and then to elapsed
sender time costs a factor of exp(κ) each. Integrating this bound gives
`unifiedWorld_clockOffset_sub_abs_le_pair` for every pair of read times,
including times the receiver selects from its history.

For distinct hosts the independent centered skew marks give
E[(Xₕ − Xⱼ)²] = d² after averaging over their scales. Their mean
absolute difference is at most d. The [moment proof](../lean/Unisono/Solutions/Adaptive/UnifiedTightDevL2.lean)
adds each independent amplitude to this envelope. Each contributes m
to the mean and v to the variance. With a shared host the signed skew
cancels and each of the two amplitudes occurs twice, so each contributes
4v to the variance. The common bound covers both cases. Local playback
still pays zero clock correction. The independence applies to the
underlying draws even when the receiver selects correlated read times.
[`pairRate_sq_lintegral_le`](../lean/Unisono/Solutions/Adaptive/UnifiedTightClockRead.lean)
uses P for both the long-run timing bound and the
[reply drift diagnostic](#clock-drift-during-a-reply).

At 48 kHz on the HiFi replay prior, the Float estimate of P falls from
48.413 to 46.825 ppm. That reduces the drift allowance from 2.156 to
2.085 ms. With the current device moments the admission upper bound
is 657,693.83 cost units/s. The sender still permits a network allowance of 102.292 ms.
The synchronization charge alone is 657,128.55 units/s. This remains a
coarse finiteness bound, with no change to admission or playback.

[`unifiedTightSolution_timing_longRun_sq_le`](../lean/Unisono/Solutions/Adaptive/UnifiedTightClockRead.lean)
bounds the long-run nonnegative integral of the squared endpoint charge
for every `d ≥ 0`. Setting `d = 1` gives the combined allowance.
`unifiedTightSolution_remote_playTime_excess_le` applies it directly to
remote playout. For chosen latency `l`, actual time `t`, capture time
`a`, rate `ν`, and guard `G = lqrGateFrac × syncErrGate`, it bounds the
square of the following excess in sender-clock seconds.

```text
max(0, (|t − (a + l)| − exp(κ)/ν) / exp(κ) − G − (exp(κ) − 1) l)
```

A played remote frame must have an assigned level. The definition
charges infinity for a missing level and zero for a missed frame.
The controller's choice of level and the cost of missing audio still
need separate bounds. The worst admitted round trip can dominate even
when typical probes are short. Treat this as a coarse finiteness bound.

### Misses from the propagation gate

Suppose the propagation time alone exceeds the round trip that a remote
speaker can admit. Even a perfect sequence of probes leaves this speaker
silent. The maximum admissible propagation time is

```text
b = exp(κ) × (2 × syncBudget + (exp(2κ) − 1) × maxReplyLag)
```

The second term allows for the two clocks timing a reply differently.
The [propagation law](../lean/Unisono/Solutions/Adaptive/UnifiedTightMoments.lean)
uses the larger of two host scores. Each score combines a common
Gaussian draw and an independent host draw. Write `m`, `a` and `d` for
the median, slope and log standard deviation in `rtt`. Before selecting
the larger score, a single endpoint has log delay variance

```text
v = a² × (sharedNetwork² + privateNetwork² + routeRtt²) + d²
z = log(b / m) / √v
```

Let `q` be the evaluator's upper bound on the standard normal upper tail
at `z`, capped at one. The `--cdf-pairs` argument controls the order of
the polynomial estimate near the center. The result holds for every order.

For `a ≤ 0`, a larger score can only shorten the delay. One passing
endpoint suffices, so the failure allowance is `q`. For `a > 0` both
scores must pass. Given the common network, route and pair draws,
the two private scores pass independently with the same probability
`p`. Averaging the joint probability keeps the effect of a shared
good or bad route. With `A = 1 − q ≤ E[p]`,

```text
Pr[both pass] = E[p²] = A² + 2A(E[p] − A) + E[(p − A)²]
                     ≥ A² + δ
Pr[gate fails] ≤ max(0, q × (2 − q) − δ).
```

[`rttDeviation`](../lean/Unisono/Solutions/Adaptive/UnifiedBoundKernel.lean)
computes a lower bound δ on the last expectation. Write the shared
log delay as σW for a standard normal W, and put `t = log(b / m)` and
`k = a × privateNetwork`. Then `p = Φ((t − σW) / k)`. At any threshold
v, the event `W > (t − kv) / σ` implies `p ≤ Φ(v)`. This gives a lower
bound on the squared positive part of `A − p` on that event.

For a positive value n of `--cdf-pairs`, the thresholds run from √n to
−√n in steps of 1/√n. At zero order the only threshold is zero. Multiply each
increase over the largest previous squared bound by a lower bound
on the event probability. This counts nested events only for the
increment. Reflecting the normals and replacing `(t, A)` with
`(−t, 1 − A)` covers the positive part of `p − A`.
[`rtt_both_lower`](../lean/Unisono/Solutions/Adaptive/UnifiedTightRttOrder.lean)
combines the two contributions after integration over the shared draws.

For the lower bound, write `L(x)` for `endpointTailLower` at x. It
bounds the standard normal upper tail from below. With k positive,
either endpoint can put a route over the ceiling. To avoid counting
a route twice, charge each endpoint only when its score is strictly
larger. If X is its standardized log delay, a rotation of the Gaussian
midpoint and difference gives a standard normal Y independent of X.
This endpoint contributes when `X > z` and `Y < s X`, where
`s = k / √(2v − k²)`. This retains the shared part of both delays.

[`orderStrips`](../lean/Unisono/Bellman/Kernel.lean) starts with
`V₋₁ = 0`. For i from 0 through n it uses

```text
xᵢ = z + i / √(n + 1)
Vᵢ = max(Vᵢ₋₁, L(−s xᵢ))
Q = max(L(z), 2 × Σᵢ (Vᵢ − Vᵢ₋₁) L(xᵢ)).
```

On `X > xᵢ`, the conditional chance that this endpoint is larger
is at least Vᵢ. Each increase contributes only once. The factor two
adds the disjoint cases for the two endpoints. With k zero, use
`Q = L(z)`. With k negative, both endpoints must clear the cutoff.
Their conditional independence gives `Q = L(z)²` by the second
moment inequality. [`longRttMass_le`](../lean/Unisono/Bellman/Forward.lean)
proves the resulting lower bound for every positive cutoff.

Let P be the upper probability bound above. On a rejected route the
implemented receiver misses every output. On eligible routes this
component is zero. [`Gate.remote_rate`](../lean/Unisono/Bellman/Savings.lean)
bounds its long-run expected misses per second on a remote speaker by

```text
rate × exp(−κ) × Q  ≤  gate misses/s  ≤  rate × exp(κ) × P.
```

The random device start contributes a finite expected boundary term
that vanishes after division by the horizon. `Gate.price_interval`
sums over speakers before taking the limit. Local speakers always pass.
`Gate.controller_lower` multiplies the lower rate by `c.missed` and
the fraction of remote speakers to lower-bound the current controller's
`avgExpectedCost`. Other policies can have different admission rules.
[`unifiedTightSolution_longRun_missed_le_forced_add`](../lean/Unisono/Solutions/Adaptive/UnifiedTightSyncAdmission.lean)
keeps silence and extra skipped frames on eligible routes separate.
That contribution still needs a numerical bound.

### Static propagation error

On admitted paths the offset is `RTT × (forward fraction − 1/2)`.
The [order calculation](../lean/Unisono/Solutions/Adaptive/UnifiedTightRttOrder.lean)
uses the host with the larger network score. Write `p = a × privateNetwork`
and let `Φ` be the standard normal CDF. Weighting by the squared delay
shifts the selected endpoint's private Gaussian score by `2p`. The full
second moment before the admission cutoff is

```text
2 m² exp(2v) Φ(2p / √2)
```

For `p ≥ 0`, a higher private score makes selection more likely and
admission less likely. The product of their probabilities bounds the
joint probability from above. A second bound uses the geometric mean
of both delays to subtract part of the unselected endpoint's moment.
For `p < 0`, selection and admission favor the same direction. The
evaluator takes the smaller of the full selected moment and the sum
of the two truncated marginal moments. Both cases also use the cap `b²`.

The [directional split](../lean/Unisono/Solutions/Adaptive/UnifiedTightStatic.lean)
shares the host and route draws with the delay. The spread is
`splitCap × sigmoid(Y)`, where `Y` has its own intercept, slope, route
coefficient and residual spread. The cap is a positive standard deviation
in log odds. It may exceed one. The proof uses the moments of the
admitted delay and of `1 + exp(Y)/2` without assuming independence.
[`longRun_playedStaticSync_le`](../lean/Unisono/Solutions/Adaptive/UnifiedTightSyncAdmission.lean)
bounds the static contribution on played frames under the supplied
population. The bound still leaves the dynamic synchronization error
in `unifiedTightSolution_longRun_sync_le_static_add`.

### Interface delay at the propagation gate

The [interface calculation](../lean/Unisono/Solutions/Adaptive/UnifiedTightSyncCox.lean)
charges half the sum of the two hosts' transmit and receive delays.
Each host's two directions add to `nicShare × hostNicScale`. The random
directional split cancels in this sum. Rejected paths contribute zero.

Let `w = sharedNetwork² + privateNetwork²`. To bound the moment of
order `k` for `k = 1, 2`, set `α = k × nic.slope`. The exponential weight
shifts one host's score by `αw` and the other by `α × sharedNetwork²`.
Using the propagation parameters above, write

```text
Q(c) = upper normal CDF estimate at (log(b / m) − a × α × c) / √v
P    = Q(w)                                       if a ≥ 0
       min(1, Q(w) + Q(sharedNetwork²))           if a < 0
cap  = (nicShare × nic.median)ᵏ × exp(((k × nic.logSd)² + α²w) / 2) × P
```

For increasing delay, admission implies the weighted host passed.
For decreasing delay either endpoint may admit the path. The
[mixed moment proof](../lean/Unisono/Solutions/Adaptive/UnifiedTightMoments.lean)
shifts each independent Gaussian once. The second moment uses the mean
of the two squared host charges as an upper bound on their squared
average. These are unconditional moments of the interface contribution.
Queueing, clock drift and the choice of probes still affect playback.

### Clock drift during a reply

A four-timestamp exchange subtracts the peer's measured wait
`w = t₃ − t₂` from the sender's elapsed time `t₄ − t₁`. A faster
peer clock can make this difference negative even though both packets
traveled forward in time. Write κ for the absolute log rate bound and
b for the base round trip. The [probe proof](../lean/Unisono/Solutions/Adaptive/UnifiedTightSyncLive.lean)
uses `singlePong_baseRtt_le` at the actual wait to show

    measured RTT ≥ exp(−κ) b + (1 − exp(2κ)) w ≥ (1 − exp(2κ)) w.

The [shared estimator](../lean/Unisono/Solutions/Adaptive/UnifiedAlgKernel.lean)
uses the rightmost expression as its lower cutoff. It needs only the
two peer timestamps and the physical rate bound. The two directional
observations and the window minimum stay signed. The published RTT
uses `rttFloor`. Reversed timestamps, excessive waits, old exchanges and
large round trips still fail their respective checks. The lower cutoff
costs zero on every modeled exchange. Clock drift still affects the
upper cutoff and the uncertainty in the offset.

The static diagnostic reports how often a drift envelope can exceed
base propagation over a physical interval of length Δ. With P from
the [clock correction](#clock-correction-on-played-frames), the
[drift calculation](../lean/Unisono/Solutions/Adaptive/UnifiedTightSyncCox.lean)
uses the inverse moment of the base round trip,

    E[1 / b²] = 2 exp(2v) Φ(−2p / √2) / m²
    Pr[envelope > b] ≤ min(1, (P exp(2κ) Δ)² × E[1 / b²]).

The inverse moment weights short propagation times more heavily.
The evaluator uses an upper bound on the CDF. Oscillator and
propagation marks are independent. This diagnostic has no separate
cost in the delivery bound.

### Beacon buffering and jitter

A directed link draws a persistent beacon period `T`. Each regime has
its own buffering amplitude `C × sigmoid(d + s X + τ Z)`, where
`C = beaconCap`, `X` is the larger endpoint score, and `Z` is a fresh
standard normal. The three logit coefficients come from `beaconLoad`.
The [window proof](../lean/Unisono/Solutions/Adaptive/UnifiedTightSyncCox.lean)
bounds every wait on a deterministic interval of width `W` by `T` times
the largest amplitude seen there. The phase can shorten the actual wait.
Paths outside the propagation gate contribute zero.

Let `G(α)` denote the one-host moment bound `admittedNetExpUpper`
from the interface calculation. With `w` the one-host score variance,
the evaluator uses the following bound for orders `k = 1, 2`.

```text
β = min(k, max(0, −d / (s²w + τ²)))
N = 1 + W × E[link switch rate]
M = E[Tᵏ] × Cᵏ
peak moment ≤ M × min(G(0), exp(βd + (βτ)²/2) × N × 2G(βs))
```

For any `β` between zero and `k`, `sigmoid(x)ᵏ ≤ exp(βx)`.
The chosen exponent minimizes the Gaussian moment before admission.
Bounding the largest of the powers by their sum introduces one expected
regime count even for the second moment. The link switch rate and period
are independent lognormal draws, so the formula uses their moments
directly. The native comparison uses `W = exp(κ) × maxReplyLag`. It
samples the peak on a fixed interval. A randomly selected interval
could favor higher loads and requires a separate argument.

For the jitter multiplier the worst continuous modulation in a regime
gives `exp(k × sigmoid(c + h Z))` with `c = volatilityCenter` and
`h = volatilityWidth`. The sigmoid derivative is at most one quarter.
The [Gaussian positive-part estimate](../lean/Unisono/Solutions/Adaptive/UnifiedTightDevSharp.lean)
then gives the multiplier bound

```text
a = kh/4
min(exp(k), exp(k × sigmoid(c)) × (exp(a²/2) + a/2))
```

### Delay and jitter in a probe window

The [window estimates](../lean/Unisono/Solutions/Adaptive/UnifiedTightSyncDelay.lean)
bound the first two moments of a delay envelope over a fixed interval
of length `W`. They multiply by the indicator of the RTT gate before
integrating over the population. They do not divide by the probability
of admission.

Smooth propagation changes use `pairWander`. Sudden route changes use
`routeJump` for their size and `routeRate` for their intensity. If
`m` and `s` are the median and log standard deviation of that intensity,
the jump contribution multiplies its amplitude bounds by

```text
r₁ = m exp(s²/2)                  r₂ = m² exp(2s²)
first moment     1 + W r₁
second moment    2 (1 + 3 W r₁ + W² r₂)
```

The initial mark contributes even if no jump occurs. The direction term
uses `directionWander` with the variance of the network score
`sharedNetwork² + privateNetwork²` and the extra route loading
`routeDirection`. The jitter terms use separate laws for the host,
the directed link and each packet. They include the volatility factor
above. For jitter and retry scales both moment bounds use the mean
number of regimes, including the initial one. The [shared probe
budget](#shared-budget-for-a-clock-probe-and-its-reply) shows why
the square of the regime norm suffices. The bound permits a packet
time selected inside a deterministic window. Applying it to a window
chosen by the controller also requires accounting for that selection.

### Startup and the silence comparison

Device startup time is `σ Z` with `σ = startupStd` and a standard normal
draw `Z`. [`earlyStartMean`](../lean/Unisono/Solutions/Adaptive/UnifiedOutputCount.lean)
integrates the time before capture zero to `σ / √(2π)`. This affects the
expected number of outputs before capture. Its finite contribution per
unit time vanishes over a long run.

The [startup cutoff](../lean/Unisono/Solutions/Adaptive/UnifiedTightStartup.lean)
uses the same clock formula with pathwise bounds for rate and device
error. A fresh callback after the cutoff cannot reject a negative first
target. This cause has zero long-run rate even if the receiver never
plays. Other causes of muting can persist. The separate first-probe
estimate requires more than two ping slots and bounds the wait for
transmission only.

For at least one speaker, [silence](../lean/Unisono/Spec/Models/UnifiedWorldLower.lean)
costs between `c.missed × rate × exp(−κ)` and `c.missed × rate × exp(κ)`
under the supplied law.

### Clock-shift information

The [clock-shift calculation](../lean/Unisono/Spec/Models/UnifiedWorldGauge.lean)
uses `δ / σ` for a physical startup shift of `δ` seconds. Each device
contributes `δ² / (8σ²)` to `gaugeLaplacianInfo`. A shift changes the
integer labels of host and link regimes. Each host, device and link
selects the same marks at the shifted observation time. This preserves
the distribution parameters in the proof, including signed couplings
and the retry limit. For a path with log-odds spread ν, put v = ν².
The link term in `gaugeLaplacianInfo` multiplies the squared shift
in the directional share by the following coefficient.

```text
M₀ = 6 + 8 exp(v/2) + 2 exp(2v)
M₂ = 6 + 8 (1 + v) exp(v/2) + 2 (1 + 4v) exp(2v)
splitShiftInfoK(ν) = (M₂/v + M₀)/4
```

The two moments come from integrating the squared reciprocal derivative
of the logistic function against the Gaussian innovation, first alone
and then multiplied by the squared innovation. The evaluator prints
the value at the supplied upper endpoint for scale. A smaller spread
can have a larger coefficient. Lean evaluates it inside the integral
at the actual spread of each link.

The per-sample and long-run asymmetry bounds apply
to any supported law. The long-run comparison requires measurable accrued
cost and a competitor satisfying the step bound. Its cost can overlap
the receiver and arrival terms.

### Wander and playback roughness

For R > 0 speakers the diagonal coefficient of the position penalty is
`p = tracking + sync × (R−1)/R`. This keeps the receiver's own term in
the common and differential modes. It leaves the cross terms unresolved.
Let q be the roughness weight, r the sample rate and u the speed bound.
For p and q positive the [controller](../lean/Unisono/Solutions/Adaptive/UnifiedAlgKernel.lean)
uses the quadratic regulator with dimensionless weight `p/(q r⁴)`.
Its state contains the last issued slot and position x, the last
continuous advance minus one v, and the [unused forward jump
allowance](#limiting-forward-jumps).
The gain g damps v. For an estimated target position t the requested
change is `g²/(2−g) × (t−x−1) − g v`.

Limit the change to ±2gu, then the new pace to ±u. The change limit is
a design choice. It applies across block boundaries and target changes.
When p is zero the receiver holds pace. For positive p and zero q the
gain is one. The buffer and timing checks can still reject the candidate.
The initial pace is zero. When playback resumes, both the first choice
and the fallback position keep the last commanded v. The jump to that
position gives no speed reading. The next pair of consecutive outputs
does. The objective uses the elapsed time between measured speeds,
including any gap.

For 0 < g < 1, [`receiver_step_le`](../lean/Unisono/Bellman/Receiver.lean)
compares an accepted step to any change satisfying both limits. In the
nominal quadratic problem, using t instead of the desired position d
costs at most `(g²/(2−g) × (t−d))²/(1−g)` in normalized units. Against
the unconstrained quadratic optimum, `receiver_step_limit_le` adds
`max(0, |a|−2gu, |v+a|−u)` to the absolute prediction error in pace
before squaring, where a is the requested change. Both comparisons leave
open the distribution of target errors, revisions to the schedule and
the value of keeping future audio available.

Multiplying p and q by the same positive factor preserves the
[gain](../lean/Unisono/Solutions/Adaptive/UnifiedTightDeadline.lean) and
the [smooth roughness allowance](../lean/Unisono/Solutions/Adaptive/UnifiedTightProbCore.lean)
for any supplied population. These equalities cover the gain and the
allowance. Restart decisions can still affect coverage and skipped samples.

In a band with amplitude `A` and time scale `T`, the log-rate path
changes by at most `2 A / T` per second. Write `a, s` for the median
and log standard deviation of `wander`, and `t, v` for those of
`shortBand` or `longBand`. The two Gaussian marks within a band are
independent. [`lintegral_wanderBand_sq`](../lean/Unisono/Solutions/Adaptive/UnifiedRoughnessBound.lean)
integrates the square of that bound exactly.

```text
band RMS = 2 exp(log a − log t + s² + v²)
pair RMS ≤ 4 (short band RMS + long band RMS)
```

Each endpoint contributes a host and device oscillator. Minkowski's
inequality allows the endpoints to share a host. The evaluator prints
the slope caps in ppm per second. Over `R` speakers the sum of squared
envelopes has expectation at most `R × wanderPairSq`. For gain g,
speed bound u and clock limit κ, the
full-prior bound for changes across three consecutive plays is

```text
δ = min(2u, 2gu)
V = r exp(κ)
smoothRoughRate = V × [2r exp(5κ) δ²
                     + 200(1+u)² exp(11κ) R × wanderPairSq / r].
```

Two consecutive steps advance less than four source frames. Including
the interpolation endpoint gives at most five capture intervals.
Comparing both clock averages with the same endpoint costs two such
spans. Squaring the sum of pace and clock errors using
(a + b)² ≤ 2(a² + b²) gives the wander factor 2 × (2 × 5)² = 200.
The clock stretches before squaring are exp(2κ) for pace and exp(5κ)
for the change in clock ratio. Dividing by the minimum step duration
adds one further factor of exp(κ).

`unifiedTightSolution_longRun_smooth_le` integrates this estimate over
the supplied law. It remains useful in comparisons that account for
changes across gaps separately.

#### Speed changes across gaps

[`Pace.longRun_roughness_le`](../lean/Unisono/Bellman/Pace.lean)
bounds the whole roughness objective over the same prior. It uses
the regulator's change limit δ, the fastest sample rate V and the
width D of the possible physical playback speeds.

```text
D = (1+u) exp(2κ) − (1−u) exp(−2κ)
carriedRoughRate = V × [r exp(5κ) δ²
                        + 20 D (1+u) exp(4κ) √wanderPairSq]
```

Suppose successive measured steps start n output slots apart and
their starting positions differ by x source frames. The receiver
can change its commanded pace by at most nδ, including updates
erased by late callbacks. The two physical clock averages use at
most x + 4n frame intervals on either clock, including interpolation.
For a speed change of magnitude d, let A bound the contribution of
commanded pace and B bound the contribution of clock drift. Then
`d ≤ min(D, A+B)` implies `d² ≤ A² + 2 D B`. Dividing by the elapsed
time leaves a charge linear in n and x. These distances telescope.
The coefficient 20 combines the two factors of two for the clock
range and difference of squares with the five spans from x + 4n.
The proof averages over the speakers after bounding each oscillator
pair, so the drift term has no factor R.

Only the last measured step can have its successor outside the
horizon. One finite speed-change allowance covers it and vanishes in
the long-run rate. [`settledRoughness_eq_of_before`](../lean/Unisono/Bellman/Receiver.lean)
lets the Bellman comparison deduct the actual charge once the later
step has been observed, including when the two steps span a gap.

`Pace.controller_le_separateUpper` takes the smallest of the replay,
timing and carried-pace bounds. These are **coarse finiteness bounds**.
`Pace.scaled_silence_le_separateUpper` proves that their minimum is at
least `1 + min(1, u + β)` times the cost of silence, where β is the
[forward jump allowance per slot](#limiting-forward-jumps).
[Sharing the timing allowance](#sharing-the-timing-allowance) can
reduce this minimum. A bound on playback coverage is still needed.

### Timing a copy before feedback

Losses in the same outage can erase both the original and an immediate
copy. A later copy can arrive after the path recovers and before a
receiver has time to ask for a retry.

At each nonempty capture handover the [sender](../lean/Unisono/Solutions/Adaptive/UnifiedAlgKernel.lean)
uses its current target levels for the destination. For speaker
`r`, subtract its request lead, one input block, one output block,
resampler lookahead, the configured delay pad and half the estimated
round trip from its level. Call the remaining time `Sᵣ`. With capture
block duration `D > 0`, the lag in blocks is

```text
min(cache capacity − 1, minᵣ floor(max(0, Sᵣ) / D))
```

For a nonempty destination, [`copyLag_ge_iff`](../lean/Unisono/Solutions/Adaptive/UnifiedTightService.lean)
says a positive integer fits this lag exactly when it fits the cache
range and every nominal deadline. The sender skips zero lag, missing
history and absent cache entries. The level may have changed since the
selected block was captured. Clock error and queueing can also move its
actual deadline relative to the prediction.

[`stepHost_copy`](../lean/Unisono/Solutions/Adaptive/UnifiedTightDelivery.lean)
proves the gate sends each planned copy while retaining room for a
full cached batch and the paced retry reserve. The scheduled copy also
requires spare slots for a further handover span. Its header carries
a current capture reference. Its symbol identifies the older source block.

[`scheduledCopy_service` and `expectedCopies_split`](../lean/Unisono/Solutions/Adaptive/UnifiedTightService.lean)
use the older block's deadline and the new packet's transmission
ordinal. A later copy receives credit only if the original was selected
and no earlier set of packets recovered the block in time. This splits
the full-prior copy credit at every horizon into immediate, scheduled
and requested contributions. `weightedServicePrefix` subtracts all
three from the same missed-frame debit before taking the long-run
limit. The split is exact. It gives no positive lower bound on savings
from scheduling a copy. Other transmissions and playback can change.

**Finite replay.** Compare the native evaluator with commit `81e9045`.
For each of LipSync, Monitor, Video and Stage, use `--proof-prior`,
`--runs 1 --warm 40 --history 0 --seconds 12 --drain 3 --windows` and
seeds 0 through 7. The 32 windows reuse the same eight worlds.
Across 36,863,868 outputs, there were 24,373 fewer silent slots and
63 more source skips. Traffic across both links rose from 1,447 to
1,750 packets/s. Scheduled copies earned positive deadline credit in
13 windows. Loss fell in 21 windows and rose in 11.

| Profile | Silent fraction before | After | Mean cost/s before | After |
|---|---:|---:|---:|---:|
| LipSync | 2.890% | 2.885% | 1,655.82 | 1,655.11 |
| Monitor | 3.425% | 3.378% | 4,415.84 | 4,445.74 |
| Video | 3.263% | 3.257% | 1,667.48 | 1,661.41 |
| Stage | 3.991% | 3.786% | 10,944.49 | 11,021.19 |

On Stage seed 3, 13,825 fewer silent slots saved 576 units/s on
misses after one extra skip. The latency charge rose by 1,173 units/s
and synchronization by 72. The total rose by 669 units/s. On the
eight 12-second cold starts from seed 0, silence increased by 13 slots
in total and the weighted score worsened in seven profiles. Changing
the packet sequence can change later observations and buffer choices.
These comparisons cannot isolate a causal contribution from the
scheduled packet alone.

### Packet risk at release

[`longRun_release_le`](../lean/Unisono/Solutions/Adaptive/UnifiedTightDisruption.lean)
bounds the long-run expected packet risk in frames per second, averaged
over all speakers. For a fraction `f` of remote speakers, a source rate
ceiling `C = ν exp(κ)` and the queue and callback allowance `Q` above,
the cap is

```text
min(C, f × (C × (drop + retry) + Q))
```

The proof covers every supported population. The admission decision can
depend on the queues. For a measurable decision the charge is an ordinary
expectation. For an empty deployment the charge is zero.

For each logit with intercept `a`, slope `b` and innovation spread `s`,
let `v = b² (sharedNetwork² + privateNetwork²) + s²`. Use subscripts
`d` for drop and `m` for MAC failure. Let `α(w)` be the modulation factor
above and `n` the number of permitted retries. The [shared
kernel](../lean/Unisono/Solutions/Adaptive/UnifiedBoundKernel.lean) evaluates

```text
drop  = min(1, 2 exp(a_d + 1 + v_d/2) α(dropModWidth))
retry = failureCap^(n+1) × min(1, 2 exp(a_m + v_m/2) D(n,v_m)
                                   × H(cosh(linkFailureMod)) H(cosh(channelFailureMod)))
D(0,v) = 1
D(n,v) = min(1, 1/(n √(2πv)))     for n > 0
```

The factor of two covers either endpoint. The [release-time proof](../lean/Unisono/Solutions/Adaptive/UnifiedTightMac.lean)
shows that selecting a regime at release preserves the relevant Gaussian
marks. The link and channel clocks do not read the driver paths being
averaged. Drop and retry failure share a driver, so the proof adds their
charges without assuming independence. The retry term uses the integral
of `exp(−x) sigmoid(x)^(n+1)`, which equals `1/n` for positive `n`.

The [controller comparison](../lean/Unisono/Solutions/Adaptive/UnifiedTightService.lean)
uses this coefficient multiplied by the missed-frame weight and the repair
cutoff. It covers selected packets, service and propagation for any
supported population. Its long-run service term still depends on the
controller’s behavior.

For a packet with failure probability `p`, the uniform draw falls below
`p^(n+1)` exactly on exhaustion. The first attempt succeeds on `[p,1)`.
Successful retry `k+1` uses `[p^(k+2), p^(k+1))` for `0 ≤ k < n`.
The [retry integration proof](../lean/Unisono/Solutions/Adaptive/UnifiedTightRisk.lean)
sums the intervals where the actual observation is timely. For slot
duration `t > 0` and slack `h ≥ 0`, it also proves the probability of
success after more than `h` seconds of retry delay before independent drops

```text
Σ (p^(k+1) − p^(k+2)) exp(−h / (2^k t)),   0 ≤ k < n.
```

The sum is zero for no retries. The shared evaluator computes the same
sum from one exponential by squaring the tail probability for each shorter
backoff. The two results use the same retry limit as the world.

### Scope of the comparison

The [audit](../lean/Unisono/Audit.lean) checks that the population-dependent
entry points accept a law and that their dependencies do not construct
one internally. The [replay data](../lean/fixtures/historical-prior.json)
are an explicit input to the native evaluator. A simulation estimates
performance under the chosen inputs. A tight long-run gap against the
best admissible policy remains open.

`World` is the type of a realized trajectory. The mathematical
[processes](../lean/Unisono/Spec/Processes) supply clock, episode, backlog,
and probability lemmas for the construction. They define no extra deployments.

The [coded transport](../lean/Unisono/Spec/CodedTransport.lean) supplies the
action and information constraints. [Objectives](../lean/Unisono/Spec/Objectives.lean)
and [average cost](../lean/Unisono/Spec/AverageCost.lean) specify the
charges and their long-run comparison. `UnifiedCompared` fixes admissibility
for a deployment, lookahead, weights, and speed bound. `UnifiedOptimalWithin`
compares the solution's average expected cost against the smaller of each
competitor's expected long-run cost and average expected cost, plus a margin.

### Controller and evaluation

[UnifiedTightAlgorithm](../lean/Unisono/Solutions/Adaptive/UnifiedTightAlgorithm.lean)
defines `unifiedTightSolution` from the
[shared host step](../lean/Unisono/Solutions/Adaptive/UnifiedAlgKernel.lean).
The controller has access to local observations and the public deployment
contract. Its delivery forecast uses the public population law and estimates link
conditions from local observations. [`modelMissRisk_antitone`](../lean/Unisono/Solutions/Adaptive/UnifiedTightDelivery.lean)
proves that increasing the deadline cannot increase the model contribution
to the miss term, including when the retry limit is zero. The synchronization
spread proof uses this result directly. Forecast accuracy remains a separate
question.

[`unifiedTightSolution_unifiedCompared`](../lean/Unisono/Solutions/Adaptive/UnifiedTightMeasurable.lean)
checks admissibility under the supplied law. A full cost estimate still
needs control of mutes and skipped source frames inside the RTT gate.

#### Pricing the duration of a retained delay

Suppose a round starts at a fixed time. Let d be the round duration
and Λ the sum of the switching intensities of the two endpoint hosts,
the forward link, the shared channel and the target. Conditional on Λ,
the expected number of round starts through the first switch, including
the current round, is H = 1 / (1 − exp(−d Λ)). The sender can compute
μ = E[Λ] from the population law. For the five independent log rates
with standard deviations σᵢ let v = 1 / ∑ᵢ σᵢ⁻².

[`Renewal.price_horizon_le`](../lean/Unisono/Solutions/Adaptive/UnifiedTightRenewal.lean)
compares the actual fraction q used in `retentionShare` with the
mean over `unifiedMeasure` for any distinct endpoint hosts.

```text
q = 1 − exp(−d μ)
1/q ≤ max(1/q, 1/2 + exp(v)/(d μ)) ≤ E[H].
```

The first estimate uses the tangent at the mean intensity. For the
second, write Zᵢ for the independent standard normal draws. The weight
W = exp(−v ∑ᵢ Zᵢ/σᵢ − v/2) has mean one and
E[Λ W²] = μ exp(−v). Completing the square gives
E[1/Λ] ≥ exp(v)/μ. The extra half round follows from
1/(1 − exp(−x)) ≥ 1/x + 1/2 for positive x.

The same q prices the reserve for gradual descent and the fill in a
recovery offer. `retentionPrice_sum` keeps the unpaid fraction
(1 − q)ⁿ after n rounds. The accounting for actual commitments
restores any shortfall. Observing a commitment changes the information
available about Λ. This calculation neither conditions on that feedback
nor assumes a delivery gain will persist until a switch.

#### Recovering from a stalled deadline

At each decision, let B be the minimum forecast loss on the grid and
O the forecast loss at the previous grid levels. Both are sums over R
speakers. Let T be the full jump threshold for the minimizer.
After startup, [the sender](../lean/Unisono/Solutions/Adaptive/UnifiedAlgKernel.lean)
considers recovery only for a positive gain O − B.
Write N = R × c.missed × rate for the nominal group price of silence.
O uses the previous levels rounded down to the grid. Timing cost or
rounding can trigger the test while the receivers still play. Conversely,
a healthy speaker can keep O below N while another speaker is stalled.
The test uses the sender's information before the next playback window.
Early tracking or synchronization can still push the forecast above N.

For a cap proposal let F denote the transition price, G the speed guard
and P the retained delay price. The ordinary cap fee is max(0, max(G, F) + P).
In recovery the sender considers a second price
with q = `retentionShare` as above.

```text
discounted motion cost m = max(0, max(G, q F) + P)
O ≥ N     require O − B ≤ T and use f = m
O < N     require gradual descent and use f = max(F, m)
```

In either case the cap must satisfy `forecast(cap) + f < N`. A tie
keeps its ordinary fee. So do the incumbent and the opening decision.
For O < N, the joint proposal must itself beat O at the funded fee
before any cap receives a discount.

[`fundedFee_eq` and `working_offer_iff`](../lean/Unisono/Solutions/Adaptive/UnifiedTightWindowRun.lean)
show that this is the smallest fee covering both F and m.
Eligibility in a working group depends on beating both prices. A
smaller m can no longer make an offer ineligible by falling below F.
The upper test against T applies only when O ≥ N.

[`chooseLevelsHystRaw_minimum`](../lean/Unisono/Solutions/Adaptive/UnifiedTightWindowRun.lean)
compares the incumbent with all common caps, including a possible tie
at different fees on the same commands. Write f for the selected fee.
The nominal charges due on that selection are the posted fill A and
the retained price C. The least nonnegative correction is

```text
D = max(0, A + C − f).
```

For O < N, `working_shortfall_le` proves D ≤ C, including when
the incumbent wins. Thus the correction cannot exceed the amount
deducted for carrying delay in `switchAllowance`. If recovery is
enabled, `working_recovery_le` also proves

```text
forecast(selected raw levels) + A ≤ B + discounted fee(full proposal) < O.
```

The right side is attainable at the largest common cap. This guarantee
concerns the sender's forecast before limiting downward motion. The
delivery comparison still charges the limiter, departures from the
forecast, and actual receiver behavior separately.

For any remote speaker, `working_recovery_prior_price` gives

```text
transition price(full proposal) + retention reserve(full proposal)
    < (O − B) × E[H].
```

The gain O − B is held fixed in this comparison. The expectation
integrates only the duration over the full law. In particular, this
does not assume that the controller sees future switches or that the
same gain persists on the path that led to the offer.

`fillShortfall_le_iff` proves minimality. `recoveryShortfall_le` bounds
D by (1 − q) F when recovery is active and the minimum priced forecast
is below N. It bounds D by zero otherwise.
`recovery_forecast_lt_silence` gives two consequences whenever D > 0.

```text
forecast(raw) + f     < N
forecast(raw) + A + C < N + (1 − q) F
```

The second comparison shows the exposure before the forecast is even
tested against playback. The full charge can exceed the forecast saving.
The window proof restores D once when it bounds the fill, including the
comparison with each alternative cap. The evaluator reports how many
recovery comparisons had positive exposure in the window and the
time-weighted cost restored to the switching allowance per speaker.

There is also a bound for a single payment at each commitment, even
when the command is superseded before serving a block. Write Δ for the
round duration, M for the nominal cost of all positive changes in the
stored delays, and U = M − Δ A for the unpriced part. The
[refill proof](../lean/Unisono/Solutions/Adaptive/UnifiedTightRevisions.lean)
gives

```text
recoveryShortfall_le_posted   D ≤ (1 − q) A
cumulativeDeferred_joint_le  ∑ (U + Δ D) ≤ q ∑ U + (1 − q) ∑ M
```

`unified_outstandingFill_longRun_le` integrates this over the whole prior
and bounds the long-run cost per speaker by

```text
c.missed × rate × (q × residualStep + (1 − q) × fillStep)
  × min(rate / levelSwitchCooldown, 1 / Δ + targetRevisionRate).
```

The opening cost vanishes in this limit. The evaluator checks the two
inequalities above and reports the prefix price under `outstanding/s`.
This measures nominal refill left after the selected fee. Receiver mutes
and charges weighted by the actual duration of a command remain separate.

[`sender_future_gap_le_cap`](../lean/Unisono/Solutions/Adaptive/UnifiedTightBlockLoss.lean)
uses the same decision-time fees when comparing future delivery scores.
The price difference, descent limit, forecast error, reporting error
and change in delivery conditions remain. Minimizing the forecast menu
does not prove that recovery improves realized playback or expected cost.

### Estimating network conditions from round trips

On a remote route, X is the larger of the two hosts' network scores.
Each score has mean zero. Their maximum has a positive mean because it
equals the average A plus the absolute half-difference |C|. The shared
network innovation cancels in C. The two private innovations have equal
variances, so the Gaussian pair A, C is independent.

Let b be the propagation round trip and Y = log(b / population median).
The model gives Y = βX + ε. The slope β comes from the population.
The route and propagation innovations in ε are independent of A and C.
The [RTT proof](../lean/Unisono/Bellman/RttEstimate.lean) uses the
following moments under the full network law.

```text
H = E[C²] = privateNetwork² / 2
W = E[A²] = sharedNetwork² + H
V = E[X²] = W + H
μ = E[X] = E[|C|] = privateNetwork / √π
S = Var(X) = V − μ²
N = E[ε²] = (β routeRtt)² + rtt.logSd²
D = E[Y²] = β² V + N
D₀ = Var(Y) = β² S + N
```

The sender uses `rttNetworkScore`, with gain g and no intercept. Its
input is the logarithm of the measured minimum m relative to the
population median. The minimum is floored by `rttFloor`. Before the first
observation the sender substitutes the median. For the information
comparison we can give this same readout Y. The affine benchmark f
also uses Y and computes its coefficients from the population.

```text
g = β V / D
a = β S / D₀
d(t) = (1 − tβ) μ
f(y) = d(a) + a y
```

#### What does each coefficient cost?

`error_mean` integrates the absolute Gaussian half-difference to obtain
E[X − tY] = d(t). For input Y, `affine_mse`, `affine_difference` and
`best_affine` give the exact penalty for any choice of slope t and
intercept u.

```text
R(t,u) = E[(X − (u + tY))²]
       = (1 − tβ)² S + t² N + (u − d(t))²
       = R(a,d(a)) + D₀ (t − a)² + (u − d(t))²
```

For the comparison through the origin, reflection
exchanges the larger and smaller private endpoint scores. Their even
error statistics agree. Averaging the two selections gives the even
statistics of the error on a single Gaussian endpoint. This gives
`best_linear` and a useful tail bound despite the asymmetry of X.

#### How much can a nonlinear estimator gain from the same observation?

Let P(Y) = E[X | Y]. For every square-integrable estimate y using
only Y, `posterior_projection` proves

```text
E[(X − y)²] = E[(X − P(Y))²] + E[(P(Y) − y)²].
```

Suppose the signed contrast C is also revealed. Then M = Y − β|C|
is observable. The best estimate with this extra information is
kM + |C|. The residual A − kM is Gaussian and independent of (M, C).
Its variance L gives the `risk_floor` lower bound for every predictor
using only Y.

```text
T = E[M²] = β² W + N
k = β W / T
L = W N / T
Q = (k − g)² T + (1 − gβ)² H
Q₀ = (k − a)² T + (1 − aβ)² (H − μ²)
```

`affine_split`, `affine_posterior_gap` and `gap_reduction` give

```text
R(a,d(a)) = L + Q₀
E[(P(Y) − f(Y))²] ≤ Q₀
R(g,0) − R(a,d(a)) = Q − Q₀ = D₀ (g − a)² + d(g)².
```

Write Δ for the last line. The sender's excess over the posterior is
the sum of this exact improvement and the remaining nonlinear advantage.
`sender_excess_eq` and `sender_excess_bounds` apply to the actual scalar
readout on b.

```text
E[(P(Y) − gY)²] = Δ + E[(P(Y) − f(Y))²] ∈ [Δ, Q].
```

`rttExcessFloor` uses the sum of the two squares with their coefficients.
It avoids subtracting two similar risks. The interval has width Q₀. This
is a gap in squared network-score units. It places no lower bound on the
cost of a playback decision.

#### What reaches the buffer decision?

Write yₘ = log(m / population median). For positive r,
`affine_ever_uncovered` bounds the probability that any remote speaker
at any decision violates

```text
|P(Y) − g yₘ| ≤ r + |f(Y) − g yₘ|.
```

The bound is min(1, remote speaker count × Q₀ / r²) by the second
moment. The discrepancy P(Y) − f(Y) is shared by every decision on
the route. The bound counts it once over the entire listening horizon
even when the measurements are adaptive and the speakers correlated.
`affine_residual_le` multiplies this probability by the total exposure
α × missed weight × sample rate to price decisions outside the band
in the timer component of `betweenLoss`. The final absolute value includes
both the coefficient difference and the log measurement error. Their
signs can cancel.

Two additional comparisons use the through-origin reference. For
X, `error_tail` uses twice the standard normal upper tail at
r / √R(g,0) on each route. For P(Y), the correction P(Y) − gY is the
conditional mean of Z = (k − g)M + (1 − gβ)|C| given Y. Reflecting M
when C is negative gives the centered Gaussian integral with variance
Q for every even statistic of Z. Conditional Jensen applied to
exp(tZ) + exp(−tZ) gives `posterior_tail` for any t ≥ 0.

```text
Pr(|P(Y) − gY| > r) ≤ min(1, 2 exp(t (t Q / 2 − r))).
```

The evaluator uses t = r / Q when Q > 0. For these two comparisons
the band for target x is

```text
|x − g yₘ| ≤ r + |g| |log m − log b|.
```

`residual_le` and `posterior_residual_le` apply the
same exposure accounting to these bands. Each comparison retains
the exact clipped timer margins inside its own band. Their bounds are
alternatives. Adding them would charge some errors twice. The effects
of queueing, clock error, jitter fusion, the delivery forecast and
the choice of continuation still need bounds.

### When a delivery prediction changes the decision

At a sender timer, let y be the forecast gain from switching the
issued command to the proposal. Keep the two commands, observations,
and transition prices fixed. For one future capture block, let
D(r,k) be one if speaker r has received neither the block nor a coded
recovery by deadline k, and zero otherwise. Let q(r,k) be the sender's
prediction before mixing in reports, w(r) the model's share in that
mixture, and m(k) the bin's miss price after crediting timing.

    change(r,k) = w(r) × m(k) × (D(r,k) − q(r,k))
    Δ = sum over r of [change(r,issued) − change(r,proposed)] / max(1,R)

[`Timer.shift_eq`](../lean/Unisono/Bellman/DeliveryEstimate.lean)
proves that the revised gain is y + Δ. Equal bins cancel, and opposite
changes at different speakers can cancel too. `projected_shift` proves
that replacing D by its posterior given the sender's retained states
gives exactly the conditional mean of Δ. This holds for the actual
adaptive bins, even with dependent delays. The proof conditions on
the bounded change alone, so it needs no moment assumption on y.

If y > 0 the cost of following its sign on this replay is
max(0, −y − Δ). Otherwise it is max(0, y + Δ). This is `signCost_eq`.
`projected_sign` bounds the posterior regret by the conditional mean
of this replay cost. `selection_replay` retains both directions.
In `between_le_delivery` only a forecast supporting the issued command
can earn credit for keeping it. The corresponding correction
`switchCost` keeps the second case and vanishes when y > 0.
`projected_switch` bounds that correction on the posterior.

For any block offset, `signed_bills` and `replay_uniform` give

    expected missed-switch charge ≤ expected sign charge
      ≤ expected variation charge ≤ α × c.missed × dep.rate.

These are sums with the same normalized exposure over all timer
commitments. The last cap is independent of horizon and clipping.
`excess_le_delivery` carries the first charge through both long-run
limits against every admissible competitor under `unifiedMeasure`.
This prices only the model part of delivery at two commands. The
discrepancy with their true continuation costs, the rest of the menu,
other actions and receiver costs remain. The cap alone permits silence.

#### Why one packet does not settle the buffer choice

The native evaluator used the unmeasured replay prior, all eight
profiles and seeds 0–7 with `--warm 40 --history 0 --seconds 12
--drain 3 --windows --trace-levels`. Of 320 timer comparisons, 79
tested distinct deadline bins on at least one speaker. Among those,
`observedExcess` was positive 12 times. The correction for the next
capture block reversed three rankings, all on Monitor. In
each case the forecast had favored switching. No next-block correction
turned a hold into a switch.

The [whole-round calculation](#what-future-receipts-reveal-about-the-decision)
resolved 61 of the 79. In eight of them the ranking changed after
using eligible receipts for the round, either with or without the
forecast of subsequent rounds. Replaying just the proposed command
at each of these timers lowered cost twice and raised it six times.
Each replay scored from the start of the second containing the
decision through 52 s and resumed ordinary control after that timer.
The sign of `callbackGain` agreed with the realized change in all eight.
These cases were selected for disagreement. The replay used future
information and the sample gives no accuracy guarantee.

For example, at 40.06 s on LipSync seed 2 the sender kept 72.2 ms.
The forecast gain for 80 ms was −37.24 per speaker-second. The next
block lowered it by another 1.03. Repricing the coming round gave
+57.74. Switching once and resuming ordinary control saved 33.81 per
speaker-second from 40 to 52 s. Misses across the two speakers fell
from 5,827 to 5,000 while RMS desynchronization rose from 0.232 to
0.238 ms on jointly playing intervals.

```sh
lean/.lake/build/bin/unified-eval --proof-prior --profile LipSync \
  --runs 1 --seed 2 --history 0 --warm 40 --seconds 12 --drain 3 --price-epoch 4
```

### Host pauses in the delivery forecast

The [host pause proof](../lean/Unisono/Bellman/HostPause.lean) uses a
fixed host and regime index under the full prior. Before GP modulation,
write the OS pause odds relative to idle as A and either phase's
duration scale as D. With independent standard normals X, Z, U,

```text
A = exp(i + l X + s Z)
D = m exp(b X + t U)
E[A] = exp(i + (l² + s²)/2)
E[A D] / E[A] = m exp(l b + (b² + t²)/2).
```

The shared host score X contributes the covariance term l b. The
sender normalizes the mean odds against idle and its medium estimate.
The true denominator is random. Neither these marginal identities nor
the queue approximation determines the posterior after a timer fires.

For host load cap C, the two predicted host tails contribute at most
δ = min(1, 2 C E[A] / (1 + E[A])) to a deadline probability. Removing
only those tails changes both endpoint probabilities in the same
direction. The error on the middle arrival interval can therefore
change by at most δ too. The comparison fixes the synchronization
margin, reports, commands and observed arrivals.

`excess_bound` prices this change at the actual prior share, after
the decision margin. `bill_bounds` keeps the smaller of the missed-switch
charge and the variation bound without those tails. The positive difference
accumulated across all decisions costs at most
α × missed weight × sample rate × δ for the normalized exposure α.
`excess_le` carries this through the long-run comparator bound.
The remaining replay charge includes actual late arrivals, even
those caused by a host pause. Estimating that charge and the other
continuation terms remains open.

### Shared channel in the delivery forecast

The shared radio channel has its own Gaussian score X. The propagation
floors depend on host, route and pair draws. Under the full product law,
even the complete matrix of those floors is independent of the channel
score and its regime draws. For a fixed regime let A and D use the
channel's load and duration parameters in the [moment formulas](#host-pauses-in-the-delivery-forecast)
above. `HostPause.channel_projection` gives the conditional expectation
of A given all propagation floors as E[A]. `channel_phase_moments`
gives E[A D] for both durations. A measured round trip can contain
queueing. These results leave inference from such measurements open.

The [reference forecast](../lean/Unisono/Bellman/ChannelKernel.lean)
uses ρ₀ = channelLoadCap × E[A] / (1 + E[A]) and the two duration
scales E[A D] / E[A]. It evaluates the mixture at the odds-weighted
mean of X and leaves the route estimate in the coupling. Normalizing
the mean odds, substituting a mean in the mixture and predicting the
queue tail are approximations. The identities concern the odds before
time modulation.

The actual sender uses the clamped route score z for both the channel
and the coupling. Write ρ(z) for its predicted channel load. With
a = `bayesMinZ` and b = max(a, `bayesMaxZ`), the largest load is
ρₘ = max(ρ(a), ρ(b)). This covers either slope sign and a reversed
clamp. `HostPause.Component.radio` compares the two forecasts on the
same candidate deadlines, holding clock margins, route coupling,
commands and observed arrivals fixed.

Zeroing the shared queue in either forecast removes at most its
predicted load from the direct queue tail. It can also lower the
storm gate by at most that load. The gate multiplies a tail bounded
by `lossLoadCap`. Both forecasts have the same value after this
removal. Thus the sender's probability minus the reference probability
lies between −C(ρ₀) and C(ρₘ), where

```text
C(x) = min(1, x + x × lossLoadCap).
δ = C(ρₘ) + C(ρ₀).
```

The interval between two deadlines can change by at most δ. Clipping
and the startup gate preserve these inequalities. The report mixture
scales the charge by its remaining prior share. The contribution
through `switchCost` costs at most α × missed weight × sample
rate × δ over any horizon. The host and channel comparisons each
retain a different remainder, including the error on actual arrivals.
This comparison holds the actions fixed. Replacing the controller
can change those actions and all future buffers. The full-prior upper
bound still allows silence.

For the 48 kHz HiFi replay with the unmeasured example prior, the
native `channel prior load` row gives ρ₀ ≈ 0.003347, ρₘ ≈ 0.143611
and δ ≈ 0.220436. At unit exposure and unit missed weight that
allows 10,580.93 cost units/s. With 2,000 reports the corresponding
single-decision allowance is 1,116.77 units/s. These are Float
evaluations of a worst-case forecast allowance. They do not count
misses or bound the cost of switching to a different controller.

#### Why the sender still uses the route estimate

In a development replay, substituting the reference in `linkForecast`
changed the controller's load, both phase means and the mixture.
Coupling still used the route estimate. At 48 kHz with the unmeasured
replay prior, the first two seconds of HiFi seed 0 had 54,460 silent
slots across both speakers, down from 69,443. All 14,983 slots of
improvement came from starting earlier.

The same draw exposed the cost later. At 40.03 seconds, the proposed
change left a chosen delay of 758.47 ms versus 914.47 ms. Across the
12 seconds after warm-up, silent slots rose from 77,248 to 110,296.
The longest gap at one speaker grew from 60,329 to 73,343 slots.
The count of extra skips rose from 63 to 91. On the diagnostic set
of HiFi seeds 0, 1, 3, 5, 6, 11, 14, 16, 25, 29, 46 and 55, average
loss rose from 507.47 to 581.49 units/s even though nine draws
improved. These selected draws illustrate a failure mode. They give
no guarantee about average performance under the full prior.

The sender therefore retains the earlier forecast. The conditional
expectation for the propagation floors alone does not justify a smaller
buffer given measured round trips, reports and future delivery risk.

### Weight of delivery reports

The sender mixes the fraction of late or lost blocks it has seen
with a model forecast for the same deadline. Let n be the number of
reported blocks and k the larger of one and `priorBlocks`. A local
speaker or an empty history keeps the original k. For a nonempty
remote history let λ be the sum of the public mean switch rates for
both hosts, the directed link and the channel. The target changes
separately. No sampled rate enters the estimate.

For a **constant** intensity λ, mean survival to a uniform time in the
next round is s. The sender uses the following approximation. It does
not know the sampled intensity, and a switch can preserve queued work
and shared propagation. The posterior error remains open.

```text
x = λ × round duration                       s = (1 − exp(−x)) / x
fractional report weight    w = n s / (n+k)
lower model count           l = k + floor(max(0, n/w − (n+k)))
lower total                 d = n+l
```

The [shared kernel](../lean/Unisono/Solutions/Adaptive/UnifiedAlgKernel.lean)
chooses the closer of n/d and n/(d+1) to w, favoring n/d on a tie.
All deadlines use that same weight y. Rounding the count itself to the
nearest integer could choose a worse probability. For example, at
n = k = 1 and w = 0.41, the ideal total is about 2.44. The closer
probability is 1/3, even though 2 is closer to the ideal total.

In the [real-number proof](../lean/Unisono/Solutions/Adaptive/UnifiedTightRenewal.lean),
`forecastWeight_eq` accounts for the numerical clamps on the odds.
For positive round duration, `forecastBlocks_nearest` proves that
the implemented count minimizes |y−w| over **every integer model
count**. `forecastBlocks_weight` bounds that error by half the
spacing between the two attainable weights around w.

#### How much can rounding change a buffer decision?

Write M for `missed × rate`. Let A and B be the reported and modeled
miss probabilities, respectively, each multiplied by the fraction of
the miss price left after the timing credit. At deadline i the signed
effect on cost is `M (y−w) (Aᵢ−Bᵢ)`. Both curves decrease weakly from
at most one to at least zero. Between ordered deadlines, each drop is
in [0,1], so the difference of the drops has magnitude at most one.
The [price proof](../lean/Unisono/Solutions/Adaptive/UnifiedTightWindowScore.lean)
uses this common signed error. `forecast_pair_nearest` proves that
no other integer count gives a smaller absolute error in this
speaker’s price difference for the same data, forecast and pair of
choices. Errors across speakers can still cancel. The allowance for
the pair is zero at equal bins, on a local speaker, or with no reports.

```text
δ per changed remote bin pair ≤ M n / (2 d (d+1)) ≤ M / (8k+4)
```

For the second inequality use d ≥ n+k and the integer inequality
`(n−k)(n−k−1) ≥ 0`. The first allowance can be much smaller. With
M = 48,000 and k = 8 the ceiling falls from 3,000 to 705.8824 cost
units per speaker-second. For 2,000 reports under the example prior it is
9.59629, down from 38.38517 with the previous floor rule and
separate endpoint charges. Here the chosen count is 237 in place
of 236, giving an absolute probability error of 0.000084457.
These are prices of rounding a forecast. They do not bound the
number of missed samples.

#### From forecast error to the cost of the issued action

The [timer comparison](../lean/Unisono/Bellman/DeliveryEstimate.lean)
uses the same data and two commands throughout. Let y be the issued
forecast of the advantage of the alternative, x its value before
rounding, δ the average allowance over speakers, and e the exposure
per commitment. Both y and δ use only the sender’s information. Let
z be the expected saving of a competing continuation conditional on
the sender’s retained state. It includes all five objectives and the
effect on future actions and observations.

When y is positive the forecast already favored the alternative.
The comparison keeps z in the continuation term. For y ≤ 0 it uses

```text
fractional margin    m = e max(0, −x)
rounding charge      q = e max(0, δ − |y|)
posterior advantage  (z − e x) − m ≤ z ≤ (z − e x) − m + q
```

The two bounds differ because rounding can hide a positive x.
When x ≤ 0, the left side equals z. When x > 0 the hidden
advantage e x is at most q by |x−y| ≤ δ. The fractional margin
absorbs the first m units of forecast error. When m > 0,
`forecastExcess_sq` also bounds the remaining positive cost by
`max(0, z − e x)² / (4m)`. At a tie the linear estimate applies.
The proof credits negative z on the same pair before optimizing over
continuations. `between_fractional` replaces the two-command
component of the residual between handovers, preserving the receiver
costs already settled. `excess_le_fractional` passes this comparison
to the full-prior long-run excess against every admissible competitor.

`rounding_uniform` bounds the expected sum of q by
`α M / (8k+4)` for **every horizon**, with total exposure α. The bound
uses capture spacing and requires no assumed rate of useful reports.
Only nonpositive y with |y| < δ pay. In a trace use
`timerDecisionRounding` only on those rows.

`fractional_uniform` brackets the original decision residual between
`fractionalResidual` and that same expression plus the expected sum
of q. The width includes the effect of reoptimizing both sets of
continuations. When the sum is zero the two expressions agree, even
though the decision residual itself may still be large.

The exposure is an analysis parameter. Setting α to zero recovers
the entire original decision residual in `fractionalResidual`. It
does nothing to reduce the gap. The error in predicting z, the
other continuation choices and the difference between Float and
real arithmetic are open. This does not establish savings over
silence or a small overall gap.

#### Did the closer weight improve playback?

The native Lean runs compared this rule to `6d632e4`. All eight
example profiles used the same eight draws (seeds 0–7). Each run used
`--proof-prior --runs 1 --warm 40 --history 0 --seconds 12 --drain 3
--windows --trace-levels`.

The printed `timerGain` changed in 52 of 315 comparisons. The issued
delays and all 64 playback reports matched at the displayed precision.
Both runs of the sweep had 1,920,006 silent slots out of 73,727,736
and 33,017 extra skips. In HiFi alone 80,269 of 9,215,967 slots
were silent (0.871%), with 63 extra skips. Seed 0 accounted for
77,233 of those silent slots.

Only one comparison had a positive `timerDecisionRounding`, down
from six. The alternative already had a positive `timerGain` there,
so none of the 315 rows incurred q at trace precision. This is a
check on the two options compared. Among 249 reviews with a resolved
[wider search](#higher-deadlines-during-a-descent), later receipts
favored raising the delay in 28 cases. In 25 of those, rounding had
zero allowance on the original pair. Bounding rounding more closely
cannot tell the sender when to consider those other options.

The eight cold starts (seed 0, `--warm 0`) and a HiFi stress replay
(seed 13, `--net-tilt 3`) also had unchanged playback reports. The
stress replay had no misses, 2,008 ms mean played delay and 7.33 ms
RMS separation. The [full-prior upper estimates](#which-probes-cover-playback)
are unchanged and still exceed silence for every profile.

#### What happened before the longest HiFi gap?

In the [single-decision replay](#a-single-decision-before-the-long-hifi-gap)
on seed 0, the review at 40.029439 s compared two commands with the
same delivery bins. Both `timerGain` and `timerRounding` were zero.
The wider search also favored keeping the command. With hindsight,
the original receipts favored grid index 72 after accounting for
motion and 92 if the motion cost was omitted.

To check the effect on actual playback, rerun that decision with
`--price-higher 4 72` and `--price-higher 4 92`. The following counts
use the current sender, two speakers and 12 scored seconds. The last
column gives the change in the five-cost score per speaker-second
relative to the issued command. Positive values are savings.

| Shared delay (ms) | No audio at candidate positions | Rejected by timing | Extra skips | Pair RMS (ms) | Saving |
|---:|---:|---:|---:|---:|---:|
| 914.472 issued | 76,714 | 519 | 63 | 0.569 | 0 |
| 1,036.8 | 52,764 | 11,017 | 0 | 0.585 | +538.63 |
| 1,692.8 | 0 | 73,996 | 0 | 0.590 | −70.87 |

The forecast predicted a loss of 601.36 units/s for the smaller
increase. That move actually prevented 13,452 silent outputs and 63
skips. The larger increase eliminated the audio shortages but still
lost 73,996 slots to timing checks. It saved 137.50 units/s on misses
while the other four costs together rose by 208.37 units/s.

Forecasting which blocks will arrive only addresses the first column
of misses. The control problem also depends on which positions the
receiver can reach and play while changing delay. This replay cannot
tell how much of the coming shortage the sender could predict.

#### Why the sender does not estimate age from the report count

A trial multiplied w by the midpoint of the two survival estimates
1 and `exp(−λ n × block duration)` before rounding. A report might
be delayed by more than this span. Even a report covering many
blocks may contain recent evidence about a continuing outage.

The trial and `6d632e4` used the same warm replay settings as above.
Weighted loss fell in 2 of 64 comparisons, rose in 24 and was
unchanged in 38.
Total silent outputs fell by 26,878 out of 73,727,736 slots. All
those savings were in Monitor, Video and Stage. In Monitor the
fraction silent fell from 3.404% to 3.265%, but mean played delay
rose from 59.9 to 71.9 ms and mean weighted loss rose from
4,408.95 to 4,908.96. These are finite paired replays. No prices
or limits on the target weight region changed.

In HiFi seed 0 the forecast at the fourth review rose from 10.71
to 27.08 misses per speaker-second. Both versions still chose
914.47 ms and had 77,233 silent outputs in 1,151,995 slots plus
63 extra skipped frames. The sender retains the original forecast
target.

### Pricing a predicted miss

At deadline L, let q be the sender's miss forecast, M the cost of
one miss per slot per second and T the timing cost
`latency × L + tracking × (L − target)²`. Charging timing only on
predicted delivery gives `(1 − q) T + M q` before synchronization.
Keep the synchronization charge fixed in the two comparisons.

[`deliveryOffer_price`](../lean/Unisono/Bellman/Coordination.lean) writes the
sender's score as this delivery-weighted price plus an excess D, with
`0 ≤ D ≤ q T` for nonnegative prices. The exact excess is

```text
early = tracking × max(0, target − L)²
D     = q × max(early, T − M)
```

The sender credits latency and late tracking on the fraction q of
predicted misses, up to the miss price. It keeps early tracking in the
score so the credit cannot decrease with the deadline.
`extraTiming_eq_zero` shows that whenever early is zero and T is at most M
the two prices agree, for **every** forecast. This includes partial
delivery after feedback. Before any reports, the sender tests whether
half the observed round trip exceeds the clock budget. If so, the offer
fails now. Let q₀ be the ordinary delivery forecast at the deadline.
The buffer decision uses q = (1 + q₀) / 2 to allow for a later probe.
If half the estimator's round-trip floor exceeds the budget, q stays
one. The price in that last case is M before synchronization when early
is zero and T ≤ M. The price comparison uses the full range of the
priced row in either case (`intervalCharge_bounds`).

The [window comparison](../lean/Unisono/Solutions/Adaptive/UnifiedTightWindowScore.lean)
uses the same timing credit on the predicted and observed miss fractions
at a given deadline. Its effect on their price difference is at most
M times the absolute forecast error. The timing adjustment itself can
persist even with many reports.

For any alternative grid vector B and anchor, let C sum the delivery-weighted
prices and synchronization costs over speakers. Let D sum the excesses.
For the actual proposal A before limiting downward moves,
[`raw_deliveryOffer_le`](../lean/Unisono/Bellman/Coordination.lean) proves

```text
C(A) − C(B) ≤ D(B) − D(A) + netHoldCharge
```

The net charge subtracts the difference between the incumbent's price
including its fee and the selected proposal's forecast score. The
incumbent is always available, so this deduction is nonnegative.

#### Forecast misses at the issued deadlines

Write Q for the sum of the speakers' miss probabilities, M for the
price of a certain miss, and T for the part of the score left after
subtracting M Q. On the grid, T is nonnegative. It includes alignment,
timing on predicted deliveries and any excess timing D.
Let X be the issued vector after the descent limit. Each component
of X rounds down to a grid point at least as late as the corresponding
component of A. The raw delivery forecasts are nonincreasing, so
Q(X) ≤ Q(A). For any joint grid alternative B,
[`applied_miss_price_le`](../lean/Unisono/Bellman/Coordination.lean) gives

```text
M (Q(X) − Q(B)) ≤ T(B) − T(A) + netHoldCharge.
```

At each actual commitment, `sender_miss_price_le` combines this with
the [switching allowance](../lean/Unisono/Solutions/Adaptive/UnifiedTightWindowRun.lean).
The same allowance pays for both the net charge and the posted buffer
fill. The proof uses the history available at that decision, including
the change of report window at a rollover.

In `--trace-levels`, B is the cheapest common grid deadline. The
evaluator reports `rawTiming`, `commonTiming`, `grossHold` and `netHold`
per speaker. When M is positive, `forecastMissCapPerSec` converts the
comparison to nominal missing samples per second per speaker, alongside
`forecastMissPerSec` at X and `commonMissPerSec` at B. At zero price the
inequality still holds but cannot bound the count by division.

The native window report also checks the gain against the difference
in excess timing. Forecast error, realized future arrivals and playback
costs remain separate. These local inequalities leave the unconditional
long-run bound unchanged.

#### Forced mutes at a schedule change

At each timely request with a fresh clock and capture reference, let
`a` be the estimated output time minus the estimated capture time of
the switch frame. Let `g = lqrGateFrac × syncErrGate`. The
[receiver calculation](../lean/Unisono/Solutions/Adaptive/UnifiedTightGuardKernel.lean)
tests the open interval

```text
old delay + g < a < new delay − g.
```

[`switchGuardGap_rejects`](../lean/Unisono/Bellman/Availability.lean)
proves that every candidate fails inside it. Before the switch frame
the candidate is too late for the old schedule. At or beyond the frame
it is too early for the new one. This also rules out a retry with a
full cache. Equality at either boundary stays with the ordinary checks.
The receiver knows these inputs at the request. The sender does not
observe this test when it issues a schedule.

`switchWindow_closed` connects the test to the implemented receiver.
For the play/mute Bellman calculation, take the union of these slots
and missing delivery windows. Overlaps count once. If the union has n
slots, `deliveryOpportunity_eq` prices the additional restrictions at
**exactly `c.missed × n`**. `deliveryService_eq` adds the remaining
rejections above the mandatory callback floor and the extra source
frames skipped on playback. This account uses a single realized trace.
A different policy can change later requests and rejections.

The requested position can fail outside the interval that rules out
every candidate. Write `o` and `n` for the old and new
delays. At `a < o` the receiver requests the old target. At `a ≥ o` it
requests the new target, which still falls before the switch frame
when `a < n`. The receiver then checks it against the old delay.
Given cache coverage, depth and cooldown,
[`stepAskedGuard_target_iff`](../lean/Unisono/Solutions/Adaptive/UnifiedTightDelivery.lean)
proves that the guard rejects this target exactly when
`n − o > g` and `o ≤ a < n`. Another position may still work.

[`scheduledEntry_closed`](../lean/Unisono/Bellman/Availability.lean)
follows that test through the Bellman comparison after a silent slot.
Assume the request is timely, synchronization is fresh, the clock
fence passes, and the capture reference and buffered target meet the
conditions above. Also assume there is no previous command, or there
is a gap and the target is at least `1 + u` frames ahead of the last
command, where `u` is the speed bound.
Under these conditions, if the receiver still fails to play, either the
target exceeds the speed ceiling plus the available jump allowance,
or it lies in the rejection interval above. In the second case it is
inside the forced interval or within `g` of either endpoint. The timing test is exact at every
horizon. The frequency of these opportunities remains to be bounded.

#### What the receiver can play

The broad feasibility test searches for a position compatible with the current
request's cache, lookahead, timing guard, previous proposal and speed
limit. It includes positions that a depleted jump allowance can prevent
the receiver from reaching. Such losses enter the disagreement term.
[`Position.receiver_eq`](../lean/Unisono/Bellman/Positions.lean)
splits the service loss above the callback floor into the cost of
position restrictions, disagreement with the feasible play mask and
extra source skips. The comparison is on the current trajectory.
`recurring_bounds` limits the difference after omitting initial search
errors to the price of the startup misses. `serviceExcessRate_positions`
passes the recurring account to the long-run rate. The controller
must still trade off future availability against timing and changes
in speed.

[`SlotChoice`](../lean/Unisono/Bellman/SlotChoice.lean) also enforces
the regulator's limit on changes of speed. After a gap it enforces
the allowed lag behind the primary proposal and the available jump
balance. This comparison allows any position within those limits
and the request's actual guard. The implementation tries at most
two positions. `command_legal` proves it stays within the comparison
set. `firstIn_correct` proves that a scan of the held intervals finds
the earliest feasible position or certifies that none exists.

Every feasible position is strictly ahead of the last rendered sample
if there was one. The repeated-frame count is therefore zero and the
extra skip count is nondecreasing with position. The earliest position
minimizes immediate misses among plays for **every** compatible history
of device erasures. Only its comparison with silence needs the previous
rendered position. Silence costs one miss. A tie keeps the play.

For one slot, let `m` be the implemented miss count, `b` the least
possible count on this state and `a` the actual count for the local
comparison that uses the last issued command as its estimate. Let
`d = 1` when the device deadline has passed and zero otherwise.

```text
m − d = (b − d) + max(0, m − a) + (min(m, a) − b)
```

All three terms are nonnegative. The first is forced by the current
state. The second is the improvement available from the local choice.
The third is the remaining information cost. `information_requires_erasure`
shows that `a − b` can be positive only if the last command was erased
and the current request is timely. `information_le` bounds it by the
absolute error in estimating the earliest play's miss count.

`serviceExcessRate_eq_bill` averages the sum under the full prior.
[`excess_le_receiver_choices`](../lean/Unisono/Bellman/Receiver.lean)
uses it for the service part of `betweenLoss`. `regretRate_le` bounds
the long-run price of `m − b` by the price of silent slots with a
zero-miss alternative plus `Pace.jumpRate`. The initial jump reserve
is paid at most once per speaker in the prefix bound. The rate of those
silent slots, the effect on later decisions and a proof of positive
networked savings over silence remain open. The one-slot minima
need not be jointly attainable on a different trajectory.

#### Changing the playback history

An **offer** is the set of source positions that pass the actual
request's cache and timing checks before imposing any restriction
from previous commands. The schedule, timestamp inputs, clock state
and available audio determine this set.
[`positionAllowed_none_iff`](../lean/Unisono/Bellman/SlotChoice.lean)
proves that the evaluator's test with no previous command detects a
nonempty offer.

Let `e` be one for a timely slot with an empty offer and zero otherwise.
By `emptyOffer_le` and `restriction_eq`, the first term above splits as

```text
b − d = e + (b − d − e).
```

The remainder is the part of the minimum that changing earlier
commands could affect. `playbackRoom_eq` sums this remainder and
`m − b` over the prefix. The result is exactly the miss price times
the number of timely silences with a nonempty offer plus the same
price times the extra misses on plays. For the simulator, add
`Position.open`, `Position.locked` and `OutputGaps.skipped` before
multiplying by the price. The first two counts are disjoint.

For **any** competing coded solution, write `m′` for its misses at
the same physical output, evaluated on its own history. The proof
of `savedMisses_le` gives a bound slot by slot.

```text
max(0, m − m′) ≤ (m − b) + (b − d − e) + e × 1{m′ = 0}
```

A late callback cannot earn a saving. An empty offer can earn one
only if the competitor plays without a miss there. The last term
therefore vanishes for any alternative whose plays pass the original
request guards, even with different earlier commands and different
information about which commands met their deadlines. The remaining
ceiling can be loose because the best actions on different slots may
be incompatible. A new schedule can change the guards, so the last
term matters in a comparison with an unrestricted policy.

`savedMissesRate_le` integrates the prices jointly over the full
prior and takes the limiting upper rate. It bounds even the sum of
favorable differences, before allowing the competitor's losses to
cancel them. The rate is at most the service debit in
`excess_le_receiver_choices`. For fixed offers,
`savedMissesRate_le_playbackRoom` and `playbackRoomRate_le` leave the
price of open muted slots plus `Pace.jumpRate`. The initial reserve
vanishes in the long run. This only bounds potential savings on misses.
It leaves the frequency of empty offers, changes to timing and
roughness, and the gap to the best network policy open.

#### When the callback cannot stay in play

Suppose the previous output played position x, the next request is
timely, and its n output slots are in the scored prefix. Let ℓ be
the resampler lookahead in frames and u the fractional speed limit.
[`bufferBarrier`](../lean/Unisono/Bellman/Kernel.lean) checks for a
missing source block's first frame in

`[x + ℓ, x + ℓ + n(1 − u))`.

The full transport at the request includes recovered frames, even
ones that the controller might since have evicted. The test is
sufficient. Testing only block starts can miss other obstructions.

[`Buffer.forced`](../lean/Unisono/Bellman/Buffer.lean) proves that
continuous playback must advance by at least n(1 − u) frames. It
cannot jump over a missing frame's open resampler window in a
continuous step of length less than two, since ℓ is at least one.
A frame exactly at the far endpoint need never be read. A mute or
a jump outside the continuous range incurs at least one miss.
[`asked_and_held_of_plays`](../lean/Unisono/Solutions/Adaptive/CodedActions.lean)
ties the available frames to that precise request.

`Buffer.counts` assigns distinct misses to different flagged callbacks.
All these slots are timely. The native evaluator requires the previous
slot and the complete callback to lie in the scored window.

#### When a shortage spans several callbacks

Start at a callback ending in play at position x. At a later request,
consider the n output slots since that play through the end of this
callback. Let s = 1 − u, with 0 ≤ u ≤ 1. Find the first absent block
start a in the same interval as above. Let w be the number of consecutive
missing frames from a. [`Buffer.shortage_le`](../lean/Unisono/Bellman/Buffer.lean)
proves that the missed-sample count over those n slots is at least

`min(w, ceil((x + ℓ + n s − a) / (1 + s)))`.

To keep the count to at most m misses with m < w, the distance from
the earlier lookahead edge x + ℓ to the hole at a must be at least
`n s − (1 + s) m` frames. For zero misses the receiver needs the
full minimum advance n s. This distance accounts for audio that
arrives by the later request. At the earlier decision the receiver
has to predict those arrivals from local observations.

Every earlier request had a subset of the frames now held. Thus any
play in the interval must stay at or below a − ℓ or reach at least
a + w. On the first jump across, intervening silent slots and extra
skips together cost at least w misses. If playback stays behind the
hole, [`Arrival.cursor_step`](../lean/Unisono/Solutions/Adaptive/UnifiedCrossingLoss.lean)
bounds the loss of forward progress by 1 + s per miss. This includes
replays and the first step after a mute, when continuous speed limits
do not apply. The scan stops checking for missing frames at the ceiling
in the formula. A recovered frame before that point ends the hole.

`Buffer.scan_le` keeps the largest count beyond late slots since the
last callback ending in play. It carries the previous credit into a
new interval only at such a boundary. For A late slots, B flagged
callbacks and S additional misses from the scan, `Buffer.extra_le`
and `Buffer.bill_le` give a bill of at least
`c.missed × (A + max(B, S))` per speaker. The maximum prevents
double counting. Before the first callback ending in play, only the
deadline test contributes to the scan. The native evaluator starts
each speaker's scan inside the scoring window.

#### Minimum playback speed and earliest delivery

Suppose a speaker plays position x at output i. Let n be the first
positive lookahead boundary among captured frames that no admissible
transmission schedule could reach through output k ≥ i. This uses
capture handover, the network delivery bound and the device callback.
For M misses in outputs i+1 through k and s = 1 − u with 0 ≤ s ≤ 1,

    x + s (k − i) < n + (1 + s) M.

For M = 0, the distance n − x must exceed s (k − i). Equality
already forces a miss. A different position at i could provide
more buffer but could itself cost misses or increase latency,
tracking error, synchronization error or roughness.

[`PaceScan.step`](../lean/Unisono/Bellman/Kernel.lean) keeps two
numbers. Start both at zero. For slot k let p be the count already
proved and a the largest retained value of x − s i + (1 + s) pᵢ,
where pᵢ includes the charge through i. With no unavailable boundary
the deadline count is zero. Otherwise it is

    max(0, floor((a + s k − n) / (1 + s)) + 1).

Add one to p if the slot is late or precedes first use. Take the
maximum of this updated p and the deadline count before using a
play at k to update a. This preserves credit across disjoint
shortages and counts overlapping shortages only once.

[`Buffer.preload_lt`](../lean/Unisono/Bellman/Buffer.lean) proves
the zero-miss condition. `Buffer.paceScan_le` proves by induction
that a + s k is at most the current cursor plus (1 + s) times the
actual count through k. `Buffer.paceMisses_le` supplies the physical
bound on the cursor from `Arrival.before_usable`.

For the implemented receiver, every play advances at least s frames
from the last play, even after silence. If there are m silent slots
in outputs i+1 through k, the other k − i − m outputs each advance
the playhead. With s > 0 the stronger necessary condition is

    x + s (k − i) < n + s m.

For example, after playing position 2 at unit minimum speed, two
slots before position 3 becomes usable must both be silent. A policy
that jumps back to position 0 could play through both slots, although
the repeat would cost misses.

`PaceScan.forward` uses s in place of 1+s in the projection and
in the divisor. If the next rendered position advances less than s,
the scan discards the old projection **before** testing that slot.
It keeps the paid count and starts again at the new position.
[`Buffer.forwardScan_le`](../lean/Unisono/Bellman/Buffer.lean) bounds
the count by actual silent slots for every policy. It needs no
assumption about how that policy resumes. The proof tracks the last
rendered position plus one minimum step, or zero before first play.
Adding s times the silent count bounds the incoming projected demand.

`Buffer.receiver_preload_lt` uses the implemented receiver's advance
theorem to rule out resets. For a deadline at k in a prefix of K
outputs, let pⱼ denote the scan's count up to but excluding j.
The first inequality starts from position zero at slot zero. It
applies even before the first play. Each play at i < k supplies the
second inequality at its actual position x.

    s k < n + s p_K
    x + s (k − i) + s pᵢ₊₁ < n + s p_K

A later play can commit the earlier count for a disjoint shortage.
Two deadlines covering the same silence cannot charge it twice.

`Buffer.reserve` takes the largest of the inventory and both physical
bills per speaker before averaging. At u = 1 it omits the forward
scan. Outside 0 ≤ u ≤ 1 it uses inventory alone. The `--windows`
evaluator starts each scan at the first scored output, uses finite
witnesses for delivery and checks the results against the scored
misses and silent slots. The proof uses the full prefix from device
startup. Only the offline evaluator and the bound see physical deadlines.

[`Buffer.floorPrice_le`](../lean/Unisono/Bellman/Buffer.lean) uses
the same clipping, horizon and full prior as the Bellman price.
[`Timer.charge_le_reserve`](../lean/Unisono/Bellman/Timer.lean)
limits the value of a change to the fixed-action price less the
infimum of the larger of this bound and the
[committed cost](#what-is-still-avoidable-at-a-buffer-decision)
over the alternative continuations. The inventory test uses each
alternative's **own** previous positions and arrivals.
The controller never receives this diagnostic. The cap can only
reduce the existing timer charge, so the uniform accumulation bound
below still holds. A replay cannot establish a numerical improvement
after the policy search.

For HiFi and Video on seed 0, score 12 seconds after 40 seconds of
warm-up. The last column divides the largest positive deficit
x + s (k − i) − n by 48,000 frames per second. Keeping continuous
playback from i through that deadline requires starting farther back
by more than this amount, even at the slowest permitted speed.

| Profile | Speaker | Silent slots | Extra skips | Inventory | Arrival | Forward | Peak deficit in seconds |
|---|---:|---:|---:|---:|---:|---:|---:|
| HiFi | 0 | 60,722 | 50 | 18,036 | 15,996 | 32,005 | 0.666 |
| HiFi | 1 | 16,516 | 13 | 2,864 | 1,784 | 3,569 | 0.074 |
| Video | 0 | 133,195 | 7 | 38,797 | 36,757 | 73,544 | 1.531 |
| Video | 1 | 130,514 | 4 | 23,621 | 22,654 | 45,326 | 0.939 |

Across the 64 warmed HiFi draws, the forward scan counted 40,735
silent slots out of 84,228. Taking the largest lower bound per speaker
and draw brought the count from 25,225 to 40,832 of the 84,291 total
misses, including 63 extra skips. The increase came from seeds 0, 2
and 7. Playback and all five scores were unchanged. The remaining
misses may also have been unavoidable from those positions.

On Video seed 1, one speaker had 588 silent outputs with scheduled
copies, down from 1,353 on commit `81e9045`. The inventory bound fell
from 676 to 356 and the physical scan stayed at zero. On seed 3 the
total across both speakers rose from 10,540 to 11,436. The physical
bound alone cannot predict which policy will recover more audio.

Across the eight profiles on seed 0, the forward scan matched the
previous lower bound over the first two seconds and improved it over
the first twelve. For LipSync, Monitor, Video and Stage on seeds 0
through 7, it improved 38 of 64 speaker counts in the warmed windows.
Use `--windows` to read `PaceReserve`. The full-prior numerical upper
bound still exceeds silence in all eight profiles.

#### What is still avoidable at a buffer decision?

For handover b and scoring horizon T, count the outputs strictly before
both times on each speaker. Call that index k. Every admissible policy
with the same history through the cut has the same positions and the
same missed-sample count before k. Future playback, repairs and
transmissions can all change. The physical deadlines apply to every
one of those continuations.

[BufferLimit](../lean/Unisono/Bellman/PlaybackKernel.lean) runs a
backward calculation from the end of the prefix. At a slot let x be
the last played position plus s = 1 − u if the preceding slot played,
the last played position after a mute, or zero before any play. Let n
be the earliest unavailable positive lookahead boundary at that slot.
An absent boundary means infinity. The suffix state has a count F of
forced mutes and a strict position limit L. Start at (0, ∞). With L′
the next limit, use the following update.

| Current slot | Increment to F | L |
|---|---:|---|
| No compulsory mute | 0 | min(n, L′ − s) |
| First forced mute after an open slot | 1 | min(n, L′) + s |
| Forced at the start or after another forced slot | 1 | min(n, L′) |

The two reasons for a forced mute are a callback that missed its
deadline and an output before the first usable audio. Define V(x) as
F plus the least nonnegative integer m with x < L + (1+s)m. At exact
equality one more miss is necessary. A policy may resume from an
older position and pay for repeats. Restricting all alternatives to
the implemented receiver’s forward motion would overstate this floor.

For an ordinary step the next input x′ satisfies
x + s ≤ x′ + (1+s) × missedAt. Also x′ < n + s. On a forced
mute, x′ < n. Dropping the restart step can reduce x by at most s,
and consecutive forced slots leave it unchanged. These facts give the
[one-step Bellman inequality](../lean/Unisono/Bellman/BufferValue.lean)

    Vₖ(x) ≤ missedAt(k) + Vₖ₊₁(x′).

Thus past misses plus V is nondecreasing. The increase at each step
is nonnegative and all increases sum to actual misses less the
starting price. The charge can increase before the first silent
sample. A sequence of reviews cannot spend the same credit repeatedly.

At each handover, add the first crossings and changes of speed already
settled to the speaker average of this miss count times c.missed.
Normalize by the full horizon and clip once before integrating over the
full prior. Call the result P(b). The lower integral suffices.
`floor_le_value` bounds P(b) by the Bellman value before the action.
For any B ≥ b, `suffix_le` proves

    ∑_{j=b}^{B−1} (senderLoss(j) + betweenLoss(j)) + remainingLoss(B)
      ≤ price(live) − P(b).

`excess_le_cut` uses this cap once per horizon for any sequence of
cuts. It retains earlier decisions, the initial restriction on messages
and overflow beyond the clip.

##### How much can the receiver recover without replaying audio?

The [implemented receiver](../lean/Unisono/Solutions/Adaptive/UnifiedTightAlgorithm.lean)
advances by at least s frames between played samples, including after
a gap. The next due position d is the last play plus s, or zero before
the first play. Silence holds d fixed. One missed output releases s
frames of demand. A different receiver can resume earlier or rewind.
For a play at y with m missed samples already charged on that slot,
allow it an additional

    r = max(0, d − y − s m)

frames of relief. Set r to zero for silence. `receiver_relief` proves
that r vanishes for the implemented receiver on every world trajectory.
`advance_step` uses the actual r for each alternative. On a forced
slot, increase F by one and keep L′. On an open slot, keep F and set
L = min(n, L′ − s) + r. This ordering prevents a later rewind from
paying for a deadline already missed. The price is F plus the least
nonnegative integer j with d < L + s j. For example, after playing
position 2 at s = 1 with frame 3 unavailable for two more slots,
advancing requires two mutes. Playing 1.5 then 2.5 costs one repeat
and supplies half a frame of relief.

`receiver_saved_le` bounds the reduction in missed samples for every
continuation sharing the cut. For each speaker take the larger of
the two committed counts, including past misses in each. Compare
their weighted average with the alternative's whole-run inventory
reserve and take the larger value. Add settled timing and roughness
and clip once per trajectory. `old_le_combined` proves that the result
dominates the earlier maximum of two prior averages. Both
[timer comparisons](../lean/Unisono/Bellman/Timer.lean) use this price.

`continuationFloor` minimizes the price over the same feasible
continuations. It lies between P(b) and the Bellman value.
`between_and_remaining` applies the bound after the sender acts to
`betweenLoss` and the following `remainingLoss` together.
`excess_le_continuation` uses the stronger floor once per horizon
against every admissible competitor under the full prior. The policy
minimization and long-run expectation remain unresolved. The receiver
never observes future deadlines.

##### What does advancing the playhead cost?

Use the same [backward scan](../lean/Unisono/Bellman/BufferValue.lean)
at a speaker's output slot. Write C for the number of source frames
captured at the cut, d for the incoming position, and B = C − d.
This measures how far playback trails capture. Some of those frames
can still be in transit. When the scan returns a finite limit L and
F compulsory mutes, **any** continuation with at most F + m future
misses must satisfy

    B + D m > C − L.

`policy_inventory` uses the general scan, its incoming position and
D = 1 + s, where s = 1 − u. It applies almost surely under the full
prior for each admissible coded policy, at every cut. The underlying
path inequality uses only the physical constraints. Information alone
cannot make a frame arrive earlier. `receiver_inventory` uses the
forward scan, its next due position and D = s. The distinction matters
after a mute. Equality costs at least one more miss. No finite L means
this test imposes no extra requirement. Satisfying it does not supply
the missing packets, prove the cache holds them, or guarantee that
the timing checks will pass.

For the forward scan, let V be the future miss price. Its change over
one decision gives an accounting identity. `minimum_step`, `wait_eq`
and `play_eq` establish the three cases.

* Playing at the minimum due position spends no additional inventory
  if the physical deadline allows it.
* A mute costs one miss. Its extra charge is zero if the deadline
  calculation already required a miss. Otherwise the charge is one.
* Playing at y above d costs any actual skips plus the increase from
  V(d + s) to V(y + s) for the next slot. The increase can be positive
  even on a slot that sounds fine.

`receiver_charges_eq` sums this identity through all subsequent plays,
gaps and restarts. The native evaluator checks it at **each slot**
of a forward suffix. On the controller at `0be7099`, run

```sh
lean/.lake/build/bin/unified-eval --proof-prior --profile HiFi --seed 0 \
  --runs 1 --warm 40 --history 0 --seconds 12 --drain 3 --windows --trace-levels
```

The `BufferSpend` rows at `cut=window` give counts over the next 12 s.

| Speaker | Committed | Wait | Advance | Skipped | Total misses |
|---|---:|---:|---:|---:|---:|
| 0 | 31,912 | 28,714 | 91 | 50 | 60,767 |
| 1 | 3,479 | 12,947 | 90 | 13 | 16,529 |
| Both | 35,391 | 41,661 | 181 | 63 | 77,296 |

Of the 77,233 silent outputs, 76,714 lacked delivered audio at the
positions tried and 519 failed timing. Thus at least 41,142 of the
41,661 charged waits coincided with missing audio. `SlotChoice.saveMute`
was zero on both speakers. The 41,661 waits are **not** an estimate
of savings from changing the last action. They include occasions when
the relaxed deadline allowed progress but the receiver had no usable
choice. Earlier transmission and inventory decisions affect these waits.
The [world diagnostics](unified-world-audit.md#what-service-does-the-prior-imply)
explain why a median packet delay alone misses the risk.

The split also changes with the draw. Across seeds 0–7 the HiFi totals
were 37,938 committed, 41,664 waits, 667 advances and 63 skips. Seed 0
alone contributed 41,661 of those waits. On seed 2, advancing committed
291 of the 459 misses. On seed 69, a separate example with a long
directed outage, the receiver already owed 28,580 of its 30,265 misses
at the cut. These examples cannot establish a population ranking of
control errors.

##### Which forecast can change the pace decision?

Relax the forward price to H(d) = F + max(0, (d − L)/s), using just F
when there is no finite limit. Use the same horizon throughout and
define each increment as actual misses plus the change in H.
`rounding_budget` bounds the sum of increments minus the integer
action charges between zero and **one miss per speaker**. Reinitializing
at every request would lose this property. `inventoryCost_bounds` keeps
the integer commitment at the cut, uses fractional increments thereafter
and retains actual timing and roughness. The excess over the exact
objective is at most the price of one miss after averaging speakers.
`inventory_rate_eq` proves equality of the two long-run rates under
`unifiedMeasure`, for any choice of cut per horizon.

On a play, the inventory term is H(y + s) − H(d + s) for the next
slot. `continuous_movement` bounds it by 2u/s for an accepted continuous
step. Denote the forecast of the next finite L by ν. Its missing mass
is the probability of no finite limit. The marginal price in misses
per frame is p/s with p = ν{L < y + s}, using the left derivative
at an atom. `expectedMovement_le` proves the supporting inequality
without a density or a moment assumption on L.

Let g be the receiver's regulation gain, κ the positive scale of
the quadratic stage cost and M the price of a miss. Completing the
square gives the position correction in frames

    b = (1 − g) M p / (2 κ gainE(g) s).

`receiver_belief_le` compares the implemented accepted step with
any fixed change of pace satisfying both limits. For the nominal
quadratic continuation plus expected inventory consumption, its extra
cost is at most

    κ [gainE(g) (issuedTarget − (desired − b))]² / (1 − g).

The probability is evaluated at the **issued position**, so obtaining
zero residual involves a self-consistent decision. Against a better
informed action z, `receiver_movement_le` keeps the signed term
M (1{L < y + s} − p) (y − z) / s on the same draw. One cannot assume
its expectation vanishes. These are local statements for 0 < g < 1.
The live controller does not yet estimate this distribution or use
the correction. A rejected play, a restart and the gap between the
quadratic continuation and the actual five-term objective remain
separate issues.

##### How do these charges enter the Bellman comparison?

`receiver_saved_le_charges` bounds how many misses an alternative
sharing the prefix can save by the sum of action charges plus its
own rewind allowance. The allowance cannot reduce the price below
the general physical floor. `price_le_recovery` adds the implemented
timing and roughness costs and subtracts the competitor's corresponding
costs before taking a positive part and clipping on each draw. The
bound needs no independence between delivery, clocks and actions.

`between_le_recovery` bounds `betweenLoss(b) + remainingLoss(b+1)`
by the supremum of these expected recoveries over policies agreeing
through the sender action at b. The policy is chosen outside the
expectation. `excess_le_recovery` uses this sum once per horizon,
retaining the initial restriction, preceding decisions, sender action
and overflow. The expected recoveries still need numerical bounds.
The [eight-profile evaluation](#which-probes-cover-playback) is
unchanged. Its upper bounds remain coarse finiteness bounds for every
weight profile. No simulated oracle or certified positive savings
region is available from this calculation.

##### Checking the commitment on replays

The following tables retain the earlier receiver revision for
comparison with the [original runs](#playback-opportunities-on-the-warmed-hifi-draws).

The evaluator prints `BufferCut` with `--windows`. Add `--trace-levels`
to see the timer and the latest block it knew. The row for a block
uses the handover of that block, which can precede the timer. In a
52-second HiFi run on seed 0 with the same prior, the trace gives
the following sums across two speakers. Command times are rounded.
They label the reviews associated with the preceding handovers.

The first pair of bounds allows arbitrary restarts. The last pair
keeps the minimum step through gaps. All counts include both speakers.

| Review (s) | Latest block | Delay (ms) | Future misses | Required | Removable at most | Required with advance | Removable with advance at most |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 10.01 | 2001 | 922.22 | 77,301 | 16,099 | 61,202 | 32,210 | 45,091 |
| 20.02 | 4002 | 919.64 | 77,301 | 16,628 | 60,673 | 33,270 | 44,031 |
| 30.02 | 6003 | 917.05 | 77,301 | 17,149 | 60,152 | 34,312 | 42,989 |
| 40.03 | 8004 | 914.47 | 77,301 | 17,691 | 59,610 | 35,395 | 41,906 |
| 50.04 | 10006 | 924.80 | 520 | 0 | 520 | 0 | 520 |

All five cuts have zero compulsory mutes remaining. The positive
estimates come from the incoming position and the physical deadlines.
At the 40 s window boundary, the two calculations require 17,690 and
35,393 future misses. The earlier `PaceReserve.forward` count of
35,574 uses later playback positions. The new advance calculation
requires none of those positions for this receiver.

At the **start of scoring** on each of the [64 warmed HiFi draws](#playback-opportunities-on-the-warmed-hifi-draws),
the same calculation gives the following totals across both speakers.
The history through 40 s stays fixed. The next 12 s of playback may
change freely within the constraints of the model.

| Seeds | Actual misses | Forced mutes | Required | Removable at most | Required with advance | Removable with advance at most |
|---|---:|---:|---:|---:|---:|---:|
| 0 | 77,301 | 0 | 17,690 | 59,611 | 35,393 | 41,908 |
| 1–63 | 6,990 | 3,242 | 3,950 | 3,040 | 4,656 | 2,334 |
| 0–63 | 84,291 | 3,242 | 21,640 | 62,651 | 40,049 | 44,242 |

On six draws the forced mutes alone account for every miss. The
incoming position adds a positive lower bound on four other draws.
On seed 47 the old controller had audio in its cache for all 248 misses.
Timing checks rejected 124 outputs per speaker. The
[revised sender](#holding-a-delay-between-two-grid-points) avoids
this jump on the same draw. Both delivery bounds
are zero. The remaining 53 draws have no misses, so both savings
ceilings are zero. We reran seeds 0–7 and every additional seed with
misses for the advance calculation. An earlier decision could change
the incoming position, so these counts apply only at the given cut.

The Float checks compare each estimate to the actual score and
check the one-step inequality on every slot, including warm-up.
They neither show that the maximum saving is attainable nor tell
the sender how likely the outage was at a particular review. The
estimator must predict from its own history. Bounding that error
and the remaining control costs under the full prior is still open.

#### Separating timing prices from missing audio

A second test uses the same delivery bounds and asks what complete
**source coverage** would cost on this draw. The evaluator lets
each source frame choose its own best delay above its arrival bound,
allowing one output period for interpolation. It waives sync, roughness
and missed-sample costs. This can give an unrealistically low price.

To keep the comparison symbolic, call the `FullTiming` minimum for
latency alone A (seconds), the minimum for squared tracking error alone
B (seconds squared) and the output rate N (slots per speaker-second).
For nonnegative prices, full coverage costs at least

    A × c.latency + B × c.tracking.

The two minima need not occur at the same delay. If the sum exceeds
N × c.missed, the objective prices even this optimistic relaxation
above silence. The converse gives no guarantee. The test leaves
partial coverage open. A finite window can also have every output
playing while some of its source frames remain for later playback.

For example, run the evaluator twice on the same sampled paths,
keeping the controller fixed and changing only the reporting weights.

```sh
for weights in \
  '{"sync":0,"latency":1,"tracking":0,"roughness":0,"missed":1}' \
  '{"sync":0,"latency":0,"tracking":1,"roughness":0,"missed":1}'
do
  lean/.lake/build/bin/unified-eval --proof-prior --profile Video \
    --score-weights "$weights" --warm 40 --history 0 --runs 8 --seed 0 \
    --seconds 12 --drain 3
done
```

On seed 0 the `speaker=all` rows gave A ≈ 0.172475,
B ≈ 0.123679 and N ≈ 47,999.79. With Video's example prices,
the minimum tracking charge in this calculation was about 24.74
times the cost of silence. The controller played 77.08% of output slots
and paid 11,045.15 per speaker-second for all five terms, versus
47,999.79 for silence. On seeds 1 through 7 the same optimistic
tracking charge ranged from 0 to 1,210.03 per speaker-second.
Use `--score-as Video` in place of `--score-weights "$weights"`
to obtain these prices directly. These are finite Float results
for the example weights. They establish neither the optimal number
of misses on a draw nor a long-run loss rate.

#### Choosing the first buffer

The sender chooses the first schedule by comparing caps on the joint
delay proposal. For each speaker that failed clock admission without
delivery reports, consider two forecasts for that buffer. The first
continues to reject playback. The second uses ordinary delivery if the
round-trip floor permits recovery. Other speakers keep their forecasts.

[`Opening.paid_midpoint`](../lean/Unisono/Bellman/Opening.lean) pairs any
assignment of those forecasts with its opposite. The sender's price of
each candidate is their mean, including the same synchronization,
tracking, latency and fill costs. For the issued cap and any one
alternative on the same menu, let a and b be the two forecasts' price
differences, issued minus alternative. `Opening.first_cap_regret` proves

```text
max(0, a, b) ≤ max(0, −a, −b)
max(0, a, b) ≤ |a − b| / 2
```

Thus keeping the issued cap minimizes worst regret for this pair of
actions and forecasts. This comparison uses no recovery probability.
For openings strictly between capture handovers,
`Opening.recoveryDebit_sum` integrates the positive gain from switching
caps under the full prior. Each speaker's two forecasts differ in price
by at most M, with the same order at both deadlines. Summed over any
number of handovers, the charge per speaker-second is bounded by

```text
ermRoundDur × M / (2 n)
```

for positive horizon n. This allows even the alternative cap and
recovery pattern to vary by trajectory. The sender opens the schedule
only once. The bound therefore vanishes with n. It applies to the
forecast price of the first round. Delivery errors, repeated rejections
at later timers and the effect of that first buffer on later playback
remain separate. Neither this charge nor the unused-fill comparison
below bounds that continuation error.

`Opening.gain_le_exposure` uses the levels actually stored by the sender. Let `a` be the share of
the first fill charged by `openingShare`, `x` one speaker's level in
seconds and `d` the amount of reusable audio. Giving credit only for
audio that can be reused costs

```text
a x + (1 − a) max(0, x − d) = x − (1 − a) min(x, d)
```

for nonnegative x and d. Compare both caps at the same demand using
the sender's full opening forecast. The chosen cap minimizes the posted
score. The alternative's gain after the correction is at most
`(1 − a) × c.missed × rate` times the mean unused delay of the chosen
schedule. This holds for every demand. A different effect on future
delivery or on later control belongs to the forecast error.

`Opening.between_eq` splits `betweenLoss` at the first schedule if it
occurs strictly between two capture handovers. A decision made on a
handover stays in the sender term. Only whole admissible policies
compete. A policy can keep the effective step or choose a grid cap
from the sender's local history. `Opening.common` proves that all these
continuations see the same incoming event. The alternative changes the two
initial level fields in the sync packets that pass the send gate.
The remaining decisions and schedules outside this menu retain their
own cost. This split and the timer split each start from the same
`betweenLoss`. Adding their two bounds would count some decisions twice.

For each pair of continuations, `Opening.pair_bounds` conditions the
clipped cost difference on that history. It subtracts the predicted
positive gain from the positive posterior gain, down to zero, then
credits the negative posterior gain before optimizing over policies.
The resulting residual is at most the menu loss. With at least one
speaker, the schedule stays nonempty, so the reverse inequality over
**any number of handovers** needs at most the following extra cost
per second for a positive horizon n.

```text
(1 − startupShare) × c.missed × rate × maxLat / n
```

`Opening.excess_le` removes this vanishing term in the full-prior
comparison against every admissible competitor. The guarantee applies
to symbolic weights, valid knobs and arbitrary finite deployments
with speakers. Bounding the residual still requires controlling how
the first decision affects later playback.

#### Selecting a delay at a sender timer

[`Timer.actions`](../lean/Unisono/Bellman/Timer.lean) recovers the
issued and alternative wire actions from the same local timer view.
The alternative uses the joint grid proposal with the existing descent
limit. It replaces levels only in sync packets that passed the gate.
If no timer commits between consecutive handovers, the observation is
empty. The comparison fixes the run before this decision. It searches
over admissible whole policies that retain its effective transition or
issue the alternative. Later choices can change in both searches.

For a fixed pair let d be the clipped five-cost difference, positive when
the alternative saves cost. Write z and r for its conditional means given
the full local timer history and the two retained sender states. Let y be
the score difference from `timerGain`, which sees only those states.
The value of taking a positive signal q on a fixed pair is the integral
of d over the event q > 0. Ties keep the current action.

[`Timer.selection_split`](../lean/Unisono/Bellman/Timer.lean) proves
that the value lost by using y instead of z is exactly

```text
E[ |z| × 1{z and r choose differently} ]
+ E[ |r| × 1{r and y choose differently} ].
```

The first term is at most half the root mean square distance between
the two conditional means. The sum is at most the average absolute
realized gain on disagreements between d and y. These expectations
use the full prior. Choosing between entire continuations given a local
observation is a relaxation. Other hosts may lack that observation.
The native replay follows the ordinary algorithm after one replacement,
including the change to the sender's stored levels. It measures a single
pair. In particular a changed internal level can leave the current wire
action unchanged. A sample average cannot certify the two policy searches.

[`Timer.loss_le_between`](../lean/Unisono/Bellman/Timer.lean) places
the cost of fixing this choice inside `betweenLoss`. The receiver already
pays for settled service and continuous changes of pace. To avoid counting
them twice, `parts_loss` restores the difference between the two searches
with and without this debit. `pair_selection` caps the forecast charge
by the value of the retained-state decision. `excess_le_timer` uses the
result after taking the continuation infima and suprema.

For B handovers let N = B × block duration / round duration.
`active_time` bounds the number of commitments by N on every path.
Let M be the miss price times the sample rate. For each interval
take the forecast advantage of keeping the command, clipped to [0,M].
The margin is zero when no timer commits or the forecast favors the
alternative. At exposure α / N the full-prior excess of the timer
formula over the original residual is bounded by

```text
(α / N) × E[ ∑ⱼ max(0, min(M, −yⱼ)) ] ≤ α × M.
```

`risk_sum_eq` and `residual_bounds_margins` give the first bound.
`risk_uniform` gives the second uniformly in the horizon and comparison
cap. At B = 0 the exposure is zero. The native `--trace-levels` rows
report the individual margins before scaling by the exposure.
This bounds the additional error of the pricing formula. It leaves
the posterior gains, other decisions and sustained playback savings
to be bounded.

#### Pricing a refill

Let T be the round duration, u the speed bound and M the miss price
times the sample rate. Consider a buffer increase z. Slowing playback
for T/2 to gain x seconds, then returning to nominal speed, changes
speed twice by x/(T/2). The two changes give the mean roughness cost
q x² with q = c.roughness / (T/2)⁴. The nominal refill saving is

    g(x) = M x / T − q x²,    0 ≤ x ≤ max(0, min(z, smoothRoom, u T/2)).

The opening fill and the mode permitting abrupt cuts get zero credit.
For an eligible rise, [`Refill.best`](../lean/Unisono/Bellman/Refill.lean)
proves that choosing x instead of the computed maximizer x₀ costs at
least q(x−x₀)² in this calculation. Let C be the maximum credit with
the entire allowed rise available. `speed_cap` gives C ≤ M u/2.

Take the positive part of each schedule's total credit after deducting
its existing discount, then divide by the speaker count. Call these
amounts i for the issued command and a for the proposal. For signed
forecast y, `fractional` maximizes the clipped advantage over a common
fraction of the two credits between zero and one. This yields

    f = max(0, min(M, y + max(0, a−i))).

The evaluator prints f as `paceOpportunity`. With exposure e = α/N as
above, `predicted_le_posted` proves that the expected sum of e f costs
at most the expected sum of e max(0, min(M, y)) plus α C. The bound
holds at every horizon, including when no commitment occurs.

Receiver motion can differ from this plan. For one pair of policies
let r be the conditional expected five-cost saving given the retained
sender states. The residual charge is

    s = max(0, E[max(0, r−e f)] − E[max(0, −r)]).

The same continuations pay for harmful changes and receive credit
for beneficial ones. `shortfall_bounds` puts the positive part of the
pair's mean saving between s and s + E[e f]. `shortfall_le_replay`
bounds s by the expected positive excess of the realized saving over
e f. `loss_bounds` and `residual_bounds` carry this interval through
the causal policy searches and the receiver settlement.
[`excess_le_refill`](../lean/Unisono/Bellman/Refill.lean) places α C
outside both long-run limits. The remaining posterior error includes
availability, source skips and future speed changes. Its magnitude
and sustained net playback savings remain open.

#### Future demand for the same buffer

[`Timer.Retention`](../lean/Unisono/Bellman/Retention.lean) compares the
issued and alternative commands at one actual commitment. Let Aᵣ and Bᵣ
be their full drain prices at speaker r, or zero when the charge is
disabled. [`drainBill`](../lean/Unisono/Solutions/Adaptive/UnifiedAlgKernel.lean)
adds the first W = max(1, ermWindow) explicit prices to the capped
`beyondWindow` approximation. For a rise x, revision i = 1,…,W costs
`latency × z + tracking × z²` with `z = max(0, x − i × max(0, drainStep))`.
These prices measure excess above the former buffer. Playback can differ
from the forecast and the capped tail can differ from the discrete sum.

At each speaker the same later demand can absorb some of either bill.
With credit d the remaining bill is max(0, Aᵣ − d), and likewise for Bᵣ.
Larger rises have larger or equal charges at each revision. This lets
`equivalent_credit` represent even a different shared credit at each
revision and for the terminal reserve by a single credit per speaker.
Different future observations or demands caused by the choice of action
belong to the continuation error.

With q = `retentionShare`, n = max(1, R) and Y = `timerGain`, the sender
charges q times half each bill. The resulting interval is

    E = q × Σᵣ |Aᵣ − Bᵣ| / (2n)
    Y − E ≤ gain with the shared credits ≤ Y + E.

Both endpoints are attainable by choosing credits per speaker.
`minimax` proves that shifting the center by h increases the worst
absolute error to E + |h|. `decision_endpoints` gives worst regret
max(0, Y + E) for keeping and max(0, E − Y) for switching. The smaller
one is max(0, E − |Y|). The accounting charges the former, clipped to
the stream miss price M. `estimate_split` includes the cost of departing
from the sign rule. The algorithm never observes the future credits.

`between_le_retention` substitutes this clipped price f into the same
posterior shortfall and receiver settlement as the refill comparison.
`bayes_error` splits squared error on the paired five-cost difference
into future uncertainty given the local history, information lost in
the retained state, and error predicting its conditional mean. Only the
last RMS error enters the shortfall bound, with credit for harmful
switches. Its full-prior size remains open.

For the clipped price above the nominal opportunity max(0, min(M,Y)),
`uncertainty_sum` bounds the total at **every horizon** by
`α × min(M, q × drainBill(maxLat) / 2)`, or zero with abrupt descent.
`excess_le_retention` carries this term outside the two limits. This
ceiling can reach the full price of silence. It is a finiteness bound.
The proof leaves the posterior shortfall and all off-menu alternatives
in the comparison.

#### Reconsidering a buffer command

The [sender calculation](../lean/Unisono/Solutions/Adaptive/UnifiedTightWindowKernel.lean)
compares the issued schedule with one feasible proposal. Positive savings
favor the proposal. Both branches can reconsider at the next timer.
The evidence, offers and renewal hazard stay fixed **in the forecast**.
The actual policies in the comparison continue to see new observations.

Let T be the round duration, M the price of a second of missed samples
and β the exponential survival forecast from the public mean switch rate.
The mean number of additional rounds is a = β/(1−β). Let f be the
difference in recurring delivery and timing prices plus the difference
in exit reserves multiplied by 1−β. The delivery estimate uses the
retained late counts and neighboring misses. The predicted cost of a
move is the speaker average of M times absolute buffer displacement
divided by T, less the credit for a feasible change of pace and return.
Each direction must pass the sender's descent test.

For a continuation difference x put z = f + βx. Write P and I for the
nonnegative costs of moving to the proposal and to the issued schedule.
Omit each move from its minimum when infeasible. After subtracting a
common continuation cost, the Bellman update is

    B(x) = min(z, P) − min(0, z + I).

In [Review](../lean/Unisono/Bellman/Review.lean), `bellman`, `fixedPoint`
and `contraction` prove that the unique fixed point v is (1+a)f clipped
above at P and below at −I whenever the corresponding moves are feasible.
`exit_once` proves that before clipping this sum pays the terminal reserve
once. The current decision is fixed on each side. Its signed forecast y
is `timerGain` + βv. `iterate_credit` bounds the error from using n updates
starting at x by βⁿ⁺¹ |x−v|. The evaluator uses the closed form. These
are exact arithmetic claims for the frozen calculation. They leave
forecast error, floating-point error and the effect of further commands open.

For one pair of admissible continuations let d be the realized difference
of their capped average costs across all five objectives. Let r be its
conditional mean given the retained sender states. `selection` splits
the value lost by the sign of y into the cost of discarding observations
and the cost of disagreeing with the sign of r. The evaluator reports
regret against the better realized replay, which also includes the value
of seeing the future.

Set Y = e max(0, min(M, y)) at an active commitment and zero otherwise.
The evaluator uses e = T divided by the scored duration. For the long-run
bound use the symbolic e = α/N above. The [shared scalar function](../lean/Unisono/Solutions/Adaptive/UnifiedTightWindowKernel.lean)
`reviewResidual` returns

    h = max(0, d−Y) if y > 0, and d otherwise.

This preserves harmful outcomes on holds. `replay_eq`, `replay_bounds`
and `replay_le_positive` prove

    s = max(0, E[max(0, r−Y)] − E[max(0, −r)])
    t = max(0, min(E[d], E[h]))
    s ≤ t ≤ max(0, E[d]) ≤ t + E[Y]     and     t ≤ E[max(0, d−Y)].

The expectations precede the policy searches. `loss_mem` optimizes t
over the same causal continuations as the two-command part of
`betweenLoss`. `parts_mem` restores E[Y] before settling the receiver
debit. `reviewBound_mem` bounds the total extra charge by αM at every
horizon. `excess_le_review` carries this replacement through the
long-run comparison under the full prior. If the forecast always says
hold, Y vanishes and t recovers the original positive mean gain. In that
case the estimate explains none of the gain. Bounding the optimized
replays and proving sustained savings over silence remain open.

#### Service cost during a buffer increase

For a speaker moving from delay X to Y at source frame f, put x = Y − X.
Choose any h ≥ 0. Intersect the scored output slots with the physical
interval

    [capture(f) + X + h/2, capture(f) + Y − h/2).

The sender knows the delay change. It does not observe the physical
timestamps or the receiver's future rejections. The physical interval
can differ from the guard test in the receiver's estimated time.
The evaluator uses h = 0 and h equal to twice the gate tolerance.

[`Switch.increment_mem`](../lean/Unisono/Bellman/Switch.lean) opens
the receiver's actual rejections in this interval while keeping
compulsory callback mutes closed. It recomputes the minimum binary
play/mute cost. This is a change in the value of the constraints on
the issued trajectory. It does not predict what the receiver would
have done under another schedule. Each interval opens only slots
left closed by all earlier intervals.

Write m for the miss price, ρ for the nominal sample rate and e for
exp(maxClockLogRate). The value increment lies between zero and

    A(x) = 0                                if x ≤ h
    A(x) = m + m × e × ρ × (x − h)         otherwise.

The extra m covers rounding the number of output slots. The estimate
applies to an arbitrary subset of rejections in this interval.
Skipped source frames and changes of speed remain in the cost.

Let L = maxLat and d = descentBudget. If h ≥ L both prices are zero.
Otherwise use

    p = max(m / (h + d), A(L) / (L + d))
    b = max(p × d, m − p × h).

When h + d = 0 use p = m × e × ρ. Then A(x) ≤ p × x + b for every
−d ≤ x ≤ L. `least_fee` proves that no affine upper estimate over
this range can have a smaller intercept. This is a property of the
interval price alone.

`quote_sum_le` telescopes the **signed** delay changes. The initial
allowance p × L is paid once per speaker. Opening does not count as a
revision. Under the full prior, `exposureRate_le` bounds the recurring
price per speaker and physical second by

    B = b × e × min(ρ / levelSwitchCooldown, triggerRate).

The same B bounds twice the accumulated absolute error rate of
estimating each increment by A(x)/2 (`error_rate`). `prediction_mse`
separates the midpoint's squared error into conditional variation and
excess error relative to the conditional mean given A(x). At a fixed
physical horizon the target uses each speaker's random sample count.
`expected_credit` recovers the expected released value from those
conditional means for every finite event prefix. This defines an
estimation target. The running controller has no access to those means.

`service_mem` puts the actual service rate between the residual after
the releases and that residual plus B. `excess_le` takes the smaller
of this upper bound and the existing reservation bound in
the Bellman comparison. On the savings side, `savings_mem` refunds
the same value to the joint playback account. If the refunded margin
is G, the actual sustained margin lies in [max(0, G − B), G].
Proving G > B remains open. A finite replay can exceed the recurring
allowance because it includes the initial charge and a particular
realization of the revision count.

#### How much can delay rise across adjacent plays?

Let G be the timing tolerance `lqrGateFrac × syncErrGate`, ρ the
sample rate, u the speed bound and s the maximum absolute skew
used to clamp the clock estimate. At two adjacent plays **in the same
callback**, the selected delay can increase by at most

    b = 2G + (s/(1−s) + u)/ρ.

[`adjacent_play_le_bridgeLimit`](../lean/Unisono/Bellman/Positions.lean)
uses the actual position search. Each endpoint has G of slack. The
estimated clock advances at most 1/(1−s) slots while playback advances
at least 1−u source frames. A bigger jump precludes this pair of plays.
The receiver might already be silent, skip the transition or use a
new estimate at the next callback. This limit concerns feasible motion.

#### Comparing the menu with the command issued

[`Timer.Refill.prices_order`](../lean/Unisono/Bellman/Refill.lean)
compares the actual menu winner with the unrestricted grid proposal
offered at the largest cap. Let S ≥ 0 be the difference between their
menu prices, alternative minus winner. For each offer let F be the
price on its raw levels after restoring the full jump threshold and
A the same price after applying the descent limiter. For any quantity
X write ΔX for winner minus alternative, per speaker-second.
`pricedGain_eq` gives the identity

    timerGain = Δ(A − F) + Δ(F − menu price) − S.

The two adjustments can have opposite signs. If their sum is
nonpositive, `no_cap_opportunity` rules out a positive predicted gain.
`nonrise_control` specializes the charge when no raw level increases.
With gradual descent, only the positive limiter effect remains. With
abrupt descent, the limiter does nothing and the charge is at most
c.missed × ρ × u. This is the speed guard restored in the comparison
even on a hold that paid no fee in the search.
`between_le_caps` bounds the actual between-handover loss using the
positive part of that sum clipped to the nominal silence price.
`capBudget_bounds` normalizes the accumulated charge by the possible
number of commitments. `excess_le_caps` keeps the receiver costs, other
decisions and the conditional continuation discrepancy. A zero forecast
gap gives no guarantee that the continuation discrepancy is small.

For the timer comparison take y, i and a from the refill calculation.
Allow the same fraction of pace credit between zero and one for both
commands. The extreme signed gains of switching are

    lo = y + min(0, a−i)
    hi = y + max(0, a−i).

[`timerRegrets_spec`](../lean/Unisono/Bellman/Refill.lean) proves both
extrema are attained in this forecast calculation. The worst regrets
are K = max(0,hi) for keeping the command and S = max(0,−lo) for
switching. The smaller of these is the best deterministic choice
among the two. Ties keep the command. The live command's excess
worst regret is g = max(0,K−S).

The Bellman comparison uses only min(f,g) of this excess.
`keepGap_observable` proves the sender can compute g from its two
retained states. Since |a−i| ≤ C, `explained_bounds` gives

    0 ≤ f − min(f,g) ≤ C/2

at commitments and zero elsewhere. With the same exposure α/N as above,
`choicePrice_le` bounds the total expected contribution by the original
forecast term. `residual_le_keepGap` and `excess_le_keepGap` carry the
transfer allowance α C/2 outside both long-run limits. The posterior
continuation error still uses f. The two extremes do not bound the true
return of the proposal when it changes future playback.

#### What future receipts reveal about the decision

At a committed timer the two deadlines are tested on the same subsequent
packets and audio requests on the issued path. A capture block must arrive
directly or through coded repair by the packet deadline. It must also be
in the receiver's cache before a request with a fresh clock estimate,
a valid timestamp fence, a capture reference and at least one remaining
output slot. The request deadline spends the one output block reserved
by the packet test. The order of events at equal times matters.

[`Timer.Receipts.available_iff`](../lean/Unisono/Bellman/RunEstimate.lean)
justifies starting the search at first receipt. `available_of_play` proves
that using any frame of a block in a resampling window implies eligibility
when both deadlines hold. The converse can fail. Playback still depends
on position, speed, the rest of the window and earlier actions.

`scan_eq` prices each unavailable block once. The net price m(i) at bin
i is the cost of a second of missed output at the nominal sample rate
(`M = c.missed × dep.rate`) times the bin's timing credit factor.
`gain_split` and `signal_split` start with the gain when every block is
unavailable. For issued bin i and proposed bin j, add m(j) for each newly
available block, subtract m(i) for each lost block and add m(j) − m(i)
for each shared block, averaging over the round and speakers. With a
longer deadline there are no losses and the shared change is nonpositive
(`longer_deadline`). This monotonicity holds on the original trajectory.

`corrected_gain` identifies the change d from the sender's first-round
forecast as the average difference of its two bin errors. Identical
bins cancel. On a rejected cold probe, let x be the bin's net miss
price and u = x (1 − q₀) the value of ordinary delivery, set to zero if
the round-trip floor precludes recovery. Let y be the net value of
blocks that actually have eligible requests, averaged over a nonempty
round. [`blocked_correction`](../lean/Unisono/Bellman/RunEstimate.lean)
identifies the exact error u/2 − y. Since 0 ≤ y ≤ x, its absolute
value is at most x − u/2 (`blocked_correction_le`).

For the issued bin minus the proposed bin, write D for the difference
in u and Z for the difference in y. `blocked_revision` proves that D/2
minimizes worst absolute error at 0 and D. The actual contribution
before averaging across speakers is D/2 − Z. Its magnitude is bounded by
|D|/2 plus the distance of Z from the interval between 0 and D. This
last term keeps errors in the delivery forecast and partial recovery
visible even when the two forecast endpoints agree.

Only the replay sees future evidence. `response` is the conditional mean
of the clipped signal given the sender's retained states at commitment.
`prediction_mse` splits squared error into the uncertainty left in that
information and the distance of the implemented estimate from this mean.
For the sender's frozen review gain x, `review_margin` identifies the
integrand on the right of `sign_regret_le_replay` at an active decision.

    min(M, max(0, adverse change − |x|))

The adverse change is −d when x > 0 and d otherwise. Only an error
large enough to reverse the preferred action incurs a charge. This
bounds the sign error in `price_split` for the two-command comparison.

`between_le_receipts` charges this comparison inside `betweenLoss`.
It leaves choices outside this menu, the receiver's own settlement
and the positive error against the full continuations. `budget_le`
bounds the aggregate contribution of the clipped receipt signal by
α times the nominal silence price per speaker.
`excess_le_receipts` carries the remaining terms to the full-prior
long-run comparison. A small error on the delivery signal alone
does not establish a small continuation error.

#### What the sender can rule out

A sender deciding whether to increase a buffer faces an asymmetric risk.
The extra delay can make a late block usable. It cannot make a block
that already met the shorter deadline arrive too late. This statement
applies to the two deadline tests on the same requests. Changing the
command can also change later playback.

Let i be the issued bin, j the proposal and m the net miss price
defined above. Both m and the fraction of unavailable blocks decrease
weakly as the deadline increases. Their product is the service bill.
[`gain_range`](../lean/Unisono/Bellman/RunEstimate.lean) bounds the
difference of the two bills separately for every speaker.

| Change | Least difference | Greatest difference |
| --- | ---: | ---: |
| Longer deadline, i < j | 0 | m(i) |
| Unchanged bin | 0 | 0 |
| Shorter deadline, j < i | −m(j) | 0 |

Average across speakers and restore the fixed costs, including motion.
The sender computes each endpoint with [one synthetic block](../lean/Unisono/Bellman/Kernel.lean).
Declare it unavailable below the issued bin for the lower bound and
below the proposed bin for the upper bound. These are extremes over
nested deadline tests. They need not occur in the prior.

Write [l,u] for the resulting interval after the chosen review and
clipping. Its width is at most M, the nominal miss price per speaker
per second. The sender knows both limits before the next round.
`signal_range` puts the actual replay gain Y inside the interval.
`response_range` puts its conditional mean Q there almost surely.
These statements hold for every window length, even if the evaluator
has yet to observe the entire round.

Keeping the command can lose at most a = max(0,u). Switching can lose
at most b = max(0,−l). The smaller worst regret is min(a,b), at most
half the interval width. `sign_regret_range` bounds the error in
`price_split` by that amount plus the extra worst regret of following
the forecast sign. At exposure α across a horizon, `sign_regret_sum`
bounds the first part by αM/2 and retains the second at the decisions
that incurred it. `keep_sum` gives the corresponding bound for always
keeping the issued command. Worst regret can greatly exceed expected
loss. The controller does not switch buffers on this test.

The replay can exploit information absent at commitment. Write x⁺
for max(0,x). On an interval crossing zero, the straight line through
(l,0) and (u,u) bounds x⁺ from above. Its slope is observable, so
replacing Y by Q preserves the expected height of the line. Its largest
distance from x⁺ is −lu/(u−l). On an interval of one sign x⁺ is
already linear. This yields the bounds in `hindsight_le`.

    0 ≤ E[Y⁺] − E[Q⁺] ≤ E[min(a,b,(u−l)/4)]

Across any number of reviews, `budget_le_projected` limits the extra
price of using replay instead of the conditional mean to αM/4.
The sender's own forecast error is separate. `between_le_sender` also allows charging the observable
a before any replay. `budget_le_sender` and `senderBudget_le` place
this payment between the replay price and αM. `excess_le_sender`
carries it to the full-prior long-run comparison. The cost of actual
continuations outside the receipt calculation remains open.

For example, run `--proof-prior --profile Live --seed 0 --runs 1
--history 0 --warm 0 --seconds 24 --drain 3 --price-epoch 1`.
The proposal at 10.011 s raises both delays from 168.2 to 231.2 ms.
On the original requests it adds no eligible blocks. The review
forecast is −574.65 per speaker-second and the replay gives −731.75.
In the paired playback the larger buffer costs an additional 170.77
per speaker-second over the full 24 seconds, including 103.02 extra
silent output slots per speaker-second. The skipped count is unchanged.

To see the limits on the same decision, replace `--price-epoch 1`
with `--windows --trace-levels`. The interval [−731.75, 46930.44]
allows a large benefit if many blocks become usable in the extra
63 ms. Choosing by worst regret would pay to build that buffer.
This single simulated draw illustrates why the probability of
recovering those blocks matters.

The reverse error also occurs. In the LipSync replay on seed 2,
the decision at 30.054 s compares 72.2 with 80 ms. The longer delay
adds no eligible blocks on the original requests. Even
`callbackCeiling` is negative (−24.65 per speaker-second of the
decision round). Changing that command and resuming normal control
saves 31.93 silent slots per speaker-second and lowers the total cost
by 31.53 per speaker-second of the 22-second window. Reproduce this
case with `--proof-prior --profile LipSync --seed 2 --runs 1 --history 0
--warm 30 --seconds 22 --drain 3 --price-epoch 3`. The ceiling applies
to the two-command review. The full cost of changing playback must
still enter the continuation comparison.

The earlier command on the same seed shows why the time horizon
matters. At 20.048 s the proposal raises both delays from 72.2 to
96.8 ms. With `--warm 20 --price-epoch 2`, the paired gain per
speaker-second is −72.91 at `--seconds 10` and +12.81 at
`--seconds 32`. The two runs agree on the decision, its forecast
and its request replay. A correct sign over the first round can
still leave a large error in the continuation.

To check both signs, we used `--history 0 --warm 40 --seconds 12
--drain 3 --windows --trace-levels` with the proof prior. We used
HiFi seeds 0, 29, 47 and 57, LipSync, Monitor, Stage and Video seeds
0 through 7, and HiFi seeds 0 through 31 with `--net-tilt 3`.
For every resolved review with a nonzero endpoint at printed precision,
we changed only that timer command with `--price-epoch N`. Scoring
started at 10 × N seconds and ended at 52 seconds, with unchanged seeds,
history, tilt and drain.

| Test | Decisions | Issued command cheaper | Forecast sign correct | Request replay sign correct |
| --- | ---: | ---: | ---: | ---: |
| Ordinary draws | 11 | 5 | 5 | 9 |
| High-delay draws | 23 | 22 | 22 | 22 |

The last column uses future information. The forecast sign need not
agree with the command the controller issued. These are overlapping
windows and selected decisions, including several from one LipSync
draw. The counts do not estimate a population error rate.

#### How much of the forecast error can the sender avoid?

Fix the issued command i, the proposed command j and the sender's
valuation of later rounds. A block is eligible if it meets the receipt
deadline and has a qualifying receiver request on the original path.
For each speaker let f(i) and f(j) be the fractions of eligible blocks at
the two deadlines. Write m for that speaker's net miss price at each bin.

    S(f) = average over speakers of [m(j) f(j) − m(i) f(i)]

[`Round.net_eq`](../lean/Unisono/Bellman/RoundService.lean) recovers
the price of added, lost and shared blocks from these two counts.
`forecast_eq` gives the same formula for the implemented timer's implied
fractions for a nonempty round. `mean_eq` gives it for the conditional
mean of net service, using each block's probability of eligibility given
the sender's memory. Correlations across speakers and blocks are allowed.
The probabilities must include the receiver's cache and request checks.

If l < 0 < u, the **unclipped** endpoints straddle zero and differ by
at most M. Both therefore lie inside [−M,M]. Throughout that interval
the gain is affine in S. If A is the frozen review with no eligible
blocks, the realized gain is Y = A + S(f). Conditioning gives Q = A +
E[S(f) | sender memory]. Outside this case the endpoints already
identify a choice with zero regret. This is why the conditional mean
suffices despite clipping. `best_rank` optimizes this frozen comparison
over all decisions based on that memory. `forecast_rank` recovers the
timer's frozen score exactly when both signs are possible. When the
endpoints settle the decision, `guarded_regret` shows that following
them can only lower or preserve the regret, both on the replay and
against Q. This is a property of the review calculation. The live
controller still decides using its original rule.

Let R(h,z) charge the magnitude of the gain at net service z if the
ranking from forecast h chose the worse command, and zero otherwise.
Write q for the conditional mean of net service. For every observable h,
`regret_split` proves

    E[R(h,S)] = E[R(h,q)] + E[R(q,S)].

The native `serviceRegret` measures the integrand on the left. The first
term on the right is the avoidable estimation cost. The last is the value
of seeing the future even with the best sender forecast. One replay cannot
identify either expectation on the right. For the timer's own forecast,
`estimation_bound` bounds the avoidable cost by the positive part of
the absolute signed price correction less the absolute review margin.
It adds the signed changes across speakers before taking the magnitude.

`between_le_service` replaces the receipt opportunity in `betweenLoss`
with the signed expected gain of taking the proposed command on a positive
rank plus the avoidable estimation cost. `budget_split` removes exactly
the value of seeing future receipts from the previous replay charge.
The continuation remainder stays the same. `budget_bounds` bounds the
retained charge by αM and the removed charge by αM/4 at every horizon.
`excess_le_service` carries the retained charge into the full-prior
comparison. These are coarse bounds. Learning the conditional fractions
and controlling the discrepancy with actual future playback remain open.

For example, run `--proof-prior --profile LipSync --seed 2 --runs 1
--history 0 --warm 40 --seconds 12 --drain 3 --windows --trace-levels`.
Two reviews go wrong in opposite directions. Values are weighted cost
per speaker-second on the original requests, rounded to two decimals.

| Time (s) | Empty review A | Forecast net | Eligible net | Forecast rank | Replay gain Y | Replay regret |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 10.042 | −87.86 | 116.18 | −80.29 | 28.33 | −168.15 | 168.15 |
| 40.060 | −39.94 | −0.18 | 94.79 | −40.12 | 54.86 | 54.86 |

The first review overvalues the proposal. The later one overlooks a
gain. Even a correct ranking here would leave the subsequent changes
in playback outside the calculation.

Keeping those flags and sweeping seeds 0 through 7 for each of the
eight profiles gave 320 timer decisions. In 79 the two commands tested
different deadlines. Both signs were possible in all 79. Of those, 61
rounds resolved and 7 reversed the frozen review ranking. The
[earlier count of eight](#why-one-packet-does-not-settle-the-buffer-choice)
also includes one reversal confined to the immediate comparison.
Four reversed both rankings and three reversed only the frozen review.
Counts of frozen reversals among resolved changes were Unit 1/21, HiFi 0/8,
Live 1/11, LipSync 2/4, Monitor 2/5, Video 0/1 and Smooth 1/11.
Stage had no changed deadlines. The 18 unresolved rounds are unscored.
These counts describe a finite replay with shared seeds. They estimate
neither the missed-sample rate nor the avoidable part of the regret.

#### Holding a delay between two grid points

A gradual descent can put a delay inside a delivery bin. Charging that
delay as the lower endpoint can give a later refill credit for the
entire bin, even when the shorter delay would already play much of it.
The [sender](../lean/Unisono/Solutions/Adaptive/UnifiedAlgKernel.lean)
checks the proposed schedule a second time if any delay would rise
from inside a bin. Treating each step as a new terminal target could
veto a gradual descent already underway.
All speakers keep their old schedule or take the new one together.
The sender still processes the reports on a hold.

The two endpoint miss fractions are priced using the coverage credit
at the actual delay. Spread uses the continuous group mean. The
latency and tracking difference and the estimated cost of the movement
are common to both endpoints. The transition estimate can be wrong
about the receiver's response, including its change of speed. The
Bellman comparison retains the actual roughness charge.

Let [l, h] be the resulting forecast range for the saving from changing
the schedule. Holding costs at most max(0, h) in regret and switching
costs at most max(0, −l). The sender switches only if the latter is
smaller. In [Timer.Revision](../lean/Unisono/Bellman/Revision.lean),
`endpoint` and `minimax` prove the two-action result for that interval.
`cell_width`, `width` and `worst_le_half` bound the smaller regret by
half the sum of the changed speakers' price widths across both commands.
An exact grid deadline has zero width. A speaker with an unchanged
delay contributes zero even inside a bin. A true gain outside the
interval can add its distance to the interval (`regret_le`).
The interval itself is a forecast with no coverage probability asserted.

`unique` locates the completed report round between handovers using the
capture counter. Looking only for a new switch frame would miss every
rejection. `implemented` proves the resulting levels, previous levels,
switch frame and evidence update from the live sender step.
`live_regret` compares that schedule against either action on the
forecast interval. `allowance_le_width` applies the half-width bound
with a zero charge when there is no review.
`between_eq` isolates this choice inside `betweenLoss`. A competing policy
can keep the same effective action or send the opposite schedule on
the gated sync packets at a review. It must be admissible on every
input. Later choices are reoptimized.

##### Acquiring the proposed delay

The sender takes the advertised delay, estimated lag ℓ and last
continuous pace deviation v from the round being closed. The retained
history still supplies the delivery estimates. The receiver estimates
the time of the next output block minus the capture time of the next
due position (last played position plus 1 − u). It uses the capture
header and an estimate of the clock offset, then clips the reported
lag to [0, maxLat + lqrClampDur]. The offline comparison uses the
unclipped physical lag. A silent slot advances
the output timeline while the playhead stays still. A large lag can
coexist with missing packets. It says nothing about whether the
receiver holds the required frames.

Let T denote the review period, u the speed limit, ρ the roughness
weight and M the miss weight times the nominal sample rate. For a
terminal delay y, put z = y − ℓ. Approximate the motion over T by
linear changes of pace from v to a at the midpoint and back to zero.
The integrated gain in buffered seconds is −T(v + 2a)/4. Charge the
remaining movement once at the miss price and integrate the square
of the rate of change of pace. The price per second is

    Q(z,v,a) = (M/T) |z + T(v + 2a)/4| + (2ρ/T²) ((a − v)² + a²).

The midpoint matching z exactly is −v/2 − 2z/T. For positive ρ, project
this midpoint onto the interval centered at v/2 with radius MT²/(16ρ).
For zero ρ skip this projection. In both cases project onto [−u,u].
For the resulting a*, [`stock_min`](../lean/Unisono/Bellman/Revision.lean)
proves Q(z,v,a*) + (4ρ/T²)(a − a*)² ≤ Q(z,v,a) for every feasible a.
The receiver still follows its discrete feedback and availability
tests. This minimization prices a planned motion only.

Let V(y,ℓ,v) denote the minimized price. Compare y with the held
delay x using D(ℓ,v) = V(y,ℓ,v) − V(x,ℓ,v). The receiver can take
more than one round to reach y. Preserve the existing transition,
speed and retention forecast P and correct only for the starting state.

    price = P + ∑ moving speakers [D(ℓ,v) − D(x,0)].

`stock_sum`, `reference_sum` and `motion_eq` verify this expression.
If a report for a moving speaker is missing or refers to another
advertised delay, the sender uses P alone. The total price may
decrease if the receiver has already acquired part of the needed
delay. The five actual stream objectives are unchanged.

For each moving speaker, compare the report (ℓ,v) with the lag and
pace (k,w) at the review. The latter uses the same playhead definition,
the actual receiver memory and the physical output and capture
timelines. It is available to the analysis alone. `marginal_bounds`
bounds the absolute error in the price difference by

    2 min( (M/T) |y − x|,
           (M/T) (|ℓ − k| + T |v − w|/4)
           + (2ρ/T²) (2u + |v| + |w|) |v − w| ).

The first expression compares the two targets at a fixed state.
The second uses the same feasible motion at two states and then
minimizes. Either comparison can be the smaller. Both use the observed
state and the issued proposal on the same path.

Repricing shifts both forecast endpoints by δ, the reported fee minus
the current fee. P and the steady reference cancel (`repricing_eq`).
Keep the original decision. Let a be its worst regret
on this shifted interval, per speaker and scaled by the allocated
exposure. Off a review a is zero. On a fallback the shift is zero and
the fallback error remains in the residual.

For one pair of continuations, let d be the alternative's saving in
clipped stream cost. Let I be the information in the sender's two
retained states, z = E[d | I] and q = E[a | I]. These are mathematical
conditional means. The sender has no access to future playback or to
the current hidden receiver state. Using x₊ = max(0, x), the comparison
charges

    bill = (E[(z − q)₊] − E[(−z)₊])₊.

`bill_le_unprojected` proves that this cannot cost more than using a
directly in place of q. Unobserved variations can cancel before the
positive part. `reviewRisk_eq` preserves E[q] = E[a]. For a bound that
can use paired trajectories, `bill_le_replay` gives bill ≤ E[(d − a)₊].
The two continuations and the actual receiver state must come from
the same world. `pair_bounds` places the positive difference of the
expected costs between bill and bill + E[a]. `between_bounds` preserves
both outside terms of the Bellman comparison. `horizon` and
`excess_le_revision` carry the resulting price to the full-prior
comparison with every admissible competitor.

##### How much can the delivery bins cost?

Put M = miss weight × nominal sample rate. At a deadline between two
grid points, let n count the reported blocks in the retained window,
including unrecovered blocks. Let k be the effective model count
from `forecastBlocks` (at least one) and
Δ the reduction in the empirical miss count from the lower grid point
to the upper one. The sender prices the deadline at a share v of M
after allowing for saved latency and late tracking cost on missed
slots. The width contributed by this deadline is at most

    M × v × (Δ + k) / (n + k).

The same reports price both endpoints. Blocks missing both deadlines
cancel. Both model contributions lie in [0, k/(n+k)], so their
difference costs at most one model share. `report_change` and
`report_width` prove this with the actual renewal adjustment, including
when the report history is empty. A grid point contributes zero width.
`risk_le_reports` uses the full-prior expectation of this bound for
the old and new deadlines of each changed speaker.

When a delay rises from between grid points, the continuous descent
limit cannot produce the increase. The proposed delay for at least
one speaker must therefore land on the grid (`rise_on_grid`).
At most 2R − 1 endpoints among R speakers can
contribute width. For R ≥ 1, `review_sum` and `worst_per_speaker`
bound half the width per speaker by M × (1 − 1/(2R)). With no
speakers the review never fires. Write r = max(1, R).

Let m = (l + h)/2 and w = (h − l)/2 in group cost per second.
The sender changes the schedule exactly when m > 0. Repricing replaces
m by m + δ while preserving w. For the original action let A be its
worst regret after repricing. `crossing_eq` and `crossing_bounds` give

    (A − w)₊ = 0          if the two choices agree
             = |m + δ|    otherwise
             ≤ (ε − |m|)₊ whenever |δ| ≤ ε.

At a corrected tie, holding and switching have equal worst regret.
An unchanged choice can have a worse price, but still fits inside
the original half-width. `reversal_eq` uses the sum of the individual
price errors with their signs before taking the positive part.

Each completed round consumes at least one round duration of capture,
including when the command stays put. Divide total exposure α by the
maximum number of rounds. At every horizon `risk_uniform` bounds the
sum of expected forecast regrets by α M × (1 − 1/(2r)).
`review_reversals` allows that same budget for the half-widths and
adds only the expected scaled overruns (A − w)₊ per speaker.
`excess_le_reversals` keeps these overruns in the same horizon
limit as the remaining costs. `reversalRisk_le` bounds them by
the positive increases in regret after repricing. `feedbackRisk_le`
integrates the marginal error on the actual reviews, and
`feedback_uniform` bounds this contribution by α M × 2 maxLat / T.
Neither calculation conditions the prior on a review or assumes that
its state is independent of delivery.
`reviewRisk` uses E[a] directly, retaining any reduction in regret.

The separate uniform limits can charge one speaker for two uncertain
deadlines and a move across the full latency range at once. The
implemented proposal rules out this combination. Write X = maxLat
and d = min(X, drainStep). For each speaker there are two cases.

* A destination on the grid has at most one uncertain endpoint.
  Its contribution to half the width plus the absolute price error
  is at most M A, where A = 1/2 + 2X/T.
* A destination between grid points must be a gradual decrease.
  Both endpoints may be uncertain, but the change is at most d.
  Its contribution is at most M B, where B = 1 + 2d/T.

At least one speaker takes the first case. `combined_width` sums these
prices for the proposed schedule even if the sender rejects it.
`reassessed_limit` bounds the regret of the actual decision after
repricing, including the fallback case where the price stays fixed.
`review_uniform` and `excess_le_review_limit` carry it
through the full prior and the horizon limit.

    C = (A + (r − 1) max(A,B)) / r
    excess cost ≤ limsup of remaining costs + α M C.

[`combinedFactor`](../lean/Unisono/Bellman/PlaybackKernel.lean)
computes C in both the proof and evaluator. `combinedFactor_bounds`
proves 0 ≤ C ≤ 1 − 1/(2r) + 2X/T. With the example two speakers,
X = 2 s and T = 10 s, the separate coefficient is 1.15. Run
`unified-eval --proof-prior --limits-only` and read the
`review limits` lines. The combined coefficient is 0.950258199 on
HiFi, 0.950412393 on Video and 0.950416667 on the other six profiles.
At 48 kHz and unit miss price this reduces the allowance from 55,200
to 45,612–45,620 per speaker-second per unit of exposure. This is
still a coarse bound on the review alone.

The remaining costs change with α. Setting α to zero restores the
entire posterior comparison there. The residual still includes
differences between the motion model and actual coverage, roughness,
synchronization, latency and tracking, together with the value of
later actions. The estimate does not establish positive savings over
silence or a small total gap.

##### What does receiver feedback change?

Run the same historical prior on seeds 0 through 7 for each of Unit,
HiFi, Live, LipSync, Monitor, Video, Smooth and Stage. These are eight
world draws scored under eight weight profiles. For example,

```sh
lean/.lake/build/bin/unified-eval --prior lean/fixtures/historical-prior.json \
  --profile HiFi --seed 0 --runs 1 --warm 40 --history 0 --seconds 12 \
  --drain 3 --trace-levels
```

An earlier experiment extended the review to any move for which a
changed delay landed on the grid and all moving speakers had matching
reports. It charged the full one-round acquisition price plus retention
in those cases. Compared with the sender at `a031c9e`, six
scores worsened and 58 stayed the same. This changed both the review
trigger and the price. The counts cannot isolate their effects.

On Unit seed 7 this rule kept both delays at 64.8 ms. The first
proposed move cost 2,339.04 per second from the reports and 2,340.50
from the actual receiver states. The previous motion forecast charged
80.13. Correcting the state alone would still have blocked the move.
The speakers lost 776 and 643 outputs to unavailable audio in the
scored window, up from zero. On Unit seed 2 the loss also increased
when scoring all 52 seconds including startup, from 268.89 to 282.92
per speaker-second. This is why the current review preserves the
original transition horizon and uses only the difference D(ℓ,v) − D(x,0).

With that correction the playback summaries matched the previous
controller on all 64 runs. Adding `--windows` enables the physical
deadline scans and can raise the diagnostic `serviceReserve`. This
lower bound is separate from the actual number of misses.
There were 16 reviews on 15 runs, including
warmup. All 16 received matching reports. The sender held five times.
The largest absolute lag error was 2.420 ms and the largest absolute
pace error was 0.000829. On every review the state discrepancy bound
was smaller than the bound using only the move size.

Repricing the move with the current receiver states would have changed
three decisions. On Live seed 1 the group forecast ranged from −58.20
to +73.14 per second. The sender accepted. Repricing reduced both
endpoints by 13.04, moving the midpoint from +7.47 to −5.57.
The other two reversals were on Live and Smooth seed 3. These are
changes in the forecast decision. Actual costs of the unchosen holds
remain unknown.

##### When could extra delay help?

On HiFi seed 0 the only fractional rise review came at 50.035 s.
The shortage was already underway by then. To test earlier choices,
change just one issued command in each replay, then let all subsequent
decisions use the resulting state. Run the following with N from 1 to 4.

```sh
lean/.lake/build/bin/unified-eval --prior lean/fixtures/historical-prior.json \
  --profile HiFi --seed 0 --runs 1 --warm 0 --history 0 --seconds 52 \
  --drain 3 --trace-levels --price-higher "$N" 72
```

Index 72 (1,036.8 ms) was selected with hindsight from the
[earlier deadline analysis](#when-does-the-forecast-rule-out-every-increase).
The extra search is a diagnostic. Its forecast prices one review
period. Realized savings use the whole 52 seconds including startup.
Both columns are in cost per speaker-second, with positive values
favoring the increase. Compare the signs because the magnitudes
refer to different windows. Misses include skipped frames
and silent outputs across the two speakers.

| Review | Time (s) | Issued delay (ms) | Forecast saving | Misses | Realized saving |
|---|---:|---:|---:|---:|---:|
| Unchanged | | | | 146,739 | 0 |
| 1 | 10.011 | 922.218 | −561.73 | 133,499 | 109.19 |
| 2 | 20.017 | 919.636 | −574.86 | 132,900 | 118.96 |
| 3 | 30.023 | 917.054 | −587.98 | 132,649 | 125.32 |
| 4 | 40.029 | 914.472 | −601.36 | 133,224 | 124.30 |

At 40 s the [physical scan](unified-world-audit.md#what-service-does-the-prior-imply)
required over 1,581.9 ms and 989.6 ms of starting inventory respectively
to avoid additional misses. An announced delay need not equal the
inventory held at the time. Changing the command at review 4 saved
13,515 misses, with RMS separation on jointly played frames rising
from 0.349 to 0.356 ms.

Repeat review 4 with the same index on seeds 1–16. On six draws the
issued command was already higher, so the diagnostic made no change.
On the other ten it increased loss every time, by 187.81 to 916.00
per speaker-second. The receiver rejected **736,774 additional outputs
on timing** across those ten runs while avoiding only 1,878 misses
from unavailable audio. Skips and late callbacks were unchanged.
On seed 7 alone the command went from 64.8 to 1,036.8 ms. It avoided
1,419 unavailable outputs but added 92,814 timing rejections. A
receiver has to build the delay by slowing or waiting. The extra
delay can itself cause a long silence.

This comparison tests one command selected on seed 0, with different
starting delays across draws. It gives no estimate of the best
causal action. A useful forecast must value the **misses avoided
after paying to build the buffer**, given what the sender can
observe at the time.

The opposite problem appears on seed 3. With no delivery reports the
initial proposal set both delays to 1,479.2 ms. At the next decision
the sender had 1,981 and 1,882 reports. Its new proposal before
limiting the descent was 793.8 ms. The issued command was 1,476.618 ms.
At the HiFi descent limit of 2.582 ms per 10 s round it would take
at least 266 rounds to move from the opening delay to 793.8 ms.
This restriction comes from the controller. It illustrates how a
poor opening estimate could persist long after better evidence arrives.
The opening occurs only once, so a long transient alone does not
establish a long-run loss.

##### Overlap between delivery and refill

The implemented receiver can reject a slot because its audio is
unavailable, because it falls in the guard gap during a buffer
increase, or both. The union counts that slot once. If five of eight
slots lack audio and four fall in the guard gap, at least one slot
overlaps. The union contains between five and eight slots.

For K output slots, let B and D count these two events. Suppose b is
a forecast of B in slots and f is the forecast fraction in the guard
gap. The interval for the union given the predicted counts is
[max(b, K f), min(K, b + K f)]. `receiver_refill` substitutes the
midpoint for the realized union inside `receiverLossAt`. The absolute
error in slots is at most

    |B − b| + |D − K f| + min(b, K − b, K f, K − K f) / 2.

Only the last term is uncertainty about overlap. It is at most K/4,
and vanishes if either event is certain or impossible. Multiply by
the miss weight to convert to cost. Other rejections and source skips
keep their realized prices. `serviceExcessRate_refill` carries both
sides through speaker averaging, the full prior and the long-run
limit. The two prediction errors remain open. This measures service
on the issued trajectory. An alternative command can also change
future requests and which positions are playable.

**Rejected change to the sender.** A native Lean trial compared every
proposed increase with holding. It used the discounted rise from
`transitionPrice` divided by the round duration, limited to [0, 1],
as f. It credited the possible overlap in the net miss price at the
longer delay and kept the speed reserve and cost of carrying the
delay. This combined two changes, widening the review trigger and
changing the price. The results do not isolate their individual effects.

The trial used the [same 64 warmed replays](#did-the-closer-weight-improve-playback)
as `5d9f890`, eight profiles on eight shared histories. It increased
loss in four runs and improved none. The other 60 matched to six
decimals. The table shows cost per speaker-second with each profile's
own weights.

| Profile and seed | Retained | Trial | Largest change in cost |
|---|---:|---:|---|
| Unit 7 | 0.103 | 59.190 | Misses +59.125 |
| Live 6 | 417.427 | 440.731 | Latency +23.054 |
| Smooth 6 | 417.867 | 440.815 | Latency +22.899 |
| LipSync 0 | 10,676.663 | 10,677.490 | Tracking +0.864 |

On Unit 7 the trial held 64.8 ms through the 40 s review. The
forecast interval favored holding throughout. The trial lost 776
slots at one speaker and 643 at the other, all to missing audio.
The retained controller lost none. The other three changes left
miss counts unchanged. Eight cold starts and the HiFi stress replay
also had unchanged playback reports.

The retained rule reviewed 16 proposals at report timers and held
five. Its largest forecast regret was 51.42 per speaker-second on
HiFi seed 0 at 50.035468 s. The [earlier choice before the long
shortage](#what-happened-before-the-longest-hifi-gap) offered no rise
for this rule to review. Neither a tighter interval nor a better
choice within it can recover an option the sender never considered.
These are finite Float observations. The current full-prior
[cost bounds](#which-probes-cover-playback) still exceed silence.

##### Eight profiles on the same eight draws

Use the command below with each profile and seeds 0–7. These 64
replays share eight stochastic histories. The sender reconsidered 17
proposals and held six times on five replays. Against commit
`348af9a`, the number of silent slots and extra skips stayed unchanged
on every replay. Weighted loss declined on three and stayed unchanged
to six decimals on 61. The eight cold starts on seed 0, run with
`--warm 0`, had no such reviews.

| Profile and seed | Loss before | Loss after | RMS separation before (ms) | RMS separation after (ms) |
|---|---:|---:|---:|---:|
| Live 6 | 441.050 | 417.412 | 1.242 | 1.208 |
| Smooth 6 | 441.170 | 417.789 | 1.254 | 1.239 |
| LipSync 0 | 10,677.563 | 10,676.723 | 0.442 | 0.457 |

Pooling the warm output counts gives 1,919,158 silent slots out of
73,727,736 (2.603%), plus 32,941 extra skips. In 1,896,143 of the
silent slots the candidate positions lacked audio. This can reflect
late capture, insufficient buffering or delayed delivery. The local
`SlotChoice` check found a zero-miss play at 849 silent slots with
the state held fixed. These checks say little about a controller that
starts building its buffer earlier. They are diagnostics of the sampled
histories, with no independence assumption or population guarantee.

##### What changed on HiFi seed 47

Run the native simulator from the repository root.

```sh
lean/.lake/build/bin/unified-eval --proof-prior --profile HiFi --seed 47 \
  --runs 1 --warm 40 --history 0 --seconds 12 --drain 3 --windows --trace-levels
```

At 40.044900 seconds the sender considered raising both delays from
492.254 to 500 ms. The previous deadline search used the
480.2 ms delivery estimate for the existing 492.254 ms delay. The new comparison gave group savings
between −75.98 and +10.86 per second. The worst regret of holding
was 10.86, against 75.98 for refilling. The sender held the delay
at both reviews in the scoring window.

| Measurement | Before the review rule (`348af9a`) | With the rule |
|---|---:|---:|
| Silent samples across both speakers | 248 | 0 |
| Extra skipped frames | 0 | 0 |
| RMS separation (ms) | 0.084 | 0.192 |
| Mean played latency (ms) | 498.798 | 492.288 |
| Weighted synchronization | 0.089 | 0.459 |
| Weighted latency | 4.988 | 4.923 |
| Weighted tracking | 22.176 | 21.567 |
| Weighted roughness | 0.001 | 0.001 |
| Weighted misses | 10.333 | 0 |
| Total loss per speaker-second | 37.587 | 26.950 |

The weighted rows are per speaker-second, rounded individually.
The change removes a timing rejection with audio already in the
cache. It also increases synchronization error on this draw.

Across HiFi seeds 0–63, the two holds on seed 47 were the only
changes to scored playback. Compared with the
[previous HiFi sweep](#playback-opportunities-on-the-warmed-hifi-draws),
the count of draws with silence fell from 11 to 10. Silent outputs
fell from 84,228 to 83,980 out of 73,727,991 (0.11391% after the
change). The 63 extra skips remain. Seed 0 alone still accounts
for 77,238 silent slots. These 64 draws include the first eight
HiFi runs above. They give no unconditional bound on missed samples.

#### Higher deadlines during a descent

[Timer.Deadlines](../lean/Unisono/Bellman/Higher.lean) compares the
issued schedule with all common grid deadlines strictly above every
issued level. A proposal can be available while the controller is
reducing delay and the earlier test for a small increase to a held
schedule has no room. Index zero keeps the original schedule. `actions` identifies
the modified transmission in `stepHost`. The packet and send decisions
at the timer stay fixed. Later decisions can change.

For a schedule with levels L, [Higher.bill](../lean/Unisono/Bellman/PlaybackKernel.lean)
adds the variance of L times the synchronization weight, weighted mean
latency and squared target tracking charges, the sender's motion price per speaker,
and the mean price of unavailable blocks. The variance uses the
continuous mean. Equal fractional levels therefore have zero spread.
The motion price includes filling the buffer and carrying the extra
delay. Estimates of the true speed changes, missed samples and
timing during that transition can be wrong.

`forecast` takes the service prices from the controller's retained
report table. `replay` uses the fraction of blocks that failed the packet
and callback test at each deadline on the original run. In both cases
subtract the candidate bill from the issued bill. The evaluator's
search uses these signed differences. A pending packet or callback
can leave the comparison unresolved through the end of the replay.
The formal comparison takes an arbitrary block count n and a complete
world trajectory.

Let M be the miss weight times the nominal frame rate. Let Yⱼ be the
replay saving clipped to [−M, M], zero off a timer commitment. Let Qⱼ
be its conditional mean given the two retained sender states. The index
i maximizes the forecast F and j maximizes Q. `best_allowed` proves
that choosing j attains the greatest expected clipped saving among all
choices using the same retained information. It makes no assumption
of independent speakers or independent arrivals. The conditional
means are mathematical quantities. The sender cannot read them.

```text
Qⱼ − Qᵢ = (Qⱼ − Fⱼ) − (Qᵢ − Fᵢ) − (Fᵢ − Fⱼ)
E[max Y] − E[Yᵢ] = E[Qⱼ − Qᵢ] + (E[max Y] − E[Yⱼ])
```

`estimation_eq` retains the signed correction after paying the forecast
margin. `replay_split` proves both terms on the right of the second line
are nonnegative. The second is the value of observing future service
before selecting a deadline. The same deadline search on observed
fractions gives a hindsight comparison only. The printed gains are
unclipped, and the replay cannot evaluate the conditional means.

##### What can a better delay forecast save?

Write Aₖ and Zₖ for the mean charges for unavailable blocks on
schedule k, first forecast and then repriced on the original requests.
Let Pₖ be the change in timing and motion cost from the issued
schedule. `service_credit` bounds the two service savings in

```text
Fₖ = (A₀ − Aₖ) − Pₖ       0 ≤ A₀ − Aₖ ≤ A₀
Gₖ = (Z₀ − Zₖ) − Pₖ       0 ≤ Z₀ − Zₖ ≤ Z₀
Dₖ = Gₖ − Fₖ
```

If the smallest Pₖ among eligible increases exceeds A₀, the forecast
rules them all out. The replay can still favor a longer delay. This
comparison concerns the sender's price of service. Converting the
change to actual playback cost requires following the later controls.

Each eligible increase moves every speaker weakly forward in the
delivery grid. The issued schedule can have different fractional
delays at different speakers. Indices that cannot increase every
delay reproduce that schedule. In this order, both A and Z decrease
weakly. For Z this follows from reuse of the same cached request at
a later deadline and the decreasing per-block price. Therefore for
any two choices the changes in A and Z have the same sign. Their
difference costs at most the larger of the two initial charges.

With i maximizing F, `price_span`, `span_bounds` and `regret_budget`
give the following bounds on each active review and over the full prior.
Here e is the normalized exposure for a horizon, and inactive reviews
contribute zero.

```text
max Y − Yᵢ ≤ max D − min D ≤ max(A₀, Z₀) ≤ M
Σ e (E[Qⱼ − Qᵢ] + E[max Y] − E[Yⱼ])
    ≤ Σ e E[max D − min D] ≤ Σ e E[max(A₀, Z₀)] ≤ αM
```

The first inequality also holds before clipping. The forecast margin
can only reduce the gain from switching to the replay winner. Clipping
cannot increase that gain. The maximum on the right compares **two
speaker means**, without summing separate worst cases for each speaker.
The total replaces the previous 2αM ceiling and holds uniformly in the
horizon, number of speakers and grid size. The observed charge Z₀ and
corrections D require future information.

`correction_sides` gives max D ≤ Z₀ and −min D ≤ A₀. For a bound
on the entire benefit of an omitted increase, `ceiling_bounds` uses
min(M, max F + max D). Only the upward correction is needed. The
forecast and the correction can reach their maxima at different
deadlines, so this can exceed the best clipped replay saving.

##### How does the price enter the Bellman comparison?

For the actual Bellman comparison let V be the optimal continuation
price with this timer decision fixed to the issued command. Each
alternative policy must implement its choice x from retained information
on the entire prior. Its actual five-objective price P includes all
subsequent actions. The unpaid part of V − P after crediting the
positive part of e E[Yₓ] enters `continuation`, where e is the symbolic
exposure. This keeps the error from clipping, future decisions and
changing the original requests. The best expected service credit is
e E[Yⱼ]. `charge_split` removes exactly e (E[max Y] − E[Yⱼ]) from a
hindsight allowance with the same continuation term.

`between_le_higher` substitutes that charge into `betweenLoss` after
the receiver debit. `between_le_ceiling` bounds the causal service
credit by e E[min(M, max F + max D)] on active reviews.
`excess_le_ceiling` carries this term through the infinite-horizon
comparison with every admissible competitor. Its total is at most
αM. The ranking error above and this credit are two views of the same
decision. Adding them would double count. The bound still includes
other messages, actions outside the search and the paired continuation
at optimal policy prices. The end-to-end gap remains open.

##### How much do late receipts change a deadline?

[ReceiptTail](../lean/Unisono/Bellman/ReceiptTail.lean) separates the
part of a deadline decision that depends on packets arriving after a
chosen transit budget τᵣ. The cutoff is the last capture timestamp plus
the fastest possible block interval plus τᵣ. A first receipt at the
cutoff is timely. A repair can be that first receipt. A later request
can still use a timely packet. The cutoff is an analysis parameter.

For candidate j let Aⱼ be its credit for blocks first received after
the cutoff and usable at that deadline. The shortened score Z restores
that cost to both the issued and candidate bills **before** clipping.
Write gⱼ for the original signed difference of the two bills.

```text
Yⱼ = clip(gⱼ,              −M, M)
Zⱼ = clip(gⱼ + A₀ − Aⱼ,    −M, M)
−A₀ ≤ Yⱼ − Zⱼ ≤ D − A₀
```

D is the miss price M times the fraction of speaker-blocks received
late but usable at the largest deadline. Every Aⱼ lies between zero
and D. Subtracting the inequalities for two candidates cancels the
common A₀. Even if the winner changes, the loss on the original score
is at most D (`replay_regret`). No factor for the number of deadlines
is needed.

For the **causal** comparison, take conditional means of Y and Z given
the same retained sender memory before maximizing. Call the two
maximizers j and k. Let i be the sender's forecast choice. Expectation
is over the full joint prior. C is the expected value of D after
replacing late usable blocks with all originals missing the cutoff,
including original losses. That replacement can only increase D.

```text
0 ≤ E[Yⱼ − Yₖ] ≤ C
0 ≤ E[Yⱼ − Yᵢ] ≤ E[Zₖ − Zᵢ] + C
```

`regret_bounds` and `estimation_le` prove these statements. The
conditional means are benchmarks. The first line bounds the effect
of changing the prediction target. The second leaves the error in
predicting the shortened score explicit. The simulator can check the
pathwise comparison but cannot compute those conditional means.

For n blocks in the review window, the first n − 1 block durations
must total less than the round duration. `review_size` proves this for
the evaluator's ceiling rule. `rolled_separated` uses the actual
capture counter to prove these windows are disjoint even when the
sender chooses when to update. Over B handovers give each decision
exposure e = α n / (B + n + captureBuffer). The extra blocks cover
the last review and the capture buffer. `regret_rate_le` bounds the
limit superior of the sum of the first line times e by

```text
α × c.missed × min(rate, exp(maxClockLogRate) × Transit.debit)
```

The exponential converts the physical delivery rate to nominal time.
This uses the fresh audio bandwidth check, a positive speaker count,
a capture buffer larger than one block and valid transit cutoffs.
It assumes no measured delivery rate or independence of successive
packets. `between_le` and `excess_le_receipts` substitute the same
allowance and shortened causal value into the five-cost comparison.
The remaining terms include the original paired continuation, changes
in requests and actions outside the deadline search. The [eight
profile bounds](#which-probes-cover-playback) are unchanged and still
fail to exclude silence.

##### A single decision before the long HiFi gap

Run the following commands from the repository root after building
`unified-eval`. The first records the forecast and prices all deadlines
on the original requests. Each pass through the loop changes one
decision on the same sampled world.

```sh
eval_bin=lean/.lake/build/bin/unified-eval
set -- --proof-prior --profile HiFi --seed 0 --runs 1 --warm 40 --history 0 --seconds 12 --drain 3
"$eval_bin" "$@" --windows --trace-levels
for j in $(seq 68 100)
do
    "$eval_bin" "$@" --price-higher 4 "$j"
done
```

The full grid sweep below used `7373ceb`. See the
[current replays](#what-happened-before-the-longest-hifi-gap) for
the two deadlines selected using later receipts.

The 40.029439 s review issued 914.472 ms to both speakers. The previous
two-command comparison offered the same command. Of the 33 higher
deadlines, 24 lowered the five-cost loss and nine raised it. The best
one on this draw was 1,036.8 ms. The forecast gave it −601.36 units
per speaker-second. Replacing the forecast with the eligible fractions
added 1,436.58, giving +835.21 for the coming round. Ignoring the change
in motion price would have selected 1,692.8 ms, whose gross +3,906.05
became −598.06 after pricing the move. The following changes in loss
use the entire 12-second scoring window and actual receiver playback.

| Shared deadline (ms) | Misses, both speakers | Longest silence (slots) | Pair RMS (ms) | Saving per speaker-second |
| ---: | ---: | ---: | ---: | ---: |
| 914.472 issued | 77,301 | 60,326 | 0.640 | 0 |
| 1,036.8 | 63,783 | 50,915 | 0.654 | 538.73 |
| 1,692.8 | 73,995 | 37,000 | 0.661 | −70.79 |
| 2,000 | 103,476 | 51,747 | 0.763 | −1,414.10 |

The 1,036.8 ms decision saved 563.25 in misses. Extra tracking cost
was 22.90, latency 1.34, synchronization 0.28 and roughness under 0.001.
At 1,692.8 ms the tracking cost alone increased by 199.30, more than
the 137.75 saving in misses. At 2,000 ms
all 103,476 missed slots were attributed to timing, with zero attributed
to undelivered audio. Misses include skipped frames. The longest silence
is a diagnostic.

To check which receipts changed the ranking on this draw, rerun
the original command with each `--transit-us` value below. The cutoff
has no effect on the actual controller. The playback, output gaps,
original forecasts and full replay rankings agreed across the six runs.

```sh
for us in 15000 160000 500000 900000 1500000 2000000
do
    "$eval_bin" "$@" --windows --trace-levels --transit-us "$us"
done
```

| Transit budget (ms) | Long-run ceiling per unit of α | Late usable speaker-blocks | D | Short choice | Lost full replay score |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 15 | 12,817.43 | 1,111 | 13,332 | keep | 835.21 |
| 160 | 2,861.26 | 991 | 11,892 | keep | 835.21 |
| 500 | 1,893.06 | 666 | 7,992 | keep | 835.21 |
| 900 | 1,677.24 | 311 | 3,732 | index 68 | 586.40 |
| 1,500 | 1,567.61 | 45 | 540 | index 72 | 0 |
| 2,000 | 1,525.90 | 0 | 0 | index 72 | 0 |

The second column evaluates the symbolic ceiling in Float. The last
four columns describe only the review at 40.029439 s, with 2,000
blocks per speaker. D and the replay loss are per speaker-second of
that round. D can exceed a long-run expected ceiling on one draw.
The ceiling still charges lost originals even when no late packet
can influence the choice. Increasing the cutoff leaves a larger part
of the delivery process for the estimator to predict. The replay does not
measure how much warning the sender had before the gap.

Repeat with HiFi seeds 0 through 7 and budgets of 15, 900 and 1,500 ms.
At each budget 32 reviews had complete follow-up and eight were
unresolved. With all receipts, two of the 32 favored a higher deadline.
The 15 ms replay also favored two increases, both on different reviews.
It missed the two beneficial increases on seeds 0 and 7 and proposed
increases on seeds 3 and 5 that lost 0.75 and 0.61 units per
speaker-second of replay score. The 900 ms choice differed only at
40.029439 s on seed 0. At 1,500 ms all 32 choices agreed. The draws
share the same prior and hardware. These counts describe hindsight
and do not justify a fixed estimator cutoff.

The earlier sweep across seeds 0 through 7 on all eight profiles had
320 reviews, five with no higher common deadline and 63 with incomplete
follow-up.
Of the 252 resolved comparisons, a higher level improved the price on
28 original request traces. The forecast missed 17 such increases,
favored 19 increases where the issued command won, and chose a different
increase in four more cases. All profiles share the same unmeasured
prior and seeds. These counts do not establish how much of the forecast
error was predictable.

##### When does the forecast rule out every increase?

Rerun `--windows --trace-levels` with the eight profiles, seeds 0
through 7, 40 seconds of warmup, no extra history, 12 scored seconds
and three seconds of drain. The current controller committed at 315
of the 320 reviews. Five commitments had no higher deadline and 61
lacked complete follow-up. The table includes the 249 remaining
comparisons, including those during warmup. The last three columns
show separate maxima in cost units per speaker-second.

| Profile | Reviews | Different winners | Kept when replay favored a rise | Largest replay regret | Largest span | Largest max(A₀, Z₀) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Unit | 27 | 1 | 1 | 3,853.05 | 6,824.16 | 6,839.86 |
| HiFi | 32 | 5 | 2 | 835.21 | 4,100.84 | 4,109.06 |
| Live | 31 | 8 | 3 | 434.29 | 12,283.05 | 12,344.31 |
| LipSync | 32 | 14 | 8 | 128.49 | 12,559.67 | 12,686.35 |
| Monitor | 32 | 4 | 0 | 374.40 | 11,676.98 | 12,277.31 |
| Video | 32 | 0 | 0 | 0 | 11,902.09 | 13,264.13 |
| Smooth | 31 | 8 | 3 | 434.29 | 12,283.05 | 12,344.31 |
| Stage | 32 | 0 | 0 | 0 | 8,594.46 | 10,796.11 |

In 100 comparisons the cheapest premium exceeded A₀. Four of these
had a positive replay saving. They include the two largest missed
increases. In the other 13 missed increases the forecast could
afford at least one premium if service were perfect. The remaining
23 disagreements split into 19 increases where replay favored
keeping the command and four choices of a different increase.
The span can be large even when the ranking is correct, as in Video
and Stage. These are checks on shared draws. They do not estimate
the conditional value of future information or bound its expectation.

The current sender priced the fourth decision on seed 0 at
40.029439 s. The timing and motion premium for even the cheapest
increase exceeded the entire forecast charge for unavailable blocks.
Both forecasts favored keeping the issued command. Repricing the
same cached requests after the round favored 1,036.8 ms in both
profiles. Costs and savings below are per speaker-second of the
next round.

| Quantity | Unit | HiFi |
| --- | ---: | ---: |
| Issued delay (ms) | 649.800 | 914.472 |
| Forecast charge at issue A₀ | 18.38 | 10.69 |
| Cheapest premium for any increase | 40.05 | 39.09 |
| Replay charge at issue Z₀ | 6,839.86 | 4,109.06 |
| Premium at 1,036.8 ms | 298.92 | 603.86 |
| Forecast service saving at 1,036.8 ms | 9.64 | 2.49 |
| Replay service saving at 1,036.8 ms | 4,151.97 | 1,439.07 |
| Net replay saving at 1,036.8 ms | 3,853.05 | 835.21 |

On HiFi the sender's two speakers had 1,987 and 1,998 recent
reports. The first failure of the issued grid test was at block
offset 158 of 2,000. There were 343 failed speaker-block tests out
of 4,000. The Unit run also had its first failure at offset 158 and
had 570 failures in total. The counts do not establish whether a
different estimator could have anticipated the shortage.

Use the [single-decision commands](#a-single-decision-before-the-long-hifi-gap)
with `--profile Unit` and `--price-higher 4 72` to check what happens
when receivers follow the new command. In the 12 scored seconds,
the two speakers went from 91,783 silent outputs and 32,011 extra
skips to 67,357 silent outputs and no skips. The five-cost loss fell
by 2,349.90 units per speaker-second under equal weights. RMS separation
on jointly played frames rose from 363.35 to 605.87 ms. The two
commands each prescribe equal delays across speakers, so the scheduled
spread is zero in both cases. The [HiFi replay](#what-happened-before-the-longest-hifi-gap)
also reduced misses and increased RMS separation, from 0.569 to
0.585 ms. The continuation term must account for this difference
between prescribed delay and actual playback.

##### Does a higher deadline improve playback?

The earlier sweep used each profile and seed at epoch 4. This review
fell just after the start of scoring in all 64 runs. For each
nonzero `higherPick` and `higherBest`, replay the index separately
with `--price-higher 4 J`. The 21 distinct changes span 17 decisions.
The evaluator checked agreement of playback before the change and the
same output slot counts afterward. A choice of zero makes no change.

| How the index was chosen | Increases | Lower actual loss | Higher actual loss | Range of actual savings per speaker-second |
| --- | ---: | ---: | ---: | ---: |
| Forecast from sender memory | 9 | 4 | 5 | −218.88 to +7.79 |
| Original receipts and callbacks with hindsight | 12 | 11 | 1 | −35.75 to +2,350.74 |

Each row selects its own increases. The profiles place different
prices on the objectives, and an average across them would obscure
that difference. The forecasts here rank changes to the command the
controller already issued. The live controller does not run this
additional search.

For each of those 21 changes, compare the saved misses with
`advanceSavedCap` summed over both speakers at the preceding handover.
The cap decreased for 17 changes and stayed unchanged for four.
All 21 savings were within the cap. On HiFi seed 7, index 19 saved
188 samples against a ceiling of 194, down from 806. On LipSync
seed 0, index 25 saved just 1,049 against a ceiling of 139,901. A
limit on possible savings alone cannot rank the alternative delays.

On LipSync seed 5, the original requests favored raising the delay
from 151.533 ms to 156.8 ms. The unavailable-block price fell by
190.62 per speaker-second in the coming round. Over actual playback in
the 12-second window, misses fell from 4,830 to 4,577, saving only
10.54 per speaker-second. Tracking cost rose by 46.26. The weighted
loss increased by 35.75. Extra blocks that meet the deadline need
not rescue a comparable number of output samples. This discrepancy
remains in the continuation term even with perfect receipt forecasts.

The [commitment calculation](#how-much-can-the-receiver-recover-without-replaying-audio)
at block 8004 requires 2,138 misses with arbitrary restarts. Keeping
the receiver's minimum step raises that count to 4,278. At most 552
of the 4,830 misses could be saved by changing the command then.
Across two speakers and 12 seconds this allows at most 23 missed
samples per speaker-second. Even that saving would fall short of the
observed 46.26 increase in tracking cost. The deadlines used for this
test are known only in hindsight.

To see how the miss causes change, use the same LipSync seed and
`--price-higher 4 J` with J equal to 28, 29, 30 and 32.

| Delay (ms) | Audio unavailable | Cached but rejected by timing | Total missed | Loss increase per speaker-second |
|---:|---:|---:|---:|---:|
| 151.533 issued | 4,830 | 0 | 4,830 | 0 |
| 156.8 | 4,577 | 0 | 4,577 | 35.75 |
| 168.2 | 4,564 | 96 | 4,660 | 118.08 |
| 180.0 | 3,672 | 1,228 | 4,900 | 265.68 |
| 204.8 | 2,488 | 3,612 | 6,100 | 660.51 |

The two columns exhaust misses on these runs. At 180 ms the receiver
had usable audio in its cache for 1,228 silent slots, but no candidate
passed its timing checks. A count of eligible packets misses this
effect. Changing the weights can change both the schedule and these
numbers.

A separate replay of an increase the forecast **rejected** illustrates
the difference between a weight choice and a control error. Run `--proof-prior
--profile Stage --seed 2 --runs 1 --warm 40 --history 0 --seconds 12
--drain 3 --windows --trace-levels --price-higher 4 14`. No fresh
audio packets were lost on the original run. Both speakers still
missed audio at their requested positions. Raising the common command
from 33.8 to 39.2 ms reduced misses from 19,297 to 17,428 across
1,152,008 slots. Pair RMS improved from 0.17531 to 0.17495 ms.

The extra latency cost 1,183.67 units per speaker-second. Fewer misses
saved 77.88, tracking contributed zero and the combined improvement
from sync and roughness was below 0.001. Holding therefore won by
1,105.79 under these weights on this draw. This comparison says
nothing about smaller changes between the grid points or whether
those weights match a listener's preferences.

#### Pricing the option to wait

Fix the same two commands and the same switching rules as in
[the buffer review](#reconsidering-a-buffer-command). Write g for
the gain after replacing the first round of estimated deliveries
with receipts that pass the receiver request test. Let z be any later
relative value before the next switch decision, even one computed with
hindsight. The signed signal is

    y(z) = clamp(g + β clip(z), −M, M).

Here `clip` applies the feasible cost limits for switching in either
direction. If the issued side can join the proposal at cost P, even
the best later information can add at most βP. In
[`Timer.Receipts`](../lean/Unisono/Bellman/RunEstimate.lean),
`greatest` proves the maximum is attained. It is
`clamp(g + βP, −M, M)` when the move is possible, M when it is blocked
and β is positive, and `clamp(g, −M, M)` when β is zero.

Write H for the positive part of this maximum, or zero at an inactive
handover. For a realized gain d over the scored horizon and exposure e,
`least_shortfall` gives the smallest positive residual
`max(0, d − eH)`. The maximum concerns the two-command forecast.
Real actions can also change the buffer, the receiver state and the
future offers.

The credit in the proof is the positive part of the conditional mean
of a signed signal given the sender memory at the decision.
`posted_frozen` identifies the original review credit when using
predicted delivery. After checking receipts and requests, the class
`fromReceipts` permits the forecast to assign zero or to revise z on
every draw before conditioning. `least_posteriorTail` proves that
choosing H minimizes the unexplained part of the actual timer menu
over this class. `ceiling_price` shows the charge for that choice is
exactly e E[H]. Minimizing the residual alone need not reduce their sum.

For handovers b < k, `later_fixed` proves that every policy in the
menu at k keeps the live action at b. Let τ be a policy from the
earlier menu and π one from the later menu. For each, measure the
clipped saving relative to live playback on the same world. Their
difference d is the saving of acting earlier instead of waiting.
For the ceiling calculation, `deferredPair` charges

    min(max(0, E[d]), E[max(0, d − eH)]).

The choice to wait is a whole causal policy. All expectations precede
the infimum over π and supremum over τ. The unchanged policy remains
available by `deferred_le_live`. If V(b) is the least expected cost
in menu b, `deferred_mem` bounds this optimized charge from below by
the posterior residual and from above by V(k) − V(b).
`between_le_deferred` substitutes it into `betweenLoss`, retaining
the receipt credit, other choices and receiver settlement.
`deferred_sum` bounds the sum over consecutive pairs of any increasing
sequence of handovers by the last menu value less the first. The
separate credit still has the uniform αM bound.

These statements index decisions by fixed capture handovers. The
evaluator selects a timer by epoch number. The corresponding handover
can vary across draws. Subtracting two `clipped` fields on the same
draw and scoring window compares those two interventions. It does
not evaluate the policy search or the expectation at fixed handovers.

#### Pricing a single change across timers

On LipSync seed 2 the same late stretch of playback makes several
proposals look profitable. Use `--proof-prior --profile LipSync --seed 2
--runs 1 --history 0 --warm 0 --seconds 52 --drain 3 --price-epochs 1 4`.
Each alternative changes both speakers' commands once, from 72.2 ms,
then resumes ordinary control. Every number in the last four columns
uses the **same 52 seconds**. Positive values mean lower weighted cost
per speaker-second. To inspect all five costs for one row, replace the
range with `--price-epoch N`.

| Epoch | Time (s) | Proposal (ms) | Miss saving | Tracking saving | Total saving | Increment beyond waiting |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 10.042 | 115.2 | 7.57 | −41.92 | −34.62 | −34.62 |
| 2 | 20.048 | 96.8 | 14.98 | −7.00 | 7.88 | 0.00 |
| 3 | 30.054 | 80.0 | 13.51 | −0.16 | 13.34 | 5.54 |
| 4 | 40.060 | 80.0 | 7.95 | −0.13 | 7.80 | 7.80 |

The positive marks sum to 29.03. The best single change saves 13.34.
Changing at epoch 2 prevents more misses than changing at epoch 3.
Its larger delay also puts playback farther from the target, which
costs more than those extra misses on this draw. These alternatives
overlap, so the table gives no estimate of the effect of making
several changes together.

[The signed marks](../lean/Unisono/Bellman/ExperienceKernel.lean)
use the full difference of the two capped playback costs. Write
`M = c.missed × rate`, and let e be the exposure allocated to a timer.
Clip the difference to [−eM, eM] to obtain x. An absent or unselected
timer has x = 0. The native window takes e equal to the round duration
divided by the scored duration. In the proof, the total exposure α
is symbolic and e divides α by the upper bound on the number of rounds.
The native calculation and the theorem can therefore have different
caps. None of these caps binds in the four rows above.

Scan backward from a later value v = 0. At each handover keep
`x − min(max(0, x), v)`, then replace v by `max(v, x)`. The positive
part of what was kept equals the increase in v. The negative part
is unchanged. [`Learning.favorable_wait`](../lean/Unisono/Bellman/ExperienceBound.lean)
sums those increases over the actual handovers, which can differ across
worlds. The optional epoch filter uses the timer number observed at
that handover. The maximum is taken separately on each world for
pricing. The controller receives no future information.

For each pair of causal continuations, the transfer term pays for
the expected advantage left unexplained by the mark on histories
where the alternative has positive conditional gain. It includes
changes to future offers and playback. Withdrawing overlapping credit
can increase this term by at most the expected credit withdrawn.
`mismatch_wait` proves that comparison before optimizing the policies.
`transfer_wait` carries it through both optimizations. `betweenLoss_le_wait`
includes the other actions and the receiver debit. `replayBound_wait_le`
shows that the full comparison, including this revised transfer and
the receiver settlement, cannot exceed the one using separate positive
marks.

`excess_le_learning` takes the smaller of the learned and replay bounds.
For a positive number of training worlds and horizon n > 0 seconds,
the excess of this estimate over `remainingDecisions` is at most
`α × ermRoundDur × M / n`. `limsup_bound_eq` proves that this excess
vanishes at fixed α, uniformly in the choice of reference policies.
The remaining decisions still include the transfer error. Its size
under the full prior, the other decisions and the receiver cost must
still be bounded to certify a small gap to the optimal comparator.

#### What the receiver can predict

Write M for the price of a missed sample. Fix a finite scored prefix
and a speaker. A late callback forces a miss. In the binary relaxation
a timely slot is worth M if the receiver issues play. Its value is zero
when the slot is late or outside the scored prefix. Every realized value
is nonnegative. [`Decision.full_information_eq`](../lean/Unisono/Bellman/Decision.lean)
therefore gives the same best expected benefit with or without advance
knowledge of the deadline. Knowing it can still improve prediction.
`Decision.serviceExcessRate_eq` accounts for the actual decisions and
skipped frames. The full control problem also includes the feasible
positions, synchronization, latency, tracking and changes in speed.

The [deadline comparison](../lean/Unisono/Bellman/Receiver.lean) keeps
the actual requests. Let A be the closed slots, G the closures under
the sender's grid deadlines and S those under the earliest hardware
callback. S contains A. A mask X has binary price `C(X) = M × |X|`.
`deadlinePrice` uses the smaller of `C(A ∪ G)` and `C(S)`. Deducting
the compulsory callback price and restoring actual skips yields
`deadlineService`. `deadlineRate_bounds` bounds the rate above the
actual service excess by `deadlineErrorRate`. In turn
`deadlineErrorRate_le_extra` bounds the error by M times the rate
of additional closures in the schedule test. A sublinear expected
count suffices for the allowance to vanish. Bounding this count
over the full prior remains open.

The [receiver predictor](../lean/Unisono/Bellman/Kernel.lean) keeps a
probability of proposing silence after each of play and mute. Let λ be
one plus the observation mass in slots. Before the next command, predict
cost Mq with q selected by the last command. Update only that entry by
`q ← q + (mute − q) / λ`. The initial probabilities are zero after
play and one after silence. The evaluator takes the mass from the
base prior count in blocks, before the adjustment for path changes.
The proofs allow any natural mass.
The evaluator runs this predictor on receiver commands. It does
not participate in choosing the commands.

[`CommandRisk.balance`](../lean/Unisono/Bellman/Commands.lean)
gives an exact prefix identity. Command cost minus prediction equals
`λ M (q_play + q_mute − 1)` at the end of the prefix.
Its magnitude stays bounded even through arbitrarily many regime
changes. Signed errors can cancel. For a separate test of accuracy,
`commandPosterior_error` compares squared errors relative to the
conditional mute probability given the earlier commands. The sum
of the predictor's excess error and its squared distance from
persistence is at most the excess error of persistence plus the
predictor's realized mean squared errors summed and divided by λ.
This comparison uses a fixed number of slots under the full prior.
It leaves the value of the receiver's other observations open.

#### Predicting the next command

Let Yₖ denote a commanded mute, qₖ the online probability of a mute
and zₖ the conditional probability given all preceding command bits.
The [error bound](../lean/Unisono/Bellman/Commands.lean) uses

```text
f = 2λ / (2λ − 1)
L = (f/2)².
```

On every prefix of K commands, `CommandRisk.score_le_changes`
bounds the squared error sum by f times the number of changes from
the previous bit. Independently, `CommandRisk.score_le_half` completes
the square against the fixed prediction 1/2, giving K L + λ even on
a rapidly switching trace.

Thus `commandPosterior_prefix` proves, under the entire prior,

```text
Σₖ<K E[(Yₖ − zₖ)²] + Σₖ<K E[(zₖ − qₖ)²] ≤ K L + λ.
```

The first sum is irreducible uncertainty for this information set.
The second is the error of the two stored probabilities relative to
the Bayesian predictor. The additive term is paid once. Dividing by
K gives the long-run ceiling L in `commandPosterior_rate`.
For the predicted cost entering `commandService`, `commandPrice_rate`
bounds the long-run mean squared difference from the Bayesian cost
forecast by M² L. Both results keep the miss price and history mass
symbolic.

A receiver can predict a long outage accurately while playing very
little. Neither bound controls the fraction of played samples or the
value of a different buffering decision. A Bayesian filter with the
receiver's full packet and clock history has more information.

#### Pricing the commands after a late callback

The device plays exactly the commands that propose play and have a
timely callback. [`Gap.mask_price`](../lean/Unisono/Bellman/Commands.lean)
combines the command and callback charges by refunding M for each
commanded mute in a late slot. This counts each missed output once.

After this correction, `commandService_bounds` puts the predicted
charge minus actual service excess in `[−λM, λM]` for every prefix.
Actual skips are included on both sides. Averaging over speakers and
the full prior and dividing by elapsed time makes this fixed allowance
vanish. `commandServiceRate_eq` therefore identifies the long-run
service excess exactly. [`excess_le_admission`](../lean/Unisono/Bellman/Admission.lean)
uses this rate in the Bellman comparison. The controller never sees
future callback outcomes. This bounds signed cumulative pricing error.
The quality of the decisions and their effect on future playback
remain open.

#### Admissible weight ratios

[`ListeningReferences.target`](../lean/Unisono/Bellman/Preferences.lean)
expresses the [proposed listening preferences](../README.md#admissible-weight-ratios-initial-proposal)
in units of missed audio. At nominal sample rate f, let M = f × c.missed
be positive. Use reference delay ℓ, tracking error e, synchronization
spread s and speed derivative a. Their relative prices are

    L = c.latency × ℓ / M
    T = c.tracking × e² / M
    S = c.sync × s² / M
    W = c.roughness × a² / M.

Let g be the total duration of silent slots, whether contiguous or
scattered. Take `0 < g < shortInterval` and
`3 × shortInterval ≤ longInterval`. The proposed region satisfies

    g / longInterval ≤ L + T
    max(g / longInterval, L) ≤ min(S, W)
    L + T + S + W ≤ g / shortInterval.

These inequalities are invariant under common positive scaling.
`ListeningReferences.realize` supplies weights for every split of the
timing budget between latency and tracking, including both endpoints.
This target is provisional. A useful guarantee may cover only a
subset of it. The target itself establishes no guarantee.

#### Native evaluation

The [native evaluator](../lean/UnifiedEval.lean) instantiates computational
kernels with `Float`. Proofs use real arithmetic. The evaluator uses one
finite deployment, sampled paths, and a finite time horizon. See the
[reproducible commands](../README.md#evaluate-the-research-controller).
The Rust integration harness exercises a different implementation and has
its own deterministic fixtures.

### How the comparisons fit together

The arrival and Bellman results below accept any supported population.
`Arrival.DeadlineScan.settledAmount_le` bounds each finite search by
the physical arrival charge. For any admissible competitor, the
unconditional rates obey

`Arrival.settledLimit ≤ Arrival.arrivalLimit ≤ Bellman.rootLimit ≤ competitor.leastExpectedCost`.

The first two limits use expected charges with the miss-rate cap.
The root minimizes the clipped expected rate over all admissible policies
and message types at each horizon. It uses a cap at least as large.
`settledRateFromZero_le` charges only outputs from capture time zero
onward. `settledLimitFromZero_eq` proves this removes a common transient
without changing the long-run floor. The lower bounds can overlap.
The analytic comparison first takes the larger of the receiver and
remote charges at each speaker and shared field assignment. It then
averages over speakers and integrates the shared fields. Including that
term by a maximum gives a second chain under the same population

`Arrival.settledFloor ≤ Arrival.arrivalFloor ≤ Bellman.floor ≤ competitor.leastExpectedCost`.

Both `Bellman.rootLimit` and `Bellman.floor` are positive with at least
one speaker and a positive miss price. The decision losses still use
`rootLimit`. No inequality here certifies that the controller beats silence.

| File and declaration | What it establishes |
|---|---|
| [UnifiedWorldLower](../lean/Unisono/Spec/Models/UnifiedWorldLower.lean) · `UnifiedCompared.nonGaugeFloor_le_leastExpectedCost` | Combines receiver overruns and remote delivery under any supported population. |
| [UnifiedWorldGauge](../lean/Unisono/Spec/Models/UnifiedWorldGauge.lean) · `unified_longRun_gaugeAsym_lower` | A separate asymmetry comparison under its stated assumptions. Combining lower bounds requires controlling overlap. |
| [UnifiedTightService](../lean/Unisono/Solutions/Adaptive/UnifiedTightService.lean) · `unifiedTightSolution_excess_le_splitService` | Separates service charges and the comparator floor for any supported population. |
| [Policy](../lean/Unisono/Bellman/Policy.lean) · `price_balance` | Splits the cost exactly into the best capped price, the initial policy restriction, sender and intervening decisions, remaining loss and cost above the cap. |
| [Forecast](../lean/Unisono/Bellman/Forecast.lean) · `bayes_mse` and `memory_mse` | The conditional mean of a pair of policies' capped cost difference minimizes squared error given sender information. For a readout of retained state, the excess MSE splits into discarded information and readout error. |
| [Settlement](../lean/Unisono/Bellman/Settlement.lean) · `remainingLoss_le_drain` and `allLosses_balance` | Bounds the remaining loss at a deterministic cutoff. Summing all decisions for a fixed horizon recovers the exact cost. |
| [Receiver](../lean/Unisono/Bellman/Receiver.lean) · `betweenLoss_le_receiver` and `excess_le_receiver` | At each handover, deduct newly settled speed changes and the service cost above the compulsory callback floor from each policy's own capped price. Reoptimize both continuations. The deductions telescope. The initial, sender and residual continuation losses remain open. |
| `Bellman.avg_eq_prefix` and `Bellman.excess_le_prefix_forecasts` | The long-run comparison under `unifiedMeasure` needs only a finite sum of sender forecast charges and intervening decisions at each horizon. |

The infimum ranges over complete admissible policies before expectation.
This preserves the effect of a sender action on later observations and
decisions. The comparison leaves policy values and forecast errors explicit.
Computing these quantities for the live controller remains open.

For a **fixed pair of policies**, conditioning the signed price difference
on the sender's retained state preserves its mean. Thus a predictor that
uses only that state can be charged its RMS distance to this smaller
posterior. The history discarded by the sender may still affect which
policy it selects. The pricing identity `senderCharge_stateBayes` makes
no claim about the value of having more information.

`excess_le_receiver_forecasts` combines this forecast comparison with
the settled receiver charge. For the B handovers through a horizon, the
prices already include division by the horizon. A uniform posterior
RMS error of at most ε/(2B) for each relevant pair would inflate the
total bound by at most ε, independently of the horizon
(`forecastResidual_le`). A rate for the implemented predictor is open.

### Capture and tracking

The [capture proof](../lean/Unisono/Bellman/Capture.lean) prices the
wait for the complete block containing the last lookahead sample.
Let the source block size be B, lookahead be A and nominal rate be r.
The shortest and longest sample periods are p = exp(−κ)/r and
P = exp(κ)/r. For position j in the block, the last required capture
index and unavoidable delay are

```text
m(j) = B (⌊(j + A − 1)/B⌋ + 1) − 1
d(j) = max(0, (m(j) − j) p − P).
```

The subtraction of P allows for interpolation at the first crossing.
Let s = r exp(−κ) and D = r exp(κ) − (1−u)s. Even without mutes, a policy
can leave D frames per second uncrossed under the clock and speed limits.
If a is the latency weight and b is the tracking weight, choose v ≥ 0
with λ = 2bv ≤ a. For playback delay x and target t, completing the
square gives

```text
a x + b(x − t)² ≥ (a − λ) x + λ (t − v/2).
```

The residual weight a−λ pays for capture. Replace t on the right by
t − t⁴/(4w³), whose maximum is 3w/4. With μ and M₄ the target's first
and fourth moments at random capture times, the combined rate is the
positive part of

```text
(s/B) Σⱼ min(z, (a−λ) p d(j)) − z D
  + λ p [s (μ − M₄/(4w³) − v/2) − (3w/4) D].
```

Here z ≥ 0 and z + λ p (3w/4) must fit `captureCap`, the miss price
divided by `1 + 2(1−u)`. Each missed output can remove two adjacent
steps and the last fractional crossing. This comparison permits
the policy to omit the most expensive frames. For fixed z and v, the
best scale is w = (s M₄/D)^(1/4) when its price fits. The theorem
`captureTargetRate_le_balanced` compares every positive scale with that
choice and bounds the result by `Bellman.rootLimit`. Setting v = 0
recovers the capture-only rate.

### Capture and network transit

The same arrival comparison also prices propagation. Let Z be
`captureCap`, z the handover cap in [0, Z], and J the capture-only
expression before taking its positive part. At a remote speaker reserve
h = (Z − z)/(a p) seconds if a > 0. Set h = 0 for local speakers or
zero latency price. Write τ for the base round trip and x for the
forward share of τ in seconds. On each path let δ = min(h, x).
The charge per crossing can increase by q = a p max(0, δ − P).
The extra subtraction of P allows for interpolation even when the
block wait was short.

`Arrival.transit_le_usable` bounds the first delivery from below.
Each complete block earns B q more, with omission cap z + q ≤ Z.
Thus the additional net rate is (s − D) q. Use zero transit instead
when D ≥ s. The unfinished blocks, propagation at the horizon and
initial speaker offsets have an integrable cost independent of the
horizon. The proof averages first and then takes the long-run limit.

The [forward delay proof](../lean/Unisono/Bellman/Forward.lean)
negates the Gaussian draw for the directional split. This preserves
the law, holds τ and the spread of the split fixed, and exchanges x
with τ − x. Since min(h, x) + min(h, τ − x) ≥ min(h, τ), the mean
of δ is at least half the mean clipped round trip. This argument
includes links rejected by the controller's synchronization gate.

For a positive cutoff y, let Q(y) be `longRttMass`, a lower bound on
Pr[τ > y]. A single endpoint has Gaussian log delay with variance
`rttLogVariance`. The corresponding standardized cutoff is `rttZ y`.
The [propagation calculation](#misses-from-the-propagation-gate)
uses the two possible endpoint orderings for positive private loading
and the probability of both endpoints clearing y for negative loading.
For large positive cutoffs `endpointTailLower` evaluates the tail
directly to avoid subtracting a rounded CDF from one.

Let J₁(h) be `admittedRttMeanLower`, a lower bound on E[τ 1{τ ≤ h}].
The shared `clippedRttMeanLower` adds h Q(h) to J₁(h). For h > 0,
`forwardMeanLower` takes the larger of half this sum and the smaller
direction estimate used for clock correction. For h = 0 it returns zero.
With m equal to this lower bound on E[δ], the per-speaker rate in the
[shared kernel](../lean/Unisono/Bellman/Kernel.lean) is

```text
max(0, J + max(0, s − D) a p max(0, m − P)).
```

`transitLower_le_rootLimit` bounds the mean of these rates by the
Bellman comparison under the full law. No policy needs to know δ, and
a policy can still choose to skip the most expensive frames. The
finite `FullTiming` report separately asks about covering every source
frame on a sampled path. That restriction never enters the theorem.

### Device request lead

The receiver has to decide when the device asks for a block. That
usually brings the delivery deadline forward. A delayed callback can
give the receiver more time. Charging the full nominal lead on every
frame would overstate the unavoidable cost.

For each speaker with nominal lead L and output block size O, reserve
0 ≤ e < L and choose a host pause allowance y strictly between zero and
exp(−κ)(L − e). Let N be `firstLateLimit` evaluated at the remaining
lead L − e and allowance y. The [callback bound](../lean/Unisono/Bellman/FirstLate.lean)
limits the expected rate of blocks requested at most exp(−κ)e seconds
before their first output, including blocks requested after that output.

The [assignment proof](../lean/Unisono/Bellman/RequestLead.lean) charges
each lost lead credit to the last callback starting before the desired
deadline. That callback must itself be exposed. Its interval can cover
at most G = B + 1 + O exp(κ)/exp(−κ) source frames, allowing for capture
block rounding. This holds even when the controller uses delays to
choose which frames to skip. No independence between callbacks and
network delays is required.

Let ℓ be exp(−κ)e clipped to (Z − z)/(a p), or zero if a = 0.
Compute the forward mean bound m from the preceding section using the
remaining budget Z − z − a p ℓ. A local speaker has m = 0.
The shared `leadRate` kernel gives the following per-speaker lower rate.

```text
max(0, J + (s − D) a p max(0, ℓ + m − P) − a p ℓ G N).
```

Only the lead credit is at risk on an exposed callback. Capture and
propagation still apply. Early startup and horizon edges have an
integrable charge whose contribution per second vanishes.

`deviceFloor` takes the supremum of the speaker mean over feasible
allocations. The evaluator tries e = L i/(pairs + 1) for i from zero
through `--cdf-pairs`, splitting the remaining time between host and
FIFO delays. Every feasible allocation is a witness. None affects
the controller.

`deviceFloor_le_liminf_root` bounds the lower limit of the optimized
prefix rates under the full prior at **every** clipping threshold.
This permits a deduction on the same horizons that realize the largest
accumulated losses. For each threshold, `deviceFloor_add_allLosses_le`
and [`Coverage.allLosses_le`](../lean/Unisono/Bellman/Coverage.lean) give

```text
deviceFloor + limsupₙ [initialLossₙ + Σⱼ (senderLossₙⱼ + betweenLossₙⱼ)
                        + clippingExcessₙ] ≤ controller cost ≤ U.
```

The sum is over all handovers before taking the limit. The floor is
deducted once. This coarse finiteness bound does not establish a small
receiver loss or positive expected savings over silence.

### Tracking on long forward paths

Even when a = 0, arriving too late to follow the target can be
expensive. Let b > 0 be the tracking weight, M the target median and
Z the price cap for a missed crossing. Divide Z into m equal parts,
with m = pairs + 1. For each j from 1 through m define

```text
zⱼ = j Z / m
dⱼ = P + M + √(zⱼ / (p b))
Eⱼ = {forward propagation x ≥ dⱼ}.
```

If the mark selected at capture gives a target at most M, the earliest
possible crossing on Eⱼ costs at least zⱼ. On a given path take just
one price, (Z / m) times the number of events Eⱼ that occur. The
largest qualifying index pays for all these increments together.
The price never exceeds Z. This choice is available inside the
pathwise supremum in `Arrival.speakerFloor`. The sender has no access
to the path's actual propagation time.

Reflecting the directional split gives Pr[Eⱼ] ≥ Q(2dⱼ)/2. Every Eⱼ
contains Eₘ. The numerical tail bounds need not be monotone, so each
increment can also use Q(2dₘ)/2. The proof of `longLow_law` splits by
the target regime at each capture. The joint probability of Eⱼ and a
low target mark is Pr[Eⱼ]/2. Consecutive captures can share a target
and a single path can qualify for many increments.

Through time T the proof uses the same first ⌊s(T − dₘ) − (A + B)⌋₊
frames at every price. It subtracts the entire crossing deficit D at
the path's price, even if the policy skips precisely the low targets.
Startup and end effects have bounded expectation and vanish after
division by T. The resulting rate per remote speaker is

```text
Z max(0, s/2 − D) × (1/m) ∑ⱼ max(Q(2dⱼ), Q(2dₘ))/2.
```

One increment recovers the comparison that only charges a full miss.
For example, two increments credit half of Z on paths that reach
d₁ but fall short of d₂, and all of Z on paths reaching d₂.

[`pathTrackingPrice_error`](../lean/Unisono/Bellman/Capture.lean)
controls the discretization for every path. For any price 0 ≤ z ≤ Z
whose threshold P + M + √(z / (p b)) is at most x,

```text
z ≤ pathTrackingPrice + Z / m.
```

The proof charges all grid prices attained on this path. The next
increment bounds the remaining difference. This estimate leaves open
the slack in Q, the restriction to low target marks and the allowance
for all possible skipped frames. Changing `--cdf-pairs` changes both m
and the numerical tail approximation.

Local speakers and zero tracking or miss price contribute zero.
`lateTrackingLower_le_rootLimit` proves the mean rate is a lower bound
under the full law. The evaluator takes F to be the maximum of the
receiver, handover, transit, device lead and two tracking comparisons because their
charges can overlap.
The [timing comparison](#pricing-the-playback-guard) takes the
minimum of the analytic upper rates for U. Lean proves the additive gap is at
most U − F under `unifiedMeasure`. The printed ratios use Float
arithmetic. There is no simulated oracle cost.

### Late callbacks

A speaker can miss a sample even with immediate delivery and unlimited
computation. Let B be its block size, r its sample rate, L its request
lead and κ the clock log-rate limit. For sample j in the block the event
that jitter exceeds tⱼ = exp(κ) (L + j/r) forces a miss. The same event
works for every policy, including a new choice at each horizon.
Its charge fits below the comparison cap. Hence
`Bellman.receiver_le_rootLimit` holds before choosing a competitor.
`Bellman.rootLimit_pos` requires at least one speaker and positive
missed-sample weight.

The host OS score and the callback scale mark selected by its current
regime are independent standard normals. If m is the median at zero
OS score and v = slope² + logSd², the unmodulated scale is lognormal
with log variance v. The modulation factor is at least exp(−1) even at
a random request time. After integrating the exponential jitter draw,
shift the two normals in proportion to their loadings and use Jensen's
inequality. For any real a, a lower bound on this miss probability is

```
q(t, a) = exp(−exp(log t + 1 − log m + v (1/2 − a)) − v a²/2).
```

[The kernel](../lean/Unisono/Bellman/Kernel.lean) sums q over j from
zero through B−1 and multiplies by r exp(−κ)/B.
[`receiverRate_le_rootLimit`](../lean/Unisono/Bellman/Policy.lean)
averages the resulting rates over speakers and multiplies by the
missed-sample weight. The evaluator chooses a separately for each sample
by solving log a + v a = log t + 1 − log m + v/2 with bisection.
The theorem accepts any tilt. It does not require the numerical search
to be exact. Floating-point rounding is outside the proof.

Use the maximum of the receiver and arrival bounds. Adding them could
count the same miss twice. The receiver term alone can be very small
when the request lead is large compared with the jitter scale.

### Blocked remote windows

An outage can force a choice between latency and missed samples. For
speed tolerance u < 1, take W = ⌈1/(1−u)⌉ + 1 output samples. If the
receiver keeps playing within the speed bound, it must cross at least
one new integer frame in that window. If delivery was blocked long
enough, the frame had to be captured early. Otherwise the window
contributes to the count of missed samples.

Let L be the first outage duration mean at zero network score and
a regime mark one standard deviation below the center. The proof
looks for a jump during the preceding L seconds and prices at least
L seconds of latency on a crossed frame. For sample rate r and clock
log-rate limit κ, the guaranteed price per window is

```
min(c.missed / (2 (2 + 1/(1−u))), c.latency L exp(−κ) / r).
```

The [outage proof](../lean/Unisono/Spec/Models/UnifiedWorldLower.lean)
counts a sufficient event. Six independent Gaussian marks lie within
one standard deviation, there is no link switch during the interval,
and a first-component jump leaves enough backlog to cover the window.
The exposure uses the supplied pause and outage logits, both duration
distributions, the mixture weight and the link switch rate. Either
duration component can be longer. The argument covers a subset of
outages, which makes the lower bound conservative. L is a proof choice
derived from the law. It adds no delay to playback.

[`Bellman.outage_le_floor`](../lean/Unisono/Bellman/Policy.lean)
integrates the [shared formula](../lean/Unisono/Bellman/Kernel.lean)
over the joint network field. The evaluator uses `--static-runs N` to
estimate that integral using the propagation draws before applying any
admission decision. Local speakers contribute zero. The reported
standard error uses complete population draws as independent samples.
The estimate is subject to sampling and floating-point error.

### How much can clipping hide?

Write $P=e^\kappa/r$ for the maximal sample period, $D$ for the playback
drain bound, $x$ for the positive target at capture, and $z>0$ for a
budget in seconds squared. The latency of a played frame lies in $[-P,D]$.

The sync objective sums squared time differences over unordered pairs
and divides by the square of the speaker count. Use the midpoint
$(D-P)/2$ as the reference latency. The [variance inequality](../lean/Unisono/Solutions/Adaptive/UnifiedTightMissed.lean)
bounds the objective by the mean squared deviation from this reference.
A missing speaker contributes zero and stays in the denominator.
The [midpoint proof](../lean/Unisono/Solutions/Adaptive/UnifiedTightCausal.lean)
gives a per-frame sync bound of $((D+P)/2)^2$. Every other reference
has at least this much squared error at one endpoint. This minimizes
the worst reference error given the interval. The interval itself can
be much wider than actual playback delays.

The [endpoint proof](../lean/Unisono/Bellman/Overflow.lean) gives

$$
(\ell-x)^2 \le \max\{D^2,(P+x)^2\}
\le \max\{D^2,(P+\sqrt z)^2\}
  + \frac{1+P/\sqrt z}{4z}\,x^4 .
$$

The second inequality bounds the cross term using
$(x-\sqrt z)^2\ge0$, then uses $(x^2-2z)^2\ge0$.
The [shared scalar kernel](../lean/Unisono/Bellman/Kernel.lean)
charges the maximum in the clipping threshold. If the cap reaches
`comparisonThreshold`, the long-run excess above that cap is at most

$$
e^{2\kappa}\,c_{\mathrm{tracking}}\,
\frac{1+P/\sqrt z}{4z}\,a^4\exp(8s^2)
$$

for target median $a$ and log standard deviation $s$. At a finite
horizon $n$, add `overflowBoundary / n` for startup, the output potential
and the last fractional sample. `--limits-only` reports $z=D^2$.
This is a **coarse finiteness bound**. It controls clipping alone.
The theorem allows any positive $z$, and `excess_le_decision_forecasts`
removes the overflow term by taking the horizon limit first and then
raising the cap. It still charges forecasting and control errors.

### Pricing the playback guard

The clipping comparison uses the full replay interval on every frame.
Its upper rate is the larger of the clipping threshold and the maximum
miss rate times the miss price, plus the tracking tail.
[The second comparison](../lean/Unisono/Bellman/Timing.lean) uses both
checks the controller makes when it emits each sample. In seconds,

```text
G = exp(κ) (maxLat + min(lqrClampDur, lqrGateFrac × syncErrGate))
P = exp(κ) / rate
Eⱼ = exp(κ) timingFrameRms(cfg, params, j, 1, Qⱼ).
```

The later endpoint of the first covering pair bounds the interpolated
play time. The positive part of the true latency above G has
duration-weighted RMS at most Eⱼ, including the clock correction and both
device timestamps. The [read bound](../lean/Unisono/Solutions/Adaptive/UnifiedTightClockRead.lean)
covers either endpoint even when the controller selects the pair using
those same noisy readings. Missing crossings incur no sync, latency or
tracking charge at that receiver.

Write L for `maxLat`, R for the speaker count, s for the sync weight
and w for the latency weight. Let T be the sender's current target.
For a grid deadline x, the smallest and largest possible forecast
charges for one speaker, excluding synchronization, are

```text
M = c.missed × rate
cost(x) = w x + c.tracking × (x − T)²
ceiling(x) = max(cost(x), M + c.tracking × max(0, T − x)²).
```

The first corresponds to a forecast of perfect delivery. At the other
extreme a forecast miss credits the latency and late tracking costs
up to M. The early tracking cost remains. These bounds only use the
range of the forecast and require no prediction accuracy.

For any grid deadline z, take the last grid point y with cost(y) ≤ ceiling(z).
It exists because z itself qualifies. Since y ≥ z, its early tracking
charge cannot be larger, so ceiling(y) ≤ ceiling(z). At every later
deadline even perfect delivery costs more than ceiling(z).
Clipping every proposal and the common sync
anchor at y cannot increase any distance to the anchor. It strictly
improves the total score if any speaker was above y.
The [`proposal_price_le` proof](../lean/Unisono/Bellman/Coordination.lean)
therefore gives, for each proposed delay xᵢ and **every** z,

    w xᵢ + c.tracking × max(0, xᵢ − T)² ≤ cost(y) ≤ ceiling(z).

When w > 0 and c.tracking = 0, take z = 0. The last affordable grid point
is C = `gridSnap`(min(L, M/w)), independent of the number of speakers
and the synchronization weight. Otherwise use C = L for a uniform
bound across targets. The sender can keep an older
deadline, move partway to a proposal, cap an increase or limit descent.
None of these steps can exceed the larger of the old deadline and the
proposal. Starting at zero therefore keeps all issued commands within C.
The comparison adds no approximation error to the sender's forecast
minimization. The receiver proof [`delay_after_start`](../lean/Unisono/Bellman/Timing.lean)
uses this bound on issued commands (`canonical_levels_le`) to limit the
delay it accepts. This feeds the timing charge in
[`settledBetween_le_playback`](../lean/Unisono/Bellman/ProbePlayback.lean)
even if the sender keeps the same command indefinitely.

At 48 kHz the `Bellman latency` line gives these Float values for the
two profiles with positive latency weight and zero tracking weight.
The last column includes the playout tolerance, clock stretch and
interpolation period, before timestamp and clock estimation errors.

| Profile | M/w | Previous C | Grid limit C | Delay allowance |
|---|---:|---:|---:|---:|
| Monitor | 1,000 ms | 1,001.2 ms | 980 ms | 992.064 ms |
| Stage | 200 ms | 206 ms | 192.2 ms | 203.870 ms |

How much would a longer buffer have helped? Repeat the
[single-decision replay](#a-single-decision-before-the-long-hifi-gap)
at epoch 4 for seeds 0, 1 and 2. For Stage the next higher grid indices
were 15, 16 and 14. For Monitor they were 19, 20 and 15. Each increase
saved misses but raised total loss. On Stage seed 0 the move from
39.2 to 45 ms saved 39.17 misses per speaker-second while adding
957.92 units of latency cost. Moving instead to the ceiling of 192.2 ms
(index 31) saved 689.58 silent slots but added 611.71 skipped frames
per speaker-second. These are changes on one playback window. The
ceiling bounds the forecast choice and gives no guarantee of good
playback at the ceiling.

For synchronization the proof compares the raw choices with common
deadlines in two ways. In both, H bounds
the price of keeping the old schedule. It is the larger of the opening
price and the nonnegative jump price for increasing every command from
zero to C, including the reserve for future rounds.

First, raising all commands to their maximum can only decrease the
miss term. With a nonnegative target, the increase in latency and tracking
prices is at most b times the norm of the deviations from the sync
anchor. For a sync charge x² this gives x² ≤ bx/√s + H. Completing
the square gives x ≤ t + √(t² + H).

Second, give each speaker's raw deadline to the whole group in turn
and average the costs. The latency and tracking terms cancel because
every deadline occurs equally often. For each unordered pair, only the
speaker assigned an earlier deadline can pay a larger miss term.
The increase in its miss coefficient is at most one. This gives
the bound x² ≤ (R − 1) M/2 + netHoldCharge at each decision.
For the uniform command radius the net charge is bounded by H.
Here M is the nominal price per second at miss probability one.

```text
b = (c.latency + 2 × c.tracking × L) √(R (R − 1))
t = b / (2√s)
D = min(C/2, √(min((t + √(t² + H))², (R − 1) M/2 + H) / (2s)))   for s > 0.
```

For s = 0 use D = C/2. Two levels at distance d contribute at least
d²/2 to the sum of squared deviations from any common anchor. The
descent limiter preserves the larger of the raw and previous diameter
bounds. Induction therefore puts every coordinated command in an
interval of radius D, including after a switch. On each source frame
the proof uses the midpoint of the commands in effect for that frame.
The receivers need no access to this midpoint.

The actual grid further restricts D. If unequal proposals have maximum
y = Gᵢ, [`proposal_split`](../lean/Unisono/Bellman/Coordination.lean)
requires s (Gᵢ − Gᵢ₋₁) ≤ 2 (R − 1) (c.latency + 2 c.tracking y).
Let b₀ be the largest such y, or zero for an empty set.
When `preservesSplit` verifies that rounding a partial rise preserves
agreement or keeps both deadlines within [0,b₀], use min(D,b₀/2).
The strict agreement test sets D to zero.

Let τ(t) be the sender clock and g = lqrGateFrac × syncErrGate.
For a played frame captured at time c₀, the [receiver proof](../lean/Unisono/Solutions/Adaptive/UnifiedTightOutDevL2.lean)
`unifiedTightSolution_playTime_sender` finds an endpoint o of the
first covering pair. Its command is ℓⱼ. Write eⱼ for the sum of the
endpoint clock and timestamp errors in sender seconds. Then

```text
|t_play − o| ≤ P
|τ(o) − τ(c₀) − ℓⱼ| ≤ eⱼ + g.
```

Take the midpoint a in sender seconds. All speakers share the same
true time u with τ(u) = τ(c₀) + a. Since |ℓⱼ − a| ≤ D, the inverse
clock bound gives |t_play − u| ≤ exp(κ) eⱼ + J(D), where

```text
J(d) = exp(κ) (d + g) + P
Gₗ = min(G, J(C))
B = min((Gₗ + P)/2, J(D)).
```

For latency, use a = 0 and the full command limit C. This gives
Gₗ after taking the smaller of the two delay bounds. For sync, a
second possible center is c₀ + (Gₗ − P)/2 because no crossing can
precede capture by more than P. The proof uses one center for the
whole group. If all commands agree, J(0) still pays for the gate and
interpolation. The common delay itself contributes no sync error,
even when the sender clock rate varies.

Local speakers can play before the first coordinated command. The
absolute guard covers that finite prefix with radius (G + P)/2.
Its extra charge vanishes in the duration-weighted long-run average.

There is another common center. Interpolation can put a crossing at
most P seconds before capture, even when the receiver's clock estimate
is very early. Let Sⱼ be the sum of the network and slope allowances
in `clockTerms`. The fixed part of the clock error can extend the late
end of the interval by at most exp(κ) maxⱼ Sⱼ. The interval starts at
−P and has half-width A. Its midpoint relative to capture is A − P.

```text
A = (Gₗ + P + exp(κ) maxⱼ Sⱼ) / 2
Hⱼ = max(A, B + dⱼ)
Wⱼ = exp(κ) timingFrameRms(cfg, params, j, 1, 0).
```

Wⱼ pays for drift and timestamps. The maximum in Hⱼ preserves the
allowance B + dⱼ already used to cover skipped source frames below.
Both centers bound the synchronization cost on each frame, even if
only some speakers play it. Taking the smaller squared distance for
each speaker separately would allow different centers and could
understate the variance. The proof compares the two group totals.

The separate frame calculation in the [shared kernel](../lean/Unisono/Bellman/Kernel.lean)
uses these terms, with each mean taken over all speakers.

| Weight | Charge before weighting |
|---|---|
| Sync | min(mean of (B + Eⱼ)², mean of (Hⱼ + Wⱼ)²) |
| Latency | mean of Gₗ + Eⱼ |
| Tracking | mean of (Dⱼ + Eⱼ)² |

For tracking, center the interval [−P, G] at m = (G − P)/2 and write
a = (G + P)/2 for its half-length. The greatest distance from the
target T to either endpoint is a + |m − T|. Cap the second term at a.
If T exceeds G the fourth-moment tail above pays for the excess.
The [capture proof](../lean/Unisono/Bellman/Capture.lean) integrates
the squared deviation at each actual capture time using the moments
μ and ν of the switched target, with μ = E[T] and ν = E[T²].

```text
Dₜ = a + exp(κ) √((m − μ)² + ν − μ²).
```

Clock stretch bounds the rate of frames and their durations. Only the
random part of this radius pays for that conversion. The time average
of the constant a needs no conversion. The RMS triangle inequality
then adds the reading error Eⱼ without assuming that the target,
delivery and clock errors are independent.

The [output proof](../lean/Unisono/Bellman/Output.lean) separates muted
output slots from source frames skipped on resumption. A charged skip
lies strictly between consecutive played positions separated by at
least two samples. No continuous interpolation step can cover this
frame at that speaker. The proof counts these frames only up to the
last position played before the scoring horizon.

Write V = rate × exp(κ) for the maximum sample rate. A source frame
lasts at least 1/V seconds, so a rate of V × c.missed on an uncovered
frame pays for one skip. Reserve enough of Sⱼ for the sync charge alone
to cover a skip when possible. If c.sync is zero retain all of Sⱼ.

```text
Zⱼ = min(Sⱼ, √(V × c.missed / c.sync))   when c.sync > 0
Lⱼ = Sⱼ − Zⱼ.
```

For a path with round-trip floor T and directional fraction f, both
one-way delays are at least T × (1/2 − |f − 1/2|). Every accepted
exchange therefore permits the following deduction in clock units.

```text
d = min(Lⱼ, exp(−κ) T (1/2 − |f − 1/2|))
Sⱼ² − (Sⱼ − d)² = (2 Sⱼ − d) d.
```

Let a be `splitCap` and G the independent standard Gaussian draw for
the directional split. The spread of the log odds can depend on T,
but it is at most a. For q = exp(−a |G| / 2),
[the smaller fraction](../lean/Unisono/Solutions/Adaptive/UnifiedTightStatic.lean)
is therefore at least q²/(1 + q²) on every path. Cauchy–Schwarz gives
a lower bound on its mean of (E q)²/(1 + E q²).

[`foldedLaplace_bounds`](../lean/Unisono/Bellman/Forward.lean) bounds
M(t) = E exp(−t |G|) = 2 exp(t²/2) Φ(−t) for t ≥ 0. In the outer tails
the exponential cancels against the density factor in the Gaussian
tail bounds before numerical evaluation. Write M₋ and M₊ for the
lower and upper estimates at CDF resolution n. The
[shared kernel](../lean/Unisono/Bellman/Kernel.lean) keeps the stronger
of the moment estimate and the RMS estimate.

```text
s = max(0, 1/2 − √splitMomentCap(a), M₋(a/2)² / (1 + M₊(a)))
J(b) = admittedRttMeanLower(π, b, n) + b longRttMass(π, b, n)
m(x) = exp(−κ) J(2x) s.
```

Only the lower estimate q²/(1 + q²) needs to be independent of T.
It is at most half, so at cap x ≥ 0 even a path with T > 2x contributes
the capped RTT 2x to the product. Both J and m vanish at a zero cap.

Write D for the deduction before clipping. For each path, twice the
integral of min(x, D) from 0 to Lⱼ equals (2 Lⱼ − d) d. Add 2 Zⱼ d
to recover the squared error saved. The trapezoid sum underestimates
the integral because the integrand is concave. All coefficients of
the clipped means are nonnegative, so each mean can be replaced by
m(x). Retain the original single chord if its estimate is larger.

```text
h = Lⱼ / (n + 1)
A = h ∑_{k=0}^n (m(k h) + m((k+1) h))
C = max((Sⱼ + Zⱼ) m(Lⱼ), 2 Zⱼ m(Lⱼ) + A).
```

[`clockArea_bounds` and `clockSaving_le`](../lean/Unisono/Bellman/Forward.lean)
bound the integration loss for exact clipped delays by h²/4 and prove
that C bounds the expected saving from below. The h²/4 term covers
only discretization. The RTT tail and split estimates have their own
slack.

A second calculation uses the same directional fraction with the first
two moments of T below the clipping point. Let F(x) = (2 Sⱼ − d) d
with d = min(Lⱼ, x). Concavity gives F(u T/2) ≥ u F(T/2) for 0 ≤ u ≤ 1.
At each fixed RTT the expected value of the multiplier
u = 2 exp(−κ) (1/2 − |f − 1/2|) is at least ρ = 2 exp(−κ) s.
Both the grid C and the moment estimate below are lower bounds on
ρ E[F(T/2)]. For b = 2 Lⱼ, F(T/2) equals Sⱼ T − T²/4 up to b and
K = Lⱼ (Sⱼ + Zⱼ) above b. Write p(t) for the lower bound on Pr(T > t)
and g for the admission ceiling on base RTT.

```text
M = max(0, Sⱼ admittedRttMeanLower(π,b,n) − truncatedRttSqUpper(π,b,n)/4 + K p(b))
D = max(C, ρ M) + (1 − ρ) K p(g)
Qⱼ = √max(Zⱼ², Sⱼ² − D).
```

When Lⱼ = 0 the kernel returns zero saving. On a route with T > g
the receiver cannot play, so the proof may deduct all of K and still
keep Zⱼ for skips. The directional term already uses up to ρ K on
that route. Adding just (1 − ρ) K prevents double counting even when
b and g coincide. [`gatedClockSaving_le`](../lean/Unisono/Bellman/Forward.lean)
integrates this inequality over the full prior.
[The timing proof](../lean/Unisono/Bellman/Timing.lean) checks admission
at each actual played endpoint. It uses Qⱼ for command-based
synchronization, the separate latency charge and tracking. When tracking
is free the joint calculation can set the final bound independently of Qⱼ.

For the 48 kHz HiFi example the Float evaluation gives 283.045 ms²
from the grid, 292.706 ms² from moments and 1.428 ms² from excluded
routes. This reduces Qⱼ from 102.597 to 102.543 ms. With the
[relative clock moments](#clock-correction-on-played-frames), the long-run upper
bound from admission is 657,693.83 cost units/s. This remains a **coarse finiteness
bound**. The controller receives no physical delay data and its actions
are unchanged.

There is little room left in this deduction. On admitted routes d ≤ T/2
and on excluded routes d = Lⱼ. The RMS of the retained allowance is at
least its mean. Thus even exact integration of the same allowance
would give at least

```text
max(Zⱼ, Sⱼ − E[T 1{T ≤ g}]/2 − Lⱼ Pr(T > g)).
```

With the [admitted RTT estimate](../lean/Unisono/Bellman/ProbePropagation.lean)
of 4.623332 ms and the gate probability cap of 0.000475193, the HiFi
limit is about 101.62 ms. This arithmetic describes a limitation of
the allowance. Actual clock errors can be much smaller. The
[probe calculation](#pricing-the-receivers-clock-correction) can
use fresh exchanges on the frames that actually play.

For a candidate tracking radius with deterministic minimum x, the
timing allowance on an uncovered frame is at least Mⱼ(x).

```text
dⱼ = exp(κ) Zⱼ
Mⱼ(x) = c.sync (B + dⱼ)² + c.latency (Gₗ + dⱼ) + c.tracking (x + dⱼ)².
```

Use Dⱼ = Dₜ with minimum xⱼ = a only if Dₜ < G + P and Mⱼ(a) covers
V × c.missed. Otherwise keep Dⱼ = xⱼ = G + P. This choice can reduce
the tracking charge without increasing the skip supplement.

For the output rate write m = c.missed and q = c.roughness.
Both comparisons price the same output samples.
The first charges the full speed range for any continuous step.
The second uses the [continuous-playback estimate](#wander-and-playback-roughness)
and reserves a jump charge for a pair of plays followed by a mute.
If step k ends just before the mute at k+2, neither k+1 nor k+2
can start the next continuous step. The elapsed time between step
midpoints is at least 3/V, so the jump costs at most J/3.

```text
J = q V ((1+u) exp(2κ) − (1−u) exp(−2κ))²
outputPrice = max(m, J)
runPrice = max(m, (m + J/3)/3)
controllerOutputRate = min(V × outputPrice, V × runPrice + q × smoothRoughRate)
separate skip supplement = meanⱼ max(0, V × c.missed − Mⱼ(xⱼ)).
```

The two terms in `runPrice` come from constant muting and repeating
play/play/mute. Summing the Bellman inequality around each cycle
cancels the potential. Conversely, a potential on adjacent pairs
satisfies the inequality at this price for every transition.
`runPrice_le_of_feasible` characterizes the least uniform price of
this envelope. The actual controller need never repeat those cycles.

`skipRemainder_le_iff` characterizes the smallest nonnegative addition
to Mⱼ(xⱼ) that covers a skip. This comparison is made separately for each
speaker before averaging or taking expectations.

### Pricing sync and latency together

A speaker that plays at the late end of the interval can have high
latency. If every speaker plays at that same time, sync costs zero.
The joint calculation uses a single reference time for the group to
account for this dependence.

For s > 0 let δ = w/(2s), where s and w are the sync and latency
weights. Write y for a crossing's time relative to the midpoint A − P
above. Its actual latency is A + y − P. Since y ≥ −A, even the positive
part of that latency is at most A + y. Moving the reference time later
by δ gives the identity proved by `timingShift_cost`.

```text
s (y − δ)² + w (A + y) = s y² + w A + s δ².
```

The proof bounds the pairwise sync cost by the mean squared deviation
from this common reference, including when only some speakers play.
Each speaker has a width h ≥ A that bounds its offset by −A ≤ y ≤ h.
After startup, the RMS of h is at most Hⱼ + Wⱼ. Charging s h²
therefore leaves a fixed supplement for played frames.
On a skip the same charge pays at least s A² toward the miss price.

```text
supplement = max(w A + s δ², V × c.missed − s A²)
joint frame rate = s meanⱼ (Hⱼ + Wⱼ)² + supplement
                   + c.tracking meanⱼ (Dⱼ + Eⱼ)².
```

[`crossingPremium_covers`](../lean/Unisono/Bellman/Timing.lean) proves
the two cases used in the end-to-end bound.
`crossingPremium_le_of_covers` proves that no other fixed shift can
reduce this supplement while covering every such interval and skip.
The proof tests earlier shifts at y = h = max(A, δ) and later shifts
at y = −A and h = A. This comparison uses a relaxed latency and can
include intervals the controller never realizes.

`timingFrameRate` takes the cheaper of the two full frame calculations.
The separate calculation includes its skip supplement. When s = 0 only
the separate calculation applies.

### Crediting covered frames

The earlier `controllerOutputRate` prices output slots without using
the coverage of the source. A continuous pair advances by less than
two samples. It can cover at most two integer source positions.
At time T, every frame captured before T − Dₘₐₓ has either gone
unplayed forever or belongs to a pair starting before T. Here Dₘₐₓ
is the controller's hard latency cap. Write v = rate × exp(−κ) for
the minimum capture rate. For each speaker the proof obtains

```text
v (T − Dₘₐₓ) ≤ unplayed frames captured before T
                 + 2 × continuous pairs starting before T.
```

An allowance of 2b per pair therefore lets us deduct v b per second
from the output charge if each skipped frame can pay m + b. The
finite-time bound also pays b exp(−2κ) + b v Dₘₐₓ for rounding and
frames still awaiting playback. This term vanishes after division by
T in the long-run comparison.

At fixed slot prices, the continuous loop limits b in both calculations.
The play/play/mute cycle also limits it in the run calculation.
[`creditPotential_feasible` and `le_crossingCredit_of_feasible`](../lean/Unisono/Bellman/Output.lean)
give the largest credits a potential on adjacent play states can pay
when each pair must allow for two crossings. This is a property of
the transition inequalities. Real playback can have fewer crossings.

```text
b₀ = (outputPrice − J) / 2
b₁ = min(runPrice, 3 runPrice − (m + J/3)) / 2
M = min(minⱼ Mⱼ(xⱼ), s A² + crossingPremium)
room = max(0, M − V m) / V
pairRate = min(V × outputPrice − v min(b₀, room),
               V × runPrice + q × smoothRoughRate − v min(b₁, room)).
```

Here `crossingPremium` is the joint supplement above, evaluated with
zero shift when s = 0. Taking the minimum over speakers and both
comparisons ensures the existing skip charges cover repayment.

The third calculation uses the speed bound u. A continuous run of n
steps advances by at most (1 + u)n frames. Its closed interval contains
at most (1 + u)n + 1 integers. For example, the steps from 0 to 1 and
from 1 to 2 cover three distinct frames. The proof assigns the shared
endpoint 1 to the second step. Rounding errors cancel at interior
positions, leaving one extra frame to charge when a run ends.

For credit b, continuous play now pays (1 + u)b per step. The shortest
interrupted run with a covered frame pays (2 + u)b over its three slots.
Taking the largest cycle mean gives

```text
P(b) = max(m, (m + J/3 + (2 + u)b)/3, (1 + u)b)
B = m
E = m + J/3
δ = v/V = exp(−2κ)
b* = min(B/(1 + u), max(0, 3B − E)/(2 + u))   if 3δ < 2 + u
     max(B/(1 + u), E/(1 + 2u))               otherwise
b₂ = min(b*, room)
creditedOutputRate = min(pairRate, V × P(b₂) + q × smoothRoughRate − v b₂).
```

The slope of the interrupted cycle after discount is (2 + u)/3 − δ.
When it is positive, the minimum occurs where a rising cost first
reaches B, or at zero if already above B. Otherwise continuous play
must catch up with both of the other costs. Either endpoint works
when the slope is zero.

[`creditedSlot_advance_isLeast`](../lean/Unisono/Bellman/Output.lean)
shows that b₂ minimizes the discounted charge for this accounting rule
over credits in [0, room] and potentials on adjacent play flags.
It allows cycles that the actual controller may never repeat.
[`billed_outputs_with_credit_le`](../lean/Unisono/Bellman/Output.lean)
uses the actual controller without assuming a delivery fraction.
`timingRate` adds this reduced output charge, `timingFrameRate` and
the tracking tail at z = G² once each.

[`receiverDebit_limsup_outputs_le`](../lean/Unisono/Bellman/Receiver.lean)
uses the uniform charge for a coarse bound on newly settled receiver
losses in `betweenLoss`. The price `V × (m + outputPrice)` includes a
separate worst-case allowance for skipped frames. The estimate stays
finite even with arbitrarily many handovers. Its size alone cannot
certify savings over silence.

### Pricing muted outputs

Let K count outputs in a speaker's prefix and N count silent slots.
[`Gap.missed_eq`](../lean/Unisono/Bellman/Output.lean) counts exactly
N misses plus any additional skipped or repeated source frames on
played outputs. `Gap.missed_aligned` proves the weighted miss cost is
exactly M × N for every placement of silent slots when every played
position is its output index plus a common offset. Here M is the miss
price. The receiver moves strictly forward, so only extra skips can
add misses. Write S for these extra skips.
[`Restart.serviceCost_eq_mutes_add_skips`](../lean/Unisono/Bellman/Restart.lean)
gives the mean of `M(N + S)` over speakers at every cutoff. A gap
already in progress at the cutoff needs no estimate of its duration.

Let ρ be the sample rate, κ the physical log-rate bound and u the
speed bound. For a nonempty play history,
[`Restart.advance_le`](../lean/Unisono/Bellman/Restart.lean) gives

`S + (1−u)(K−N−1) ≤ last played position`.

The implemented receiver advances at least 1−u even when a device
erases intervening commands. Each skipped frame consumes additional
source advance. The native evaluator checks the whole-frame consequence
on the prefix including warm-up and excluding drain. The proof uses
capture and output clocks over the same physical interval. After
averaging, skips per speaker-second cost at most

`Mδ + M(1−u)μ`, where `δ = ρ(exp(κ) − (1−u)exp(−κ))`.

Here μ is the limsup of expected muted slots per speaker-second and
J is the weighted speed-change bound `stepPrice`. A mute can affect the
last continuous step before it. The change in speed spans at least
three device periods. At most one such change straddles the cutoff,
so [`rough_mutes_le`](../lean/Unisono/Bellman/Output.lean) allows
`J/3` at the boundary. That allowance and the integrable startup
offset add zero to the long-run rate.

[`controller_le_coverageRate`](../lean/Unisono/Bellman/Timing.lean)
bounds the controller cost under the full prior by `B + Pμ`, with

    B = Mδ + target overflow + sync + latency + tracking + smooth roughness
    P = M + J/3 + M(1−u).

The frame charge here has no extra payment for unplayed source frames.
Roughness on uninterrupted triples retains its separate bound.
[`savings_of_coverage`](../lean/Unisono/Bellman/Timing.lean) requires
`B + Pμ < Mρ exp(−κ)`. This is a sufficient condition. No nonempty
region has yet been certified. A sample mean cannot discharge it.

#### What the receiver can forecast

Before each command, `CommandRisk` reads one of two probabilities of
commanding mute, selected by the preceding command. It updates only
that entry after the decision. Let N̂ be the sum of these predictions
per speaker-second, taking the limsup of the expected rate. The time
cutoff selects which predictions count. The predictor never sees
that cutoff or the future device mask.

[`Restart.prediction_prefix`](../lean/Unisono/Bellman/Restart.lean)
bounds the absolute count discrepancy by `commandMass + 1` slots for
every prefix. This controls the mean count even when individual
predictions are poor. Let E be the speaker mean of the sum of
[deadline failure rates](#from-issued-plays-to-earned-credit) over
all offsets of the device block. An erased play adds a mute beyond
those already commanded. Consequently `N̂ ≤ μ ≤ N̂ + E`, with the fixed
discrepancy vanishing in the limit.

[`controller_le_commandPrediction`](../lean/Unisono/Bellman/Timing.lean)
gives the full cost bound `B + P(N̂ + E)`. This accounts for the price
of missing each output and the allowances for source skips and changes
of speed. The mean number of commanded mutes under the full prior
remains open.

### Limiting forward jumps

Let u be the fractional speed limit, β the nonnegative part of
`jumpRefill` and B the sample rate times `maxLat`. The receiver starts
with B frames of reserve at its first command. This allows an immediate
reduction by a full latency horizon. The configured refill rate controls
how quickly the receiver can repeat such a jump. The replay uses the
maximum relative drift of two clocks for β. The proof allows any β.

At the last commanded position x, let b be the remaining reserve.
After n elapsed output slots the usual ceiling is H = x + (1+u)n.
The first candidate is unchanged. A retry toward a target beyond H
can reach at most H + b + βn. A retry toward an earlier position keeps
the existing lag limit. After issuing y the receiver stores

    b′ = min(B, b + βn − max(0, y − H)).

If it issues nothing, it keeps the last index and balance. The next
decision counts the elapsed interval once. Exhausting the reserve may
leave the only playable position out of reach. This is a constraint
on the decision. Every resulting silent output still costs one miss.

[`Pace.skips_le`](../lean/Unisono/Bellman/Pace.lean) proves the following
bounds for the implemented receiver. Let K count output slots and S the
additional skipped frames on outputs that play.

    max(0, y − x − n) + b′ ≤ b + (u + β)n
    S ≤ B + (u + β)K

The first inequality composes across any sequence of commands
erased by the device because the positive part of a sum is at most
the sum of the positive parts. The integer skip on the resulting
audible edge is bounded by that positive part. The balances cancel on
successive edges. B is paid once per speaker over the entire prefix.

`Pace.skipRate_le` takes the mean over the full prior and the
long-run rate. The initial reserve drops out. The independent limit
from total source advance gives an additional ceiling of one stream.
With V the fastest sample rate and M the miss price, extra skips
cost at most `L = M V min(1, u + β)` per second. At the replay settings
of 48 kHz, u = 1/1200 and β = exp(2κ) − 1, the Float evaluation is
88.07 extra frames per second. This theoretical ceiling covers extra
skips alone. Observed miss rates also include silent slots.

[`Pace.skips_le_limit`](../lean/Unisono/Bellman/Pace.lean) also
uses P, the count of outputs that play the source. The total number
of misses is K − P + S. For any prefix,

    S ≤ B + βK + u min(K, K − P + S).

To see why S occurs on both sides, consider a play with s extra
skips after n elapsed slots. The reserve calculation bounds both
s + b′ and u n + b′ by b + (u + β)n. The second inequality follows
from b′ ≤ b + βn. Both survive joining advances across erased
commands. For any 0 ≤ w ≤ u, charge s + w(1 − s) to this play.
When s = 0, w ≤ u n suffices. Otherwise s is an integer at least
one, so the charge is at most s. The first play costs at most w.
Summing gives

    S + w(P − S) ≤ B + (u + β)K.

Taking w = 0 and w = u gives the minimum above. Counting only silent
slots in the second branch could understate the bound. At u = 1/4,
playing positions 0 and 5 four slots apart can skip one extra frame
even with zero reserve and refill. Three silent slots would supply
only 3/4 of a frame. The total of four misses supplies one frame.
There is no charge for how many times playback stopped.

Write N = K − P for silent outputs. Moving uS to the left gives

    (1 − u) S ≤ B + βK + uN.

[`CleanWindows.skipPrefix_le_refill`](../lean/Unisono/Bellman/CleanWindows.lean)
applies this to each speaker after device erasures. For any fixed
u < 1, the initial cost MB/(1 − u) vanishes on division by the
horizon. `skipRate_le_refill` therefore bounds the expected long-run
skip cost, given the silent slot rate μ, by

    F(μ) = M(βV + uμ)/(1 − u).

The proof uses the upper clock rate V for the refill and the actual
mute rate for the speed allowance. When u + β ≤ 1, u > 0 and M > 0, F(μ) is
smaller than L exactly when μ < V(1 − u − β). The minimum retains L
if the refill estimate is unhelpful. The same inequalities hold for
arbitrary topology and symbolic weights under the full prior.

### Skips from requested positions

The receiver may jump toward a fresh target after a gap if the first
candidate fails its guard. Bounding every such jump by the normal
speed limit would miss these skips. [`commandPosition_played`](../lean/Unisono/Bellman/Commands.lean)
proves that the delivered trace is exactly the local command trace
with late requests erased.

For successive requested positions x and y with d silent commands
between them, write `v = y − x − 1 − d`. The shared kernel charges

    q = max(max(0, floor(v)), v − u).

If both positions reach the device, the first argument is the actual
extra skip count. The excess in q is less than `1 − u` frames.
[`Restart.commandSkip_zero`](../lean/Unisono/Bellman/Restart.lean)
gives zero for any ordinary step advancing at most `1 + u`.

Erasing a position joins adjacent advances before rounding. For example,
at slots 0, 1 and 3 request positions 0, 1.25 and 4 with `u = 0.25`.
The charges are 0 and 0.5. If the device erases slot 1, the remaining
jump skips one extra frame after accounting for the two silent slots.
Reserving u only once would miss part of the cost.

Each edge leaves at most u of its forward advance unpaid. A chain
with n erased positions has n + 1 edges, at most 2n for n positive.
[`Restart.skips_le_advances`](../lean/Unisono/Bellman/Restart.lean) proves
on every prefix that actual skips are at most the sum of q plus
`2u` per erased play. The proof carries the unused allowance across
callbacks. There is no terminal payment per block.

Within a block, the request time is fixed and the output deadlines
increase. [`Callback.closed_start`](../lean/Unisono/Bellman/FirstLate.lean)
shows that a run of late slots can only start at the first slot of a
block. [`Restart.skips_le_edges`](../lean/Unisono/Bellman/Restart.lean)
reserves u per late slot plus u for the first late slot of each affected
block. A silent command in a late prefix preserves the reserve for the
next edge. This estimate and the per-erased-play check above both hold
for every prefix, including a cutoff in the middle of a block.

Write Q for the long-run rate of the expected sum of Mq per speaker,
E for the late slot rate limit and B₀ for the first-slot rate limit.
Under the full prior `Restart.skipRate_le_positions` bounds the skip
cost by `Q + uM(E + B₀)`. The first deadline contributes one summand
to E, so B₀ ≤ E. `Restart.positionBudget_le` proves that this allowance
never exceeds the previous `Q + 2uME`. On the evaluator's 240-frame
blocks, E is 41.433822 slots/s and B₀ is 0.183888 blocks/s. At the
eight profile settings this reduces the device correction from
0.069056 to 0.034681 cost units/s. The expectation Q is still open.

[`CleanWindows.excess_le_budget`](../lean/Unisono/Bellman/CleanWindows.lean)
uses the following upper bound on the settled service term of the
Bellman comparison against every admissible competitor.

    M N̂ + min(Mδ + M(1−u)μ, Q + uM(E + B₀), L, F(μ))

The compulsory device cost is common to the competitors. The other
decisions, timing errors and roughness retain their own terms.
The third term L removes the need for an estimate of Q when using
the forward jump allowance. The expected mute rate remains open.

### Combining coverage with the change of playback speed

For absolute cost, restore the compulsory callback charge once.
Write T for the [settled timing bound](#pricing-the-receivers-clock-correction).
It takes the smaller of the probe bound and the first-cover estimate,
which can use the relative timing of speakers on shared frames.
The probe bound itself is capped by the analytic admission allowance Tₐ.
The same T applies to the settled Bellman comparison above.
Write A for `carriedRoughRate`, M for the price of one missed sample and
δ for the capture deficit in frames per second used in the skip
bound. Here δ concerns skipped frames. The regulator's pace limit
is already included in A.

[`CleanWindows.controller_le_predictions`](../lean/Unisono/Bellman/CleanWindows.lean)
proves the following per-second bound under the full prior. All four
terms inside the minimum bound the same extra skipped samples.

```text
J ≤ T + c.roughness × A + M N̂ + M E
     + min(Mδ + M(1−u)(N̂ + E), Q + uM(E + B₀), L, F(N̂ + E))
```

The proof uses the receiver's actual history of proposed mutes and
issued positions. It allows correlation with device erasures.
`controller_le_receiver_estimates` replaces T with the larger bound
from timing estimates and clock uncertainty. The evaluator's
`carried receiver` row substitutes finite runs for the unknown means.
It includes only runs with the full prefix available.

`controller_le_carried_forecast` instead uses the analytic timing
allowance and the clock-based skip allowance. Then only N̂ remains
unknown. The coefficient of N̂ is M(2−u). The first M pays for an
output slot, and M(1−u) covers the possible loss of source advance.
The physical speed-change cost is independent of the number of gaps
in this bound. The sufficient condition in
`below_silence_of_carried_forecast` still requires an upper bound
on the prediction rate.

`controller_le_jump_forecast` uses L in place of the clock estimate.
The coefficient of N̂ falls to M. With the analytic timing bound Tₐ
the fixed cost in the evaluator's `jump-limited command budget` is

    D = Tₐ + c.roughness × A + L + M E.

`controller_le_refill_forecast` replaces L with F(N̂ + E). The
`refill command budget` includes F(E) in the fixed cost and charges
M/(1 − u) per predicted silent slot. At the same replay settings,
the skip allowance alone becomes 48.122656 + 0.000834028 N̂ units/s.
For equal weights the sufficient upper limit on N̂ rises from
47,817.949 to 47,818.013 slots/s. For all seven listening profiles
the fixed cost still exceeds silence. Neither calculation proves a
full-prior bound on N̂ sufficient to exclude silence.

For a direct comparison with silence, let C be the liminf of expected
issued play credit per second, averaged over speakers. Each issued play
earns M before device erasures. `issuedCreditRate_eq_predicted` proves
that subtracting the two-state predictor's expected mute bill from
the silence bill at each horizon yields the same limiting credit.
This identity concerns totals. It gives no per-slot calibration guarantee.

`margin_of_issued_credit` bounds sustained savings from below by
`max(0, C − D)` in the positive-part convention of `margin`. It uses
the same physical cutoff on both sides, so the difference between the
fast and slow clock rates does not enter as another charge.
`margin_of_predictions` strengthens this comparison by replacing
Tₐ with T and L with the minimum of all four skip bounds above.
`issuedAllowance_le_jump` proves this threshold
cannot increase. The first-cover timing rate, prediction rate and
issued advances are full-prior quantities. Substituting measured
window values only gives a diagnostic.

`below_silence_of_issued_credit` would exclude silence if C > D.
The missing result is a full-prior lower bound on C. When D already
exceeds the maximum value of all slots, the timing or other fixed
allowances must also improve. No listening-weight region has yet
been certified.

### Sharing the timing allowance

A speaker incurs no sync, latency or tracking cost on a source frame
it never plays. [`unplayed_bounds`](../lean/Unisono/Bellman/Output.lean)
relates the number N of such frames captured before time t to the
number P of played outputs and the number S of additional skips up to t.
For the slowest clock rate v and the hard latency cap H it gives

    v(t − H) ≤ N + (1 + u)(P + 1)
    S ≤ N.

The extra play covers a crossing that straddles t. Fractional progress
cancels between adjacent steps, so the proof needs this allowance only
once per speaker. H and the extra play vanish in the long-run rate.

[`unplayed_timing_bound`](../lean/Unisono/Bellman/Timing.lean) uses
one sync reference across the group. It allows a payment of M(q + b)
per uncovered frame within the timing bound Tₐ. Both shares must be
nonnegative, with `(1 + u)q ≤ 1`, `b ≤ 1` and `M V (q + b)` no larger
than any speaker's `timingBase`, where V is the fastest clock rate.
The q share uses the first inequality and the b share uses the second.
The sum restriction prevents spending the same allowance twice.

Write α = 1 − (1 + u)q for the fraction of each play's credit left
after allowing for source crossings. With L the cost limit on extra
skips and E the erasure rate bound from the previous section, set

    B = Tₐ + c.roughness × A + (1 − b)L
    Uₛ = M V + max(0, B − q M v).

For positive M, `splitUnplayed_spec` maximizes the deduction
q M v + b L within these share constraints. With M = 0 the evaluator
uses zero shares. The next calculation uses a different constraint
on q.

Keeping the play credit gives a different test.
`Coverage.margin_of_issued_credit` bounds the sustained savings in
the positive-part convention by at least

    max(0, q M v + α C − (B + α M E)).

This holds for every feasible split. The split minimizing the absolute
bound may leave α = 0 and lose all sensitivity to the issued play rate.
Setting both shares to zero recovers the earlier test C > D.
A positive full-prior lower bound on C remains open.

### Using the same plays for skips and timing

Write J for the initial reserve in [the skip bound](#limiting-forward-jumps)
and keep M as the price of a miss. Rearranging the bound at w = u gives

    (1 − u)S + u P ≤ J + (u + β)K.

Pay b of each skip from the unused timing allowance, using S ≤ N.
Set λ = (1 − b)/(1 − u). Multiplying the last inequality by λ
leaves λ u of additional credit for each play. The feasible shares
now satisfy

    q ≥ 0,    0 ≤ b ≤ 1,    (1 + u)q ≤ 1 + λ u,
    M V (q + b) ≤ timingBaseⱼ   for every speaker j.

At the same horizon and on the same trajectory, the two bounds give

    q v t + S ≤ P + (q + b)N + λ(u + β)K + λ J + q(vH + 1 + u).

The last two terms occur once per speaker. They disappear after
division by t in the long-run average. The timing bound covers
M(q + b)N, and the value of the P plays cancels the P on the right.
[`Coverage.controller_le_jointUpper`](../lean/Unisono/Bellman/Coverage.lean)
therefore gives the following upper bound under the full prior.

    U_joint = M V + max(0, Tₐ + c.roughness × A + M V λ(u + β) − q M v).

[`skipShares`](../lean/Unisono/Bellman/Kernel.lean) tries to use
both the timing budget and the play credit in full. It clips b to
the available budget and q to both limits. `skipShares_spec` proves
feasibility. The choice need not minimize the resulting bound.
`Coverage.controller_le_evaluated` uses the minimum of this result,
Uₛ and the three earlier bounds. `Coverage.allLosses_le` applies
the same minimum to the Bellman losses after subtracting the device
floor. `Coverage.silence_le_evaluated` proves that the minimum is
still a **coarse finiteness bound** for every weight vector.

For the 48 kHz HiFi replay, the Float `Bellman joint skips` row gives
q ≈ 0.999695 and b ≈ 0.366902. The joint upper bound falls from
657,719.04 to 657,693.83 cost units/s. The reduction is 21.67 units/s
for Live and Smooth and zero for the other five profiles. These
figures describe bounds on the same controller. The separate test
for positive service savings still needs a full-prior estimate of
the remaining receiver, probe and clock costs.

### Clock updates across a rotation

The sender uses the current half immediately and retains the preceding
fresh half. The [timestamp witnesses](../lean/Unisono/Solutions/Adaptive/UnifiedSyncConcentration.lean)
follow the smaller delay in each direction, with ties going to the earlier
half. Only a projection of the stored state changes. The original
windows rotate as before, so a minimum cannot perpetually refresh itself.

The following checks use the native Lean evaluator and the synthetic
`--proof-prior`. The score window is 12 seconds with `--history 0`
and three seconds of drain. Compare the same commands at `e44b33f`.
On cold seed 0, the RMS difference in playback times fell on all
eight profiles. Silent output counts stayed the same. Video skipped
2,021 source frames, up from 1,389. Its weighted cost still fell
from 5,063.69 to 4,974.23 units/s. LipSync and Stage cost more.

For warmed HiFi, the nine selected seeds are 0, 1, 3, 16, 29, 36,
45, 52 and 55. The warm-up lasts 40 seconds. Pair RMS pools the
squared errors using the duration heard by both speakers. The two
rows use the same 10,367,910 output slots across speakers.

| HiFi replay | Silent output samples | Skipped source frames | Pair RMS in ms | Mean cost/s |
|---|---:|---:|---:|---:|
| `e44b33f` | 80,414 | 63 | 3.368 | 713.81 |
| Current | 80,409 | 63 | 3.175 | 698.22 |

Cost rose on seeds 3, 29, 45 and 52. On seed 0 alone, 77,233
output samples were silent. Across the nine draws, the receiver
lacked audio at the candidate positions on 77,836 silent slots.
The device deadline had already passed on 1,550 slots and timing
checks ruled out another 1,023. None lacked a fresh clock estimate.
An empty candidate position can result from the buffering schedule,
capture timing or delivery.

Holding earlier decisions fixed, `SlotChoice` found a play with
zero immediate misses on 22 silent slots. Even [changing the full
playback history](#changing-the-playback-history) while retaining
the same offers could save at most 132 open slots, 2,272 slots
blocked by earlier commands and 63 skips. That is at most **2,467
of 80,472 misses**. Improving the rest requires changing what audio
or timing options are available, or avoiding late callbacks.
These selected histories cannot determine the expected loss or
the optimality gap.

A separate stress replay isolates the [propagation gate](#misses-from-the-propagation-gate).

```sh
lean/.lake/build/bin/unified-eval --proof-prior --profile HiFi --runs 1 \
  --seed 14 --net-tilt 3 --transit-us 2000000 --warm 40 --history 0 \
  --seconds 12 --drain 3 --windows
```

Speaker 0 stayed silent for 575,999 of 575,999 samples under
both rules. The sender rejected 2,400 of 4,800 eligible offers.
For all 2,400 refusals the route's 433.26 ms base round trip alone
exceeded the 205.18 ms ceiling. `AdmissionOffers.declinedLongPath`
tests the [ceiling including the clock correction](../lean/Unisono/Solutions/Adaptive/UnifiedBoundKernel.lean).
A smaller delay can still fail because of queueing or uncertainty
about drift. The other speaker played throughout the new window.
There was no shared playback on which to measure synchronization.
The tilt changes the sampling distribution and the 2 s transit
allowance is an input to the analysis. The raw counts here are
for that single trajectory.

### Which probes cover playback

A probe that arrived in time to send a header need not be the one
the receiver uses. [The playback proof](../lean/Unisono/Bellman/ProbePlayback.lean)
starts with the clock record at the actual callback. Its reference
reading is at most the sender clock at output, by causality. It is
at most Aⱼ sender seconds older, by the receiver's fence. This holds
for both output samples used to interpolate a source frame.

Write W for the sender window, F for the fence age, f for the
nominal sample rate and E for the maximum clock rate. A fresh
header uses an observation interval P₀ = max(W/4, min(W/2, F)).
At playback, the two directional minima already cover an entire
half-window. Any reply strictly inside it bounds their sum.
[`offset_le`](../lean/Unisono/Bellman/ProbeGrid.lean) therefore allows
a test of any length P between P₀ and W/2 at the right end of that
half-window, starting with the very first valid update. The maximum age of
each individual pong remains W/4.

Choose an integer shift N and a positive error margin h. Let G be the latency
guard in physical seconds and Lⱼ the hard remote latency cap.
[The shared kernel](../lean/Unisono/Bellman/PlaybackKernel.lean)
uses the following requirements on every remote speaker.

    E²/f + Aⱼ + P − W ≤ N/(f E²)
    E² N/f + E(G + h) ≤ W ≤ E Lⱼ + Aⱼ

The first inequality places the rightmost P seconds of the selected
half-window inside the probe history for frame i when pricing frame
i + N. The new edge always uses the latest half-window. We can
therefore move the left endpoint of the search forward by W/2,
leaving span = W + F with the same N. The second inequality
covers the other end of the history whenever the guard's reading
error is at most h. A larger error costs at most its square divided
by h² in units of a failed history. The same N applies on every path,
so reindexing changes the duration of a frame by a factor at most E².
The first N frames contribute zero to the long-run average.

The second inequality also gives a tighter right endpoint. Put

    D(h) = E² N/f + E(G + h).

When the guard error is at most h, the reference cannot be later
than the sender reading at capture i plus D(h). An exchange interval
needed at that reference ends by the same time. For a deadline d,
write w(d) for the sender time reserved for one attempt. The number
of candidate slots in the [exposure calculation](../lean/Unisono/Bellman/ProbeExposure.lean)
is therefore

    floor((span + min(W, D(h))) / w(d)) + 1.

A failed open interval now provides floor(P / w(d)) − 1 disjoint
attempts on this lattice. The subtraction accounts for the unknown
alignment. The proof uses the same P for the absence of a timely
reply, the number of attempts, the queue and packet charges and
the remaining physical obstructions. Extending P can reduce how much
a given number of blocked attempts costs. It also increases the
required shift N and can therefore increase the number of slots
where a blockage could occur.

Here `span` is the lookback W + F before capture. Shortening the
future part reduces the number of chances for a pause or a failed
exchange to affect playback. It increases the price of guard errors
larger than h. The guard includes clock uncertainty as well as device
timestamp errors. The proof retains the full physical delay window
for packet releases and regime changes. It never conditions the
prior on the guard passing.

Choose a nonempty list of feasible exchange deadlines. At speaker j
let aⱼᵢ be the squared clock radius for a reply meeting deadline i,
including the clock-rate conversion. Append the squared radius at
the admission cap as the last value. Let Δⱼᵢ = max(0, aⱼ,ᵢ₊₁ − aⱼᵢ).
If the first test fails but the second succeeds, aⱼ₁ + Δⱼ₁ covers
the error. Inductively, paying Δⱼᵢ for each failure reaches the
radius of the first success or the cap if every test fails.
Repeated or decreasing deadlines give no refund. The proof allows
different shifts, margins and packet tests at different deadlines.

For a margin hᵢ, let tⱼ bound the RMS error of the guard reading.
`playback_gap_rate` charges route exposure Rⱼᵢ for the static
propagation tail, packet marks, queues, interfaces, beacons and
retries. Jⱼᵢ covers the remaining two-way delay. The timestamp
error is measured on the playback grid. Only the shifted histories
need the E² conversion.

    m₀ = meanⱼ [aⱼ₁ + Σᵢ Δⱼᵢ (tⱼ²/hᵢ² + E² (Rⱼᵢ + Jⱼᵢ))]

The last test at each speaker can use the [directional propagation
deduction](#pricing-the-playback-guard). Let s be the admission radius
and z the radius at the last deadline, both in sender seconds. Write
g for this test's static RTT cutoff. On a path with base RTT above g,
the previous calculation charged the entire final increment
Δ = E²(s² − z²). If the shorter direction accounts for u sender
seconds, the clock width is at most s − u. Cap u at s − z to keep
the full reserve z. On paths above both g and the admission limit
playback is impossible, so the entire increment can be removed there.

The squared saving before clock conversion is (2s − u)u. Let S be
the lower bound from `gatedClockSaving` over **all** paths, using the
larger of g and the admission limit for exclusion. On a route with
base round trip t ≤ g, u ≤ t/2. Its saving is therefore at most s t.
Write M(g) for an upper bound on E[t 1{t ≤ g}] under the full prior.
Subtracting s M(g) from S leaves a lower bound for the long routes,
without assuming independent directional delays or conditioning on
playback.

[`Transit.gatedRttMean_bound`](../lean/Unisono/Bellman/TransitMoments.lean)
uses the same round trip both as the weight and in the cutoff test.
In the model t = m exp(a X + b Z + d N). The RTT hyperprior supplies
the scale m, slope a and log standard deviation d. X is the larger
endpoint score, Z the shared route draw and N the independent RTT
innovation. The route coefficient b equals a times the route loading.
Weighting by
exp(b Z + d N) multiplies the integral by exp((b² + d²)/2) and
moves the cutoff to g exp(−b² − d²). The existing `gatedMoment`
then prices exp(a X) at that smaller cutoff, including the order
of the endpoints. [`shortTrip_bound`](../lean/Unisono/Bellman/ProbePlayback.lean)
takes the smaller of this estimate and g times the upper probability
of passing. Neither calculation divides by the probability of passing.

Let T denote the `routeTail` upper bound above g. In m₀ replace the
static part Δ E² T of the last term by the following expression.

    max(0, Δ T − E² max(0, S − s M(g)))

[`finalCharge_rate`](../lean/Unisono/Bellman/ProbePlayback.lean)
uses the same static cost at every frame on a given path. Hence the
shift of capture durations costs no extra factor E² for this part.
All earlier tests retain their original prices. This credits the
shorter direction at most once even if every deadline fails.
`finalLayer_le` proves the replacement cannot increase the charge
at any speaker for any admissible plan. Write m for the resulting
mean over speakers.

    synchronization charge ≤ c.sync × (√ProbeGrid.base + √m)²

[`playback_width_bound`](../lean/Unisono/Bellman/ProbePlayback.lean)
keeps each speaker's moment mⱼ before averaging. The deadline proof
bounds the full clock width at the selected crossing. Applying the
listener-count discount here would lose the error on frames heard by
one speaker alone. Those frames still incur latency and tracking costs.

Let Dⱼ be the RMS allowance for drift and device readings with zero
fixed clock error. Let L be `latencySeconds` and Tⱼ be `trackingRadius`.
[`playbackCharges`](../lean/Unisono/Bellman/PlaybackKernel.lean) uses

    eⱼ = min(lateRmsⱼ, Dⱼ + √mⱼ)
    latency charge ≤ c.latency × meanⱼ (L + eⱼ)
    tracking charge ≤ c.tracking × meanⱼ (Tⱼ + eⱼ)² + target tail

For each speaker the proof measures the positive excess of the actual
delay above the smaller of the guard and the command envelope, with
the usual finite startup allowance. Missing crossings have zero excess.
Both the admission calculation and the probe calculation bound the RMS
of this same measurable quantity, so the smaller estimate is valid.
The triangle inequality handles dependence between clock, device and
target errors. The startup contribution vanishes in the long-run rate.
The fourth-moment target tail and the credit for unplayed frames stay
unchanged.

[`PrefixCharge`](../lean/Unisono/Bellman/ProbePrice.lean) bounds the
accumulated cost up to each horizon by a measurable function of the
world. For the delay term this is an integral over physical time.
The startup charge ends a fixed time after the first handover.
The proof does not assume that a reply ever arrives.
This lets the proof sum over speakers and deadlines before taking
the expectation, even if choosing a particular reply or time inside
a frame would present a measurability problem. The tests can share
the same failed packets. Every finite list has zero long-run startup
cost.

The proof reserves aⱼ₁ even when the speaker misses the frame. In that
case the actual clock contribution is zero. If c.sync × aⱼ₁ covers
the rate needed for the previous section's M(q + b) credit for each
speaker, `reserved_timing_bound` pays both costs on the same prefix.
This condition can fail, for example when a local speaker has zero
clock radius. The previous bound remains available in that case.

`controller_le_playback` takes the smaller of the previous bound and
the new joint price. `playback_losses_le` carries that change through
to the sum of Bellman losses above the device floor. The shift, margin
and packet budgets are proof inputs only. `silence_le_playback` proves
the result remains a **coarse finiteness bound**. To show positive
savings still requires quantitative control of actual playback.

[`settledBetween_le_playback`](../lean/Unisono/Bellman/ProbePlayback.lean)
applies the timing estimate to the part of `betweenLoss` settled at
successive handovers. It takes the smallest of the existing settled
rate, the full cost bound and the following sum.

    reservedTimingRate((mⱼ)ⱼ) + c.roughness × Pace.roughRate + serviceExcessRate

The last term charges misses and extra skips above the compulsory
callback cost. The inequality holds for any number of handovers per
horizon because the settled costs telescope before taking the limit.
`excess_le_playback` carries that estimate into the comparison with
every admissible policy. It leaves `remainingDecisions`, including
sender choices and the reoptimized continuation, in the comparison.
The numerical value of the service excess is still open.

The evaluator tries P₀ and W/2, keeping the cheaper feasible sequence.
For each length it considers the entire feasible deadline grid subject
to the reserve test. At each deadline it subdivides the available
margin using the existing probability grid and keeps the original
margin as a candidate. It also considers the same retry probability
ceilings as the header calculation. A ceiling reduces the price on
ordinary paths and adds a charge for exceeding it during the release
window. The uncapped test remains available. For use before another
deadline it selects a test by the mean price per unit increment,
including the guard error. It also prices the same candidates as
a final deadline, including the propagation deduction. It then
works backwards, retaining the sequence with the lowest mean clock
moment starting at each deadline. An earlier test only needs the next
deadline and the remaining charges. The evaluator computes eⱼ for
the selected sequence. The search can miss a sequence with a higher
mean clock moment and lower combined timing cost. A single deadline is
always a candidate. This search makes no claim of a best possible
packet test or an optimal playback decision. The `playback exposure`
rows break down the best single test for the chosen length by speaker.
The `playback margins`
row gives the margin and the restricted and full slot counts at
each deadline in the chosen sequence.

The native Lean evaluation with `--proof-prior --profile HiFi`
at 48 kHz uses P = 7.5 seconds for playback. It shifts the capture
anchor by 409,968 frames. The best single deadline is
68.571 ms, with 43 attempts. Its route and delay
allowances are 0.61367 and 0.07401. At the 2.143 ms RTT cutoff,
the two-leg route contribution has a first-moment bound of 0.188 ms
and a root-second-moment bound of 0.667 ms. Both include the
probability of passing the cutoff. At this same cutoff, the upper
bound on the contribution of short routes to the mean base RTT
falls from 1.244449 ms to 0.487743 ms. Both estimates bound the
same prior integral with zero contribution above the cutoff.

The chosen sequence now ends at 148.571 ms. It saves 19,336.32
units/s relative to the single deadline. Per-speaker timing saves
another 7.21 units/s. Synchronization still accounts for 475,377.81
units/s. The deadlines belong to the proof. The controller uses
the same probe and playback rules throughout.

The first U column uses `bbda2aa`. The second uses M(g) on the last
deadline and reruns the same search over proof parameters.
U and the comparator floor F are in cost units/s. S is the lower
bound on the cost of silence. The ratios use the second U.

| Profile | U before | U now | F | U/F | 2U/S |
|---|---:|---:|---:|---:|---:|
| Unit | 48,112.21 | 48,112.21 | 0.01566458 | 3,071,401.4 | 2.0057 |
| HiFi | 483,003.33 | 475,935.87 | 0.2756456 | 1,726,622.6 | 19.8406 |
| Live | 458,983.55 | 455,534.84 | 31.32914 | 14,540.3 | 18.9901 |
| LipSync | 709,750.05 | 706,127.23 | 0.5248962 | 1,345,270.3 | 29.4367 |
| Monitor | 557,239.75 | 553,685.57 | 751.0672 | 737.2 | 23.0818 |
| Video | 42,310,892.92 | 42,281,186.93 | 3.343772 | 12,644,757.1 | 1,762.5972 |
| Smooth | 458,991.70 | 455,542.98 | 31.32914 | 14,540.5 | 18.9905 |
| Stage | 355,910.97 | 355,910.97 | 3697.559 | 96.3 | 14.8370 |

For Stage, the playback deadlines do not improve on `timing U`.
Unit has no feasible list under the reserve test.
All eight estimates are **coarse finiteness bounds**.
No weights can exclude silence with this upper bound.
The numerical values use Float and no simulated oracle.

### Counting service from request inputs

The receiver can carry its last position through many silent callbacks.
The [scan](../lean/Unisono/Bellman/Service.lean) bounds what it can do
without looking at the positions or speeds it chose. At each slot it uses
the actual local timestamps, synchronization checks, schedule and cache.
[`Position.service_guard`](../lean/Unisono/Bellman/Positions.lean) proves
that the union of the resulting intervals is exactly the set of positions
that pass the guard, before imposing motion constraints. The old schedule
ends strictly before the switch frame.

Write f = 1 + u and v = f + max(0, jumpRefill), in frames per output
slot. At slot k let y be the requested target. The scan keeps a range
of positions x for each previous slot i through running extrema. It
never reads the receiver's actual choice. When no previous position
is possible, test just y.

**First attempt.** Across all earlier positions take l = min(x − f i)
and h = max x. Test whether one current guard band contains the interval

    [min(y, l + f k − 2u), max(y, h + f)]

with a nonnegative lower endpoint. With a play in the previous slot,
the regulator can advance by any amount from f − 2u to f. After a gap,
the first attempt clips y between x + f and x + f(k − i). In both
cases the tested interval contains the first candidate. A successful
test guarantees a play at k, even if k − 1 already earned credit.

When y itself passes, intersect the current bands with this interval
before updating the extrema. This is safe even if the first attempt
fails. A retry from below y can advance toward it. If the first
attempt could reach y and still failed, the minimum restart position
must already exceed y, and the retry cannot fall below that minimum.
When y fails, retain the full bands.

**Retry.** At the beginning of each uncredited interval, freeze
l′ = min(x − v i) and h′ = max x over all earlier positions. From the
second slot of that interval onward, also test the band

    [min(y, l′ + v k), max(y, h′ + f)].

If no command has played in this interval, the previous position
predates the interval. The minimum restart position is at most h′ + f.
If the first attempt falls short of the tested band, the retry can reach
at least min(y, l′ + v k) using only the refill since the last play.
Success guarantees at least one play somewhere in the interval.

Either success earns just one credit. Close the interval and start
again at k + 1. [`Pace.offer_run`](../lean/Unisono/Bellman/Pace.lean)
links this argument to the receiver's state across callbacks.

**Using the feedback law.** The speed limit alone allows the position
to drift by u every slot forever. For gain 0 < g ≤ 1, let v be the last
speed offset from nominal and put

    q = (1 − g) / g,     z = x + q v,     d = q u,     w = g / (2 − g).

Then |z − x| ≤ d. Without clipping, a consecutive play at target y
updates this coordinate to (1 − w)(z + 1) + w(y + q v).
Since (1 − w)u = 2wd, the next coordinate lies between
min(y − 3d, z + 1 + u) and max(y + 3d, z + 1 − u). The proof of
`Feedback.regulated` shows that both the change limit and the speed
limit preserve these bounds.

At slot k, [`PaceEnvelope`](../lean/Unisono/Bellman/Kernel.lean) keeps
a lower bound l on z + (k − i − 1)f and an upper bound h on z for
any last command at slot i. Save the preceding upper bound r as well.
The interval for the first candidate in the z coordinate is

    [min(y − 3d, l + f), max(y + 3d, h + 1 − u, r + f)].

Omit r + f if no older play is possible. It covers the minimum forward
step after a gap. Before any possible play use [y, y]. Expand by d on
each side to enclose positions. If one guard band contains this entire
nonnegative interval, `Service.forcedAt_command` guarantees an issued
play at k. For a target advancing one frame per slot from startup with
enough guard room, the required margin stays within 4d on each side.
Past motion can require more room after a change of target.

A silent command keeps the old memory. For a play, use the predicted
coordinate interval if the target passed, including on retry. Otherwise
start with the guard expanded by d. If h′ is the predicted upper
endpoint, cap the new coordinate at max(d, h′). The ordinary step,
the minimum step on restart and the target itself all respect h′.
Clamping a negative position to zero can leave a velocity contribution
of at most d. This keeps a distant band of cached audio from widening
the prediction after a rejected target. Outside 0 < g ≤ 1 this test
earns no credit.

**Using saved jump allowance.** A target can move forward far enough
that the first attempt fails even though a retry must pass.
[`RestartReach`](../lean/Unisono/Bellman/Kernel.lean) keeps the same
upper position H from the first test. It tracks separate lower bounds
for possible last commands at i = k − 1 and at i < k − 1. Let a and b be lower
bounds on z in the first case and z + (k − i − 1)f in the second.
The receiver can spend saved balance to move forward. A frame spent
also advances the position by a frame. With saved balance s and
nonnegative refill ρ per slot, keep a lower bound P on their sum
including refill through the preceding slot.

    P ≤ x + max(0, s) + (k − i − 1)ρ.

Test the target itself for a first play. For each possible case,
require one guard band to cover the corresponding interval with a
nonnegative left endpoint. The two cases may use different bands.

    Consecutive    [min(y − 3d, a + f) − d, H]
    After a gap    [min(y, max(b + f − d, P + ρ + 2f)), H]

The ordinary ceiling after a gap is at least b + f − d. If it falls
short of the band it also falls short of y. The second attempt can
reach at least min(y, P + ρ + 2f), because the elapsed time covers
at least two steps.

For a command at position Y, the debit is the positive part of
Y − x − (k − i)f. Before capping the new balance, the sum of position
and balance therefore increases by at least min(Y − x, (k − i)f)
plus refill. Both steps are at least 1 − u. Advance P by ρ and add
1 − u when neither case can withhold a command. To account for the
cap, take the minimum with the lowest guard position plus the cap
when the guard has any positions. Use just this latter bound for a
first play. This avoids deducting a possible jump again after each
failed request.

Only a case that failed its test can keep the old command through a
silent slot. Its lower bound advances by f. A new command uses the
larger of the lowest guard position less d and the following bound.
Start with min(y − 3d, a + f, b + f), omitting unavailable terms.
If the target fails and a restart after a gap is possible, also
include y − lagFrames − d in the minimum. The receiver can retry
earlier audio then, with the stored speed offset.
`Service.Feedback.forced` proves these checks from the actual
receiver update, including when a previous command was later erased
by the device. Count a slot once if either test succeeds.

**Comparing offers across time.** The first attempt admits a simpler
sufficient test. Take f = 1 + u and s = max(1 − u, f/2). The upper
endpoint of the test has to cover the adjacent step 1 − u and the
minimum restart step f across a gap of at least two slots.

At slot i, form a pair (aᵢ, bᵢ) from the receiver's offer.

* Ignore all offers before the first target that fits its own guard.
  At that first target use (yᵢ, yᵢ). A first play has zero speed offset.
* At a later target that fits, use (yᵢ − 3d, yᵢ + 3d).
* If the target fails, take the extremes of the available bands and
  extend them by d on each side. Omit the pair for empty bands.

At k, start with [yₖ − 3d, yₖ + 3d]. For each i < k with a pair,
let Nᵢₖ count targets that failed their own guard strictly between
i and k. Take the minimum of the current left endpoint and each
Lᵢ, and the maximum of the current right endpoint and each Hᵢ.

    Lᵢ = aᵢ + f(k − i)
    Hᵢ = bᵢ + s(k − i) − (2s − f) Nᵢₖ

Expand by another d on each side. A single guard band must cover
the whole nonnegative interval, respecting a strict switch boundary.

[`Service.Cone.travel_eq`](../lean/Unisono/Bellman/Service.lean)
proves the formula for the upper advance. When a target fails, any
new play is already covered by that offer's own pair. The old upper
endpoint only needs to advance by f − s, since the next test adds s
and their sum covers a restart. Each rejection therefore saves
2s − f = max(1 − 3u, 0) frames of allowance, even if the receiver
played another position.

`Cone.forces_iff` proves that two running extrema implement the
comparisons exactly over the reals. The empty state records that no
target has passed. `Cone.clear_forces` proves by induction that this
test implies the primary feedback guarantee, including restarts from
an older position. The times, estimates and buffer contents can all
be dependent under the joint prior. The test gives up the extra
plays certified only by the retry.

**Recovery between forced slots.** At the start m of an interval,
[`RestartSeries`](../lean/Unisono/Bellman/Kernel.lean) saves the feedback
bounds. Let L be the larger of l and the minimum of the available
lower bounds a and b. With no earlier command in the interval, the
last command at i < m still has the same position, velocity and saved
balance. At k > m the receiver will try a restart. Write n = k − m + 1.
Then k − i ≥ n. If a previous command is possible, test the band

    [min(y, max(L + n f − d, P + n(f + ρ))), max(y, h + d + f)].

The ordinary ceiling x + (k − i)f is at least L + n f − d. Adding
available jump balance raises it to at least P + n(f + ρ). The
minimum restart position x + f is at most h + d + f. Together these
bounds put either the ordinary attempt or the retry inside the band.
The target itself handles startup. If the saved bounds rule out any
previous command, test only the target.

A successful test guarantees one command somewhere in [m, k]. There
may already have been a command before k. Each such success or forced
slot counts once and restarts the test from the global bounds at k + 1.
The proof maintains that the count never exceeds commands issued.
At equality the saved bounds still contain the current memory, since a
silent step preserves it. The evaluator starts a scored suffix with the
bounds after warm-up and zero credit.

**Combining the counts.** `Service.forced_le_intervals` keeps every
forced slot. The original position scan can overlap the feedback scan,
so take the larger count per speaker. `Service.intervals_le` bounds
this count by actual issued plays on every prefix. Let I be the
liminf per second of the lower integral of the count times M, averaged
over speakers under the full prior. Every speaker uses the same physical
cutoff. For every feasible split in the previous section,
`Service.controller_add_credit_le` proves

    J + q M v_slow + α I ≤ J_silence + B + α M E.

Here v_slow is the minimum clock rate in samples per second. The same
inequality holds with the device floor plus accumulated Bellman losses
in place of J. In the service component of `betweenLoss`, both policies
already pay the compulsory callback cost. Let C be the full rate of
issued credit before device erasure. `Service.service_add_credit_le`
therefore gives

    serviceExcessRate + C ≤ J_silence + L.

`Service.controller_add_issued_share_le` also allows C in place of I
in the controller comparison. The combined count gives I ≤ C.

**Timing from the receiver.** Let T be `Readout.probeRate`, which uses
the receiver's estimated spread, delay and tracking error at the first
crossing of each source frame. It includes probe and device uncertainty.
With A the speed-change bound, L the extra skip allowance and M E the
charge for late callbacks, `Service.controller_add_intervals_le` proves

    J + I ≤ J_silence + T + c.roughness × A + L + M E.

For each physical cutoff the actual played credit equals issued credit
less erasures. The proof first bounds erasures and integrates the prefix
costs. It then combines the liminf credit with the limsup cost.
`Service.controller_add_issued_le` keeps the full issued credit and
the matched timing errors before relaxing them to I and T.
`Service.allLosses_add_intervals_le` gives the same inequality with the
device floor plus accumulated Bellman losses in place of J.

`Service.settledBetween_le` takes the smaller of the earlier timing
bound and the matched timing rate, and adds roughness once across all
handovers. The remaining decisions still carry their own Bellman losses.

**Timing from both probe histories.** Let T′ be `Transit.scheduledTimingRate`,
the lower of the prices using [the pooled overlap](#when-both-probe-histories-leave-uncertainty)
and [the guard with the path mean](#the-sync-guard-and-the-path-mean).
[`Transit.settledBetween_add_feedback_le` and `controller_add_feedback_le`](../lean/Unisono/Bellman/Transit.lean)
give

    settled between-decision loss + I ≤ J_silence + T′ + c.roughness × A + L
    J + I ≤ J_silence + T′ + c.roughness × A + L + M E.

`Transit.excess_le_feedback` deducts I in the first inequality and
keeps the smaller of this cap and the previous settled rate. The initial,
sender and continuation losses remain in the comparison against every
admissible policy. `Transit.allLosses_add_feedback_le` applies the second
inequality to the device floor plus all accumulated decision losses.
The `pace envelope gain` row evaluates the required play rate with
both excess rates in T′ set to zero. This gives the most favorable
threshold for this calculation.

Let I₀ be `Service.coneRate`, using only the offers that pass the
test above. `coneRate_le` proves I₀ ≤ I by comparing the counts
at each speaker's actual cutoff, then taking the lower integrals and
the liminf. `Transit.settledBetween_add_cone_le`, `excess_le_cone` and
`controller_add_cone_le` give the corresponding comparisons with I₀.
A lower bound on I₀ still needs the likelihood of sufficient room
at a request given the earlier offers. In particular a finite replay
does not establish a positive long-run rate.

The receiver test beats silence if I exceeds T + c.roughness × A + L + M E.
This condition on prior moments remains open. The evaluator's
`service comparison /s` substitutes finite-window estimates of I and T.
A proof needs to control their expectations with the actual dependence
between requests, including long gaps without synchronization.

### From source blocks to issued commands

[`Supply.received_rate`](../lean/Unisono/Bellman/Supply.lean) counts
frames the transport eventually authorizes, including repairs. For
capture block size n, buffer length d in blocks and slowest capture
rate v, use the first max(0, floor(v t / n) − d) blocks at time t.
Every retained block there has been handed over by t. Rounding and the
buffer cost at most n(d + 1) frames once.

The time from the last sample of a block to overwrite is at least
((d − 1)n + 1) / (f exp κ), where f is the nominal rate and κ the log
clock bound. `overwriteRates` uses this lead in the callback tail and
host workload bounds. `Supply.overwrite_le` removes the initial queue
charge in the long-run limit. Add the original wire loss ceiling
`Exposure.analyticCap` to obtain D, in frames per second per speaker.
When fresh audio fits the bandwidth contract, the liminf expected
rate of eventual authorizations by source time is at least max(0, v − D).
This allows arbitrary delays. It does not bound missed samples.

For a timing-sensitive bound, consider the first position proposed by
the regulator before it tests the cache. `firstSourceRequest` uses the
actual previous command, pace and restart balance. A speed limit can
place this position in a different block from the target. Require the
block to be in the prefix above, already handed over and inside the
cache retention window. Test the position against just that block
with the actual clock, timestamp fence and schedule. This excludes
resampling windows that straddle two blocks.

`Supply.visible_forces` proves that when the transport has authorized
the block before the request step, the actual cache contains the
necessary interval and the receiver issues exactly the proposed position. The gross count G(t)
also accepts a missing block in that test if it was overwritten or the
original was lost. Intact late packets earn credit only on arrival.
Assign each slot to one block and cap its claims at n. Even a long stall
cannot spend the cost of the same lost block repeatedly.

`Supply.gross_le` bounds G(t) by issued commands plus all overwritten
frames in the prefix and original wire losses before t. Average over
speakers and take the liminf of the full-prior lower integral per
second to define G. The loss counts are measurable, so the debit can
pass through the lower integral even with dependent requests. Then

    C ≥ c.missed × max(0, G − D).

`Supply.controller_add_net_le`, `Supply.settledBetween_add_net_le` and
`Supply.allLosses_add_net_le` apply this credit to the expected controller
cost, the settled part of the Bellman loss and the device floor plus
all accumulated losses. These comparisons allow arbitrary bandwidth.
An unsent intact original needs actual visibility to count.

**Open term.** The gross rate G still depends on synchronization,
arrival order and the controller's position history.
`Supply.below_silence_of_gross` gives a sufficient inequality on G.
A finite `BlockClaims` trace cannot establish that inequality. The
visible and gross counts, and the separate service interval count,
can describe the same commands. Their credits cannot be added.

### Delivery by a finite deadline

[`Supply.Deadline.authorized_rate`](../lean/Unisono/Bellman/Supply.lean)
uses the same source prefix as `received_rate`. For speaker j choose
a transit budget τⱼ ≥ 0. Let g = exp(−κ) n / f be the minimum spacing
of capture blocks. Set the deadline to the true capture time of the
last sample in the block plus g + τⱼ. Only the analysis sees that time.

Charge FIFO spill if the callback before host pauses takes more than g
after capture. Otherwise the clipped callback time equals the true
pre-pause time. Sample the sender's pause queue there and the receiver's
pause queue at the deadline. If both are free, the receiver has
processed every packet reaching the kernel by that deadline, including
ties. This uses FIFO order even when a pause overlaps the packet's
arrival. `Exposure.Queue.hostGuard_clear` proves the implication.
An early handover leaves the unused part of g available for transport.

Let ℓ and j bound a host's mean work and starts per second.
[Both host calculations](#including-both-hosts) use the smaller of two
bounds on j from the same mixture of pause durations. The receiver
check is a fixed translate of the capture stamp. Its samples stay at
least g apart, so `capture_bound` charges ℓ/g + j per unit of capture
time. The sender's clipped callback can move across another arrival
and uses ℓ/g + 2j. Multiplying by n exp(2κ) converts each allowance to
frames per second. This argument allows dependence between the queues
and the capture clock.

Let H be the sum of the FIFO, sender and receiver rates in
`supplyHostRates`. Let K be the limsup expected rate in frames per
second of delivered originals reaching the receiver kernel after the
deadline. Average over speakers before taking the limit.
With sufficient bandwidth for fresh audio, the authorization rate
by the deadline is at least

    max(0, v − D − H − K).

D includes capture overwrites and all original losses. The allowances
can overlap, including when a repair meets the deadline. The source
prefix contains at most v t frames, where v = f exp(−κ). A persistent
path event of probability p therefore costs at most v p frames per
second, even when it influences which packets the controller sends.

For positive transit budgets, Lean gives two ways to bound K. Each
charges a static propagation allowance per remote speaker, averaged
over all speakers, plus a long-run rate of late delivered originals.
Local speakers have zero propagation allowance.

* `kernelRate_le_split` charges v times the upper probability of a
  base round trip above τⱼ. Add late originals on links whose base
  round trip fits τⱼ.
* `kernelRate_le_forward` charges v times the upper probability that
  base propagation from sender to speaker exceeds τⱼ. Add late originals
  whose forward propagation fits τⱼ, even on links with a long round trip.

[`forward_gt_prob_le`](../lean/Unisono/Bellman/Forward.lean) uses the same
propagation law as the comparator floor. Let T(x) bound the probability
of a base round trip above x. For any z ≥ 0 let q be the smaller of ½
and the Gaussian upper tail bound at z. With a equal to the population
cap on the split's log-odds spread, put b = τ(1 + exp(−a z)).
The bound on the forward probability is

    q T(τ) + (½ − q) T(b) + ½ T(2τ).

At a fixed draw of the hyperparameters, the signed split innovation
is standard normal. Up to τ neither direction can exceed the budget.
Up to b the forward direction can exceed it only when the innovation
is above z. Up to 2τ it requires a positive innovation. Above 2τ the
bound charges the whole mass. Integrating these bounds preserves the
dependence of the round trip and split spread on shared conditions.
The evaluator shows the sign bound at z = 0 and uses the mean absolute
standard normal innovation √(2/π) for the intermediate threshold.

`separateDebit` adds D and H to the minimum of v and the two **complete**
bounds on K. Their residuals differ by late packets with a short forward
path and a long round trip. A smaller static charge alone cannot establish
a smaller total.

#### Charging queues and delivery together

For a capture buffer holding at least two blocks,
[`kept_of_clear`](../lean/Unisono/Bellman/Supply.lean) rules out
overwrite when the capture FIFO and sender pause queue are clear.
The handover then occurs within g of the last captured sample.
Overwrite is at least one block **plus one sample** after that sample,
so even the fastest admissible capture clock leaves a strict margin.
With a single block of capacity, overwrite can follow after one sample.

The joint comparison uses three charges per speaker, in frames per
second, averaged over the deployment.

* For a remote speaker, Q pays for FIFO spill, the five queues used by
  the wire loss bound and the receiver host queue at the deadline.
  The five queues include the sender host, link pauses, outages,
  sender storms and shared channel storms. `deadlineQueueRate_eq`
  identifies this sum with `supplyQueueRate`. A local speaker uses H.
* For remote speakers, L pays v times `Exposure.background`. The
  [weighted packet identity](../lean/Unisono/Solutions/Adaptive/UnifiedTightErasure.lean)
  integrates the original loss on blocks outside the wire queue charge.
  Redrawing a packet's MAC and drop uniforms leaves those queues and
  the capture time unchanged. On those blocks the disruption term is
  zero. `quietLoss_rate` therefore needs only the background envelope
  on the deterministic source prefix. The packet index can still
  depend on earlier losses.
* F pays the one-way propagation allowance for remote speakers.

Let K₀ be the limsup expected rate of late delivered originals
with forward propagation within budget **and** no queue or spill charge.
The resulting `jointDebit` is Q + L + F + K₀. A busy queue can still
overlap another busy queue. The bound does remove the separate overwrite
charge, the second charge for the sender and FIFO, and late arrivals
already covered by the queue test. `quietLag_rate_le` bounds K₀ by the
previous forward residual. The evaluator's `QueueDeadline` reports
block counts over a window. Multiplying by the block size and dividing
by the duration gives frames per second for that speaker on the draw.

#### MAC stalls within the late originals

On blocks still counted by K₀, the true release time equals the clipped
capture callback. `Exposure.Queue.stall_at_release` shows that the MAC
queue can be tested there. Split these blocks according to whether that
queue is busy. Even a packet that succeeds on its own first attempt
can wait behind an earlier one.

For stall load cap c, logit intercept a, slope b, innovation standard
deviation σ and endpoint score variance V, `stallMoments` uses

    W = 2 c exp(a + (b² V + σ²)/2)
    J = W exp(d²/2) / m.

Here m and d are the median and log standard deviation of the stall
duration. The factor two covers the larger endpoint score. The two
stall phases each have half the total intensity and share the same
duration. The independent inverse duration contributes exp(d²/2)/m.
The [work and jump proof](../lean/Unisono/Solutions/Adaptive/UnifiedFullPriorDisturbances.lean)
integrates the regime draws and switch process over the full prior.

`stall_price_le` bounds exposed capacity by n exp(2κ) (W/g + 2J) per
remote speaker and zero locally. Write A for the speaker average.
`quietLag_le_stall_add_unblocked` gives K₀ ≤ A + K₁, where K₁ retains
only late originals on a free MAC queue. `Direct.fixedDebit_le_unblocked`
therefore bounds failed original capacity by Q + L + F + A + K₁.
This substitutes for K₀. Adding A on top of K₀ would charge the same
packets twice. The [direct calculation](#delivery-without-an-assumed-late-packet-rate)
below bounds the full failure rate without requiring a value for K₁.

#### Combining delivery bounds

`networkDebit` uses the smaller of `jointDebit` and `separateDebit`
when the device holds at least two capture blocks. Otherwise it uses
`separateDebit`. Under the fresh-audio bandwidth condition, for any
positive transit budgets, `authorized_network_rate` gives at least
max(0, v − networkDebit) frames per second at the application by
the deadline. This includes blocks the receiver may never request.

#### From delivered blocks to commands

Now let P be the liminf rate of first proposals passing the same
receiver tests as G, replacing the visibility test with a request
strictly after the deadline. A receipt at the deadline qualifies, but
a request then could precede its arrival event. `visible_of_timely`
places the block in the transport state at the request. Each block
can pay for at most n such slots. `offersAfter_le` gives P ≤ G + H + K,
so the credit available for the controller comparison is at least

    c.missed × max(0, P − D − H − K).

`settledBetween_le`, `controller_le` and `allLosses_le` apply that
credit to the settled loss between updates, the expected cost and
the device floor plus all Bellman losses. Write A for the probe,
timing, motion, skipped-frame and callback allowance in
`Supply.deliveryAllowance`. The sufficient test in
`Supply.Deadline.below_silence` is

    A + c.missed × (D + H + K) < c.missed × P.

The deadline calculation can replace D + H + K by `networkDebit`.
For the joint comparison, `offersAfter_le_commands` charges each failed
block at most n times. Otherwise the original reaches the receiver by
the cutoff and every counted proposal forces its own play command.

#### Credit at the request

With room for two capture blocks, a late original can still reach the
receiver before the slot that needs it. A repair can also make the
block available. For each speaker and source block count two sets of
first proposals over the same prefix of output slots, capping each at n.

* The mature count m uses the strict deadline test in P.
* The visible count b includes proposals for which the receiver already
  has the block at the request.

On the blocks in K₀, use b. On all other blocks, take max(m, b).
Adding the two would count some slots twice. Let O be the liminf of
the resulting expected rate, averaged over speakers. `request_assigned`
shows that outside the physical charges every counted slot has an
issued command for its block. The same slot cannot claim a second block.
The physical charges cover all n slots when necessary. Thus
`requestCredit_le` gives issued credit of at least

    C_request = c.missed × max(0, O − Q − L − F).

`offersAfter_le_opportunities` proves P ≤ O + K₀. Consequently this
credit is at least the former joint deadline credit, even if no repair
ever helps. `networkCredit` takes the larger of C_request and the
separate deadline credit. A single-block capture buffer keeps only
the separate credit. `deadline_le_networkCredit` and `networkCredit_le`
place the result between the earlier deadline guarantee and the
implemented receiver's issued-play credit.

`settledBetween_network_le` applies this credit between decisions.
`controller_network_timing_le` bounds the expected cost after adding
the credit by the cost of silence plus `networkAllowance`. This
allowance combines the smaller timing charge in `settledTiming` with
carried speed changes, skipped frames and late device callbacks.
For a buffer holding at least two blocks, `allLosses_request_le` gives

    device floor + limsup of all Bellman losses + C_request
        ≤ cost of silence + networkAllowance.

`below_silence_of_requests` therefore needs
`networkAllowance < C_request`. The analytic alternative
`below_silence_of_network` uses the stronger sufficient test
`CleanWindows.jumpAllowance < networkCredit`. Its timing charge uses
only the admission ceiling. `controller_network_le` and
`allLosses_network_le` give the corresponding cost and Bellman bounds.

**Open terms.** O depends on the receiver's actual history. The pair
and probe timing estimates also involve long-run expectations. Finite
window counts cannot establish either strict inequality for any region
of weights. In particular, the expected callback charge need not cover
the losses in any single window.

#### One failure per original

[`Direct.integral_failure_eq`](../lean/Unisono/Bellman/Direct.lean)
removes the sender's choice of packet index from the delivery probability.
Assume the bandwidth budget covers fresh originals. Count one failure if
the source overwrites a block or if handover and delivery to the receiver
application have not both happened by the cutoff. For a local speaker,
handover suffices. A repair can help the receiver even when the original
fails this test.

The sender can react to earlier packets. For a fixed original, partition
the integral by its selected packet index. Redrawing that packet's two
uniform and two exponential marks preserves the event that the sender
selected this index. Keep the clocks, queues, regime paths and handover
fixed. Integrating those four marks gives the same failure probability
at any fixed index, so the selection events sum out. This argument
neither assumes independent block failures nor gives equality on a trace.

Let D be the limsup of the expected failed frames per second, averaged
over speakers. Use the deterministic source prefix and count the block's
full size once per failed original, with the block number as packet index.
D depends only on the deployment, the population law and the deadlines.
The earlier single-block comparison uses max(m, b) on every block,
with m the mature count and b the visible count. When the original
succeeds, every mature proposal is visible. When it fails, the block cap
covers the entire possible shortfall.

#### Whole resampling windows

[`WindowService.ready`](../lean/Unisono/Bellman/WindowService.lean)
uses the actual incoming regulator memory. At each output, check the
ordinary candidate and any retry with the complete buffered intervals.
A cached success is equivalent to an issued command before any
device erasure. Count it once, even across block boundaries and even
when the source block lies beyond the conservative analysis prefix.

If neither attempt works, test each candidate x with all the blocks
its open resampling window needs. For lookahead a the first and last
required frame indices are

    max(0, floor(x) − (a − 1)),    ceil(x) + a − 1.

Retain the actual clock, timing and cache lifetime checks. Search both
attempts for a window already handed over with a missing block strictly
past its deadline in the source prefix. Use the first such block of the
first qualifying attempt. Only if neither attempt qualifies, search
both windows for an overdue block still waiting for capture handover.
A delay before the sender receives the block can itself miss a deadline.
[`WindowService.pending_deadline`](../lean/Unisono/Bellman/WindowService.lean)
checks the sender's handover count at the actual request. An assignment
identifies a real deadline failure. Fixing that one failure alone might
still leave the window incomplete.

`WindowService.prepared_covered` gives a sufficient test for a command
or a deadline assignment. Take the first position the regulator would
propose with an open guard, using its actual memory. Let i through j be
the inclusive block range that position needs. All of the following
must hold for this test.

* The proposed position passes the clock, fence and timing checks if
  the receiver has all of blocks i through j.
* The sender's handover count is at most i plus twice the cache capacity.
* Block j is in the source prefix and the request comes strictly after
  every deadline in the window.

If capture has yet to hand over j, the transport cannot have authorized
it. Otherwise a missing block in the window is an overdue witness. If
every block is authorized, the cache invariant keeps them all. Adjacent
blocks merge into a single interval by [`Supply.full_window`](../lean/Unisono/Bellman/Supply.lean),
so the receiver accepts the position. The test needs no hypothesis
about delivery success. Requests that pass can still exceed a block's
allowance when several slots depend on the same missing data.

Let dᵢ be the number of slots assigned to block i, n its frame count,
and A the number of cached successes. The two remaining counts are
X = Σᵢ max(0, dᵢ − n) and O, the number of withheld slots with no such
witness. [`WindowService.partition`](../lean/Unisono/Bellman/WindowService.lean)
proves the identity for every prefix of N output slots

    W = A + Σᵢ min(n, dᵢ)
    N = W + X + O.

`WindowService.deadlineOffers_le` proves that W includes at least the
previous single-block count on every trace. For P the liminf expected
rate of W, `Direct.service` and `Direct.earned_le` give

    issued credit ≥ C_direct = c.missed × max(0, P − D).

`Direct.single_le_earned` preserves the previous guarantee at the
same D. `Direct.joint_le_earned` also covers the earlier joint deadline
credit under its deployment conditions. The request comparison may
do better when late arrivals or repairs supply missing blocks. The
credits can overlap.

`Direct.settledBetween_le` applies the credit between decisions.
`Direct.controller_le` and `Direct.allLosses_le` give

    controller cost + C_direct ≤ silence cost + networkAllowance,
    device floor + limsup of all Bellman losses + C_direct
        ≤ silence cost + networkAllowance.

`Direct.below_silence` requires networkAllowance < C_direct. In a
finite replay, `DirectDeadline` takes the difference of the source
prefixes at the window endpoints. `WindowClaims` also counts requests
in the window for blocks handed over before it began. A replay can
stop before some requests occur. Those slots appear as `unseen`
and receive no credit. The proof counts complete prefixes. The
reported margin is an estimate, with no guarantee for that window.

#### Delivery without an assumed late packet rate

For at least two capture blocks, [`Transit.fixedDebit_le`](../lean/Unisono/Bellman/Transit.lean)
bounds D directly. For remote speaker j write Rⱼ for the base round
trip and τⱼ for the transit budget. When the forward share is at most
s and Rⱼ ≤ b, propagation takes at most s b. On a block with no queue,
spill or stall charge, the remaining delays must exceed τⱼ − s b for
a delivered original to be late. A local handover needs only the host
checks.

Let Tⱼ(b) bound the probability of Rⱼ > b. Use the smaller of the
[shared route correction](#misses-from-the-propagation-gate) and
the [strip bound](#gaussian-probability-along-the-cutoff) at each b.
Let Mⱼ(b) bound the mean of the remaining delays Y multiplied
by the indicator of Rⱼ ≤ b. Fix a direction draw with forward share
at most s and a positive cutoff b with s b < τⱼ. The initial bound
on the probability of exceeding the deadline is

    p₀ = Tⱼ(b) + Mⱼ(b) / (τⱼ − s b).

This reserves s b for propagation on *every* route below b.
[`Transit.leg_mean`](../lean/Unisono/Bellman/TransitMarks.lean)
recovers the extra time on shorter routes. For a reference a ≤ b,
the following charge covers τⱼ − s a whenever the packet is late.

    Rⱼ ≤ b      Y + s max(0, Rⱼ − a)
    Rⱼ > b      τⱼ − s a

Start at a₀ = b. Lowering a by Δ raises the charge by at most s Δ,
and only on routes with Rⱼ above the new reference. For N interior
thresholds, [`Transit.layerLeg`](../lean/Unisono/Bellman/Kernel.lean)
uses Δ = b / (N + 1) and the recurrence

    aᵢ₊₁ = aᵢ − Δ
    pᵢ₊₁ = ((τⱼ − s aᵢ) pᵢ + s Δ Tⱼ(aᵢ₊₁)) / (τⱼ − s aᵢ₊₁)
    Lⱼ(s,b) = min(1, p₀, …, pₙ).

The delay moment Mⱼ(b) enters once and always uses the original
cutoff b. This keeps correlations between route length, jitter and
retries. Each step bounds the same event, so taking the least price
is valid. At N = 0 only the initial bound and the probability cap
remain. The evaluator uses `--cdf-pairs` for N.

Orient the pair's standard normal draw X toward the receiver. If X ≤ z,
the forward share is at most s(z) = sigmoid(splitCap × max(0,z)).
The random spread can depend on Rⱼ. Fixing X also changes the arrival
time used to select receive jitter. `Transit.extraAt_mean` accounts
for the new arrival and integrates the mark selected at that time.

[`Transit.overrun_mean`](../lean/Unisono/Bellman/TransitDirection.lean)
integrates over X. Start with p = Lⱼ(1,b₀) and a = 0. Process the
list of cutoffs (z,b) from right to left. At each step set

    q = min(p, Lⱼ(s(z),b))
    a ← a + (p − q) × upper bound on Pr[X > z]
    p ← q.

Here a bounds the expected excess above p. The new bound q holds
on X ≤ z whenever the step reduces p. Outside that set, the excess
can grow by at most p − q. Thus dⱼ = p + a covers the entire prior
and never exceeds the initial bound, even if cutoffs are repeated.
Using the earlier speaker averages Q, L and A, the result in frames
per second is

    D ≤ D_transit = Q + L + A
        + v × (sum over remote j of dⱼ) / speaker count.

No separate one-way tail is needed.
[`Transit.means`](../lean/Unisono/Bellman/Kernel.lean)
computes Mⱼ from the interface, beacon, route, host jitter, link jitter
and retry terms. Let Z be the shared standard normal route draw.
Write base RTT as Q exp(u Z) and the directional amplitude as
A exp(t Z). Here u is the RTT slope times the route loading, and
t is the directional slope times its route loading. Q and A can
depend on each other. The pair (Q, A) is independent of Z.

For k = 1 or 2, completing the square in the density of Z gives

    E[1{RTT ≤ B} (A exp(t Z))ᵏ]
      = exp((k t)²/2) E[1{RTT ≤ B exp(−u k t)} Aᵏ].

[`unified_route_moment_shift`](../lean/Unisono/Solutions/Adaptive/UnifiedTightSyncDelay.lean)
proves this identity for every natural k. The sign of u t determines
which way the cutoff moves. The same
[`directionGate`](../lean/Unisono/Solutions/Adaptive/UnifiedBoundKernel.lean)
computes it in the proof and the evaluator. Each side is an integral
over the full prior, including the probability of admission.

For a link term with slope α, let X and Y be the independent standard
normal draws for the two hosts, and let σ be their private loading.
The link uses the larger host score. Weighting the first host by its
exponential shifts X by ασ. Under this weighting the probability that
the first host sets the score is Φ(ασ/√2), since X − Y has variance
two. With nonnegative RTT slope, the cutoff favors smaller X while
the comparison favors larger X. Holding the shared draws and Y fixed,
the joint probability is at most the product. Integrating over Y and
the shared draws gives the multiplier

    2 Φ(ασ/√2)

on the single-host moment with the cutoff. At zero tilt this is one.
[`lintegral_orderedCut_le`](../lean/Unisono/Solutions/Adaptive/UnifiedTightRttOrder.lean)
allows different coefficients in the delay and the cutoff.
With decreasing RTT the proof retains both marginal bounds, since
the two tests can favor the same direction. For the directional
packet term the proof also retains the unconditional order bound,
taking the smaller of the two estimates.

For nonnegative RTT slope β, [`Transit.orderedMoment_bound`](../lean/Unisono/Bellman/TransitOrder.lean)
also integrates the two tests together. Write b for the log cutoff
relative to the RTT median and ρ for the shared network loading.
The midpoint of the two endpoint log delays has standard deviation s.
It is independent of the normalized difference D = (X − Y)/√2.
Weighting the first host by its exponential shifts the midpoint by
βα(ρ² + σ²/2) and the difference by ασ/√2. With the original centered
coordinates, define

    t = b − βα(ρ² + σ²/2)
    z = −ασ/√2
    k = βσ/√2
    P(t,z) = ∫ over d ≥ z of Φ((t − k(d − z))/s) dΦ(d).

Here P(t,z) covers the first host winning and meeting the cutoff.
Exchanging the host labels gives the same integral for the other
winner in a link term. For a cost attached to the first host, keep
the first host's weight even when its peer wins. Reflecting D then
gives P(t,−z). The common exponential moment is E = exp(α²(ρ²+σ²)/2).

    link contribution ≤ 2 E P(t,z)
    host contribution ≤ E (P(t,z) + P(t,−z))

[`contrastSum`](../lean/Unisono/Bellman/Kernel.lean) starts with an upper
bound on Φ(t/s) over the entire winning side. At each positive distance
x from z, the midpoint pass probability beyond z+x is at most
Φ((t − kx)/s). Each decrease in the running cap earns that decrease
times a lower bound on the mass beyond z+x. The proof charges each
decrease once, even though the tails overlap. For `--cdf-pairs n`
with n positive, the 2n steps are spaced 1/√n apart. The remaining
tail keeps the last cap. At zero resolution the sum takes no credit.
The normal CDF bounds can still have slack outside the central range.

##### Gaussian probability along the cutoff

The upper staircase uses the favorable end of each interval. A second
calculation accounts for the slope inside each interval. Define L(z,a,h)
as a lower bound on the probability of D ≥ z and M ≤ a + h(D − z),
where D and M are independent standard normals. Use the same 2n
intervals of width 1/√n, with no credit outside the grid or at n = 0.

For an interval (l,u], let x and y be the two heights of the line,
m = min(x,y) and H = max(x,y). Write k for the horizontal coordinate
of the higher endpoint, u if x ≤ y and l otherwise. The lower
bound for this interval is

    q = ((l + u)² + 2k² + (x + y)² + 2m²) / 12
    lower(Φ(u) − Φ(l)) × lower(Φ(m))
    + exp(−q) / (2π) × (u−l)(H−m)/2.

The first term counts the rectangle below m. The second accounts
for the triangle with vertices (l,m), (u,m) and (k,H). Inside that
triangle put s = (d² + t²)/2. Its area average is
[`triangleExponent`](../lean/Unisono/Bellman/Kernel.lean), denoted by q.
The tangent bound exp(−s) ≥ exp(−q)(1 + q − s) integrates to the
area times exp(−q) because the integral of q − s vanishes. Lean
integrates the signed tangent vertically, then evaluates the resulting
cubic exactly. A flat line or zero width contributes zero triangle
area without a division by that area. The previous bound used the
largest s in the enclosing box, which is at least q.

[`normalStrips_lower`](../lean/Unisono/Bellman/TransitGaussian.lean)
proves the sum is valid with either sign of h. For the CDF difference,
subtract upper bounds on Φ(l) and Φ(−u) from one and clamp at zero.
[`stripCdfUpper`](../lean/Unisono/Bellman/Kernel.lean) also tests the
integrated Gaussian Taylor bounds out to x² ≤ n to reduce the loss
from subtracting nearby values. The proof is over the reals. The
native Float evaluation brackets the polynomial estimate with the
Gaussian ratio bounds and has no certified rounding error.

Reflection of M gives a second upper bound on each weighted contribution
through the same integral P. For an ordinary round trip there is no
tilt, and both orders have equal probability. The private score
difference has no atom at zero, so summing both lower bounds is safe.

    P(t,z) ≤ upper(Φ(−z)) − L(z,−t/s,k/s)
    Pr[Rⱼ > B] ≤ 1 − 2 L(0,log(B / RTT median)/s,−k/s)

[`Transit.routeTail_bound`](../lean/Unisono/Bellman/TransitOrder.lean)
proves the second inequality for every positive B and distinct pair of
hosts. It enters each propagation layer and the base delay charges for
probe timing and delivery. [`Transit.pair_score` and `Transit.host_score`](../lean/Unisono/Bellman/TransitMoments.lean)
use the best of the applicable marginal, staircase and reflected bounds
on the exponential moments. The result enters Mⱼ before integrating over
forward shares, so the delivery debit D and the settled part of
`betweenLoss` use the same cutoffs and resolution. This calculation
leaves open whether the receiver plays an available frame.

At the 7.5 ms fallback cutoff, the 48 kHz HiFi example with six CDF
pairs gives a Float tail bound of 0.144545, down from 0.151216 with
the minimum density in the box. The link and host jitter multipliers
are 2.025129 and 1.417510. Integrating over directions and including
the queue allowances gives D = 12,657.19 equivalent frames/s, down
from 12,811.02 at `9c8755a`. The route component of the mean delay
allowance falls from 193.66 to 149.54 µs. D bounds the debit for
original deliveries. The receiver may play from another block, use
a repair, or remain silent despite an available frame.

[`Transit.extra_mean`](../lean/Unisono/Bellman/TransitMarks.lean)
evaluates the regime and redraw indices at random times. Changing the
selected scale or level leaves its index fixed. In particular, the
receive jitter uses the actual arrival at the interface, which already
includes transmission jitter, routing, retries and packet jitter.
[`Bound.gauss`, `Bound.volatility` and `Bound.mark`](../lean/Unisono/Bellman/TransitMoments.lean)
then integrate one selected innovation at a time.

For a single packet, the delay multiplier depends on the path at
one time. [`Bound.modulate`](../lean/Unisono/Bellman/TransitMoments.lean)
checks that changing this path preserves the sampling time in units
of its own time scale, the round trip test, the amplitude and the
active volatility draw. At the receiver this includes proving that
the receive jitter path cannot affect arrival at the interface, even
if the regime switches in transit. [`QueueModulation.sampled`](../lean/Unisono/Solutions/Adaptive/UnifiedQueueModulation.lean)
then gives a standard normal G independent of those observations.
The same path can affect many packets. The proof sums expectations
without assuming the packets are independent.

Both the shared and directional route fluctuations multiply their
amplitudes by (1 + tanh G)/2. Each factor has mean 1/2 by symmetry.
The route jump has a separate clock and keeps its full mean.

For send, receive, link and packet jitter, let v = sigmoid(μ + σ Z)
with Z the selected standard normal volatility draw. Averaging the
exponential at G and −G gives cosh(v tanh G). For |x| ≤ 1 the power
series bounds cosh(x) − 1 by (cosh(1) − 1)x². The bound on E[tanh² G]
is 1 − 1/√3. The second derivative of sigmoid² is at most 1/6, so
averaging at Z and −Z adds at most σ²/12 to sigmoid(μ)².
[`jitter_gain_mean`](../lean/Unisono/Bellman/TransitModulation.lean)
therefore bounds the expected multiplier by

    1 + (cosh(1) − 1) (1 − 1/√3) min(1, sigmoid(μ)² + σ²/12).

For every supported prior, [`jitterMeanGain_lt_peak`](../lean/Unisono/Bellman/TransitMoments.lean)
proves this is strictly below the multiplier used for the supremum
over a probe window. The deadline bound can still saturate at one.
The resulting delivery allowance enters `Transit.balanceAllowance`
with coefficient `c.missed`. The receiver and clock terms in
`below_silence_of_balance` still require separate bounds.

[`Transit.retry_mean`](../lean/Unisono/Bellman/TransitMarks.lean)
bounds the retry contribution to Mⱼ in two ways. Let p be the failure
ceiling, x the failure logit before scaling, and N the retry limit.
The backoff grows by aₖ = 2^max(0,k−2) slots on failure k. A single
uniform draw determines the retry count and exhaustion. With the
other marks fixed, the expected number of slots is at most

    ∑ (k = 1 … N) aₖ (p sigmoid(x))^k.

Replacing sigmoid(x) by one gives the first bound. For the second,
let t = sigmoid(x) and m = 2k−1. Squaring the kth power and removing
the odds gives

    t^(2k) exp(−x) = t^m (1−t).

The maximum occurs at t = m/(m+1). The tangent inequality for
t^(m+1) proves the upper bound at every t. Thus the expected
number of slots at fixed x is at most

    exp(x/2) ∑ (k = 1 … N) aₖ p^k √((m/(m+1))^m / (m+1)),   m = 2k−1.

The slot duration and x depend on the same network score as the
round trip. Multiplying by the duration before integration adds half
the failure slope to the slot slope inside the round trip cutoff.
The independent Gaussian failure draw at the callback contributes
exp(sd²/8).

For each link or channel coefficient a, reflection of the Gaussian
driver G changes the exponential in the mean to cosh((a/2) tanh G).
Every even power of tanh G of order at least two is bounded by
tanh² G. [`QueueModulation.tanh_mean`](../lean/Unisono/Solutions/Adaptive/UnifiedQueueModulation.lean)
therefore gives the factor

    1 + (cosh(a/2) − 1) (1 − 1/√3).

The two factors multiply. Redrawing either path leaves the capture
callback time before pauses, the active regime, the RTT gate and
the other path unchanged. This calculation bounds the delay term
where the queues are clear. The separate queue charges cover stalls
and storms. It does not require independence between retries and loss,
or between successive packets.

Take the smaller of the two mean delays at each cutoff. Summing the
per-block bounds over the deterministic prefix costs at most v times
the speaker average. This delay enters D_transit in both the
[cache availability bound](#which-delivered-blocks-survive-until-the-request)
and the comparison with silence. If the evaluator chooses different RTT
cutoffs, the allowance Q for timely blocks can change too. A smaller
D_transit alone gives no bound on the joint cost of unused opportunities
and clock error.

With capacity for fresh originals, `Transit.service` gives at least
max(0, v − D_transit) frames per second authorized by the application
deadlines. `Transit.controller_le`, `Transit.settledBetween_le` and
`Transit.allLosses_le` substitute c.missed × max(0, P − D_transit)
for C_direct in the comparisons above. Positive delivery alone cannot
show savings over silence. The receiver has to turn arrivals into
commands and the device has to render them.

There is also a direct estimate of misses. Let E be the limsup of
the expected rate of X + O, averaging across speakers and keeping both
counts together under the full prior. Because a packet’s deadline
cost is measurable, it can be added to the lower integral for these
remaining slots even when the receiver’s attempts depend on past losses.
The bounded-memory prediction error vanishes in the long-run average.
`Direct.prediction` and `Transit.prediction_le` yield

    E ≤ rate of withheld commands ≤ D + E ≤ D_transit + E.

For J the weighted skip allowance and C the late callback allowance,
`Transit.missed_le` bounds the weighted missed-sample rate by

    c.missed × (D_transit + E) + J + C.

`Transit.excess_le_windows` uses this in the comparison against any
admissible competitor. The compulsory callback cost is already paid by
the comparator there. Sender and continuation decisions remain open.
`Transit.controller_le_windows` bounds the absolute cost by
networkAllowance + c.missed × (D_transit + E).
`Transit.controller_le_residual` replaces networkAllowance with the
analytic `jumpAllowance`, leaving only E unknown. A sufficient condition
for savings at positive miss price and slow clock rate v is

    E < v − D_transit − jumpAllowance / c.missed.

The right-hand side can be negative, particularly with the coarse
synchronization allowance. The full-prior bound on E is open. A replay
of `excess` and `outside` alone cannot establish this condition.

#### Requests during buffer increases

When the target buffer grows by x seconds, the interval between the
old and new playout times can account for some withheld commands.
Trim h/2 seconds from each end, for any h ≥ 0. Take the union over
the first n sender events. Only withheld slots with timely callbacks
can leave the count. Write B for the number of such slots in the
union, and D₀ = Σᵢ min(nᵢ, dᵢ) for the original capped count with
block lengths nᵢ. Recompute the caps on the remaining slots, denoting
the new counts by primes. [`WindowService.rise_partition`](../lean/Unisono/Bellman/WindowService.lean)
gives the exact identity

    D₀ + X + O = B + D₀′ + X′ + O′.

For example, three requests against a late two-frame block give two
charged slots and one excess slot. If two requests fall inside a buffer
increase, the remaining request fits under the cap. The increase
therefore accounts for one charged slot and one excess slot. Subtracting
both from the excess would count one slot twice.

Define E′ as the limsup expected rate of c.missed × (X′ + O′). Average
over speakers and take the infimum over finite sender prefixes on each
trajectory before integration. E′ includes the miss price, while E is
in slots per second. `WindowService.residualRate_mem` gives

    E′ ≤ c.missed × E ≤ E′ + switchRate(h).

The same block can be requested before and after handover. Write d
for its requests assigned after handover and p for the new requests
assigned before handover, both counted on the retained slots. With n
frames in the block, [`WindowService.pending_credit_eq`](../lean/Unisono/Bellman/WindowService.lean)
uses the exact additional credit

    min(n, d + p) − min(n, d) = min(max(0, n − d), p).

Earlier assignments retain priority. Let Eₕ be E′ computed using only
the assignments after handover. For each trajectory take the infimum
of the weighted additional credit over the same possible sender
prefixes. Let G be the liminf of its expected rate. Then
`WindowService.afterRate_add_pending` proves

    E′ + G ≤ Eₕ.

[`Transit.riseAllowance_add_pending`](../lean/Unisono/Bellman/Transit.lean)
preserves this inequality in the common controller and Bellman budget.
The infimum and liminf ensure the credit survives the choice of prefix
and horizon. No positive lower bound on G is assumed or claimed.

The [initial stored delay](#service-cost-during-a-buffer-increase)
contributes a bounded cost per trajectory. It vanishes after division
by elapsed time. The cap on the rate of revisions and the limit on
downward adjustments bound the recurring cost of upward adjustments. This requires no independence assumption
between buffer changes and late packets.

[`Transit.excess_le_rises`](../lean/Unisono/Bellman/Transit.lean) substitutes
this estimate into the comparison with any admissible policy.
`Transit.controller_le_rise_probes` and `Transit.allLosses_le_rise_probes`
bound the controller cost and the device floor plus accumulated decision
losses by the same sum

    deliveryAllowance + c.missed × D_transit + E′ + switchRate(h).

Here `deliveryAllowance` includes the synchronization charge from the
[probe exchanges](#from-packet-delivery-to-clock-error) described below. Let F₀ be its
non-sync costs, b the base squared radius, and z the ordinary probe
energy plus the clock allowance. A sufficient test for savings is

    E′ + c.sync × (√b + √(z + packetRate))²
        < c.missed × (v − D_transit) − F₀ − switchRate(h).

The evaluator reports each intercept with the other unknown set to
zero, using h = 0. These are separate limits on the same budget.
The full-prior values of E′ and packetRate remain open.

`Transit.controller_le_deadlines` and `Transit.allLosses_le_deadlines`
use the same test with successive probe deadlines. In this version z
is the mean of `knownEnergy` across speakers and `remainingRate`
replaces `packetRate`. The same E′ covers the remaining requests.
`Transit.controller_le_attempts` and `Transit.allLosses_le_attempts`
further split `remainingRate` using the [actual probe attempts](#repeated-probe-attempts).

#### How much of the delivery bound covers withheld commands?

An original that misses its deadline contributes its entire block to
the transit bound. The same bound covers a fraction of a timely remote
block too. Let g be the largest round-trip cutoff for its speaker,
including the fallback. Let f be forward propagation, and let Y be the
additional delay between handover and kernel arrival, before the
receiving host queue. The [shared kernel](../lean/Unisono/Bellman/Kernel.lean)
computes the fraction

    q = 1                               if Rⱼ > g or f ≥ τⱼ
    q = min(1, max(0, Y / (τⱼ − f)))    otherwise.

To see why this fits the bound, consider any directional estimate with
cutoff b ≤ g, reference a ≤ b and f ≤ s Rⱼ. When Rⱼ > b that estimate
already pays a full block. Otherwise f ≤ s Rⱼ ≤ s b < τⱼ and for q > 0

    (τⱼ − s Rⱼ) q ≤ Y
    (τⱼ − s a) q ≤ Y + s max(0, Rⱼ − a).

Thus every step of the propagation calculation bounds the same fraction.
[`Transit.use_mean`](../lean/Unisono/Bellman/TransitDirection.lean)
integrates it over the direction draw. [`Transit.wireDebit_le`](../lean/Unisono/Bellman/Transit.lean)
includes queues, stalls and losses. It bounds the maximum of the
failure indicator and q, counting a late block once. Timely local
blocks use zero. The total still costs at most D_transit.

For a single draw up to time T let N count output slots, J count
commands issued before device erasures, and B count source frames in
the deterministic prefix, once per speaker. Let L count frames in
originals that failed their deadlines in that prefix. Let Q sum the
block size times q over timely remote originals. Let A count the union
of withheld slots explained by buffer increases up to the chosen sender
event. [`DeadlineBalance`](../lean/Unisono/Bellman/DeadlineBalance.lean)
uses the packet ordinal chosen by the sender for every term on the draw.

    output = max(0, N − J − A − L − Q)
    supply = max(0, B − J − A − L − Q).

[`Direct.wire_rate`](../lean/Unisono/Bellman/Direct.lean) permits using
a fixed packet ordinal when integrating L + Q by itself under the
fresh audio budget. This replacement need not preserve the correlation
with J or A inside the positive part. `Balance.source_atPrefix` writes
B − L − Q as the sum of the remaining fractions of timely blocks.
In particular a route above every cutoff contributes zero to that
demand. The analysis still pays the full transit allowance. This
does not imply that the receiver played anything.

For each count take the infimum over sender prefixes, multiply by
`c.missed / R`, integrate over the joint prior, divide by T and take
the limsup. Write Eₒ and Eₛ for these two rates.
`Balance.rate_le_deadlines` bounds each by its counterpart with Q
omitted. The evaluator reports both versions in `WireBalance` and
`DeadlineBalance` respectively. They also satisfy

    Eₛ ≤ Eₒ ≤ E′.

`Balance.unserved_le` proves the second inequality on every prefix.
The late frames already allocated to individual requests are a subset
of the available allowance. `Balance.source_rate_le` proves the first
inequality after taking rates. Delayed speaker startup can leave B
larger than N, but the excess has a time-independent integrable bound.
`Balance.forecast_rate` also gives Eₒ when the sum of the receiver's
causal mute forecasts replaces N − J. The bounded forecast error still
vanishes after subtracting the same allowances and taking the positive
part. The allowances are only used in the analysis.

Let C be `clockAllowance` with the [joint probe moment](#when-both-probe-histories-leave-uncertainty).
It includes synchronization, latency, tracking, roughness, extra source
skips and device erasures. Write D for `c.missed × D_transit + switchRate(h)`
and v for the minimum source clock rate. [`Transit`](../lean/Unisono/Bellman/Transit.lean)
proves

    controller cost ≤ C + D + Eₒ
    device floor + accumulated Bellman losses ≤ C + D + Eₒ
    controller cost + c.missed × v ≤ silence cost + C + D + Eₛ.

`excess_le_balance` uses the first shortfall in the service component
of the comparison with any admissible competitor. The sender and
continuation losses remain. `settledBetween_add_source_le` transfers
the second shortfall to the settled loss between sender decisions.
`below_silence_of_balance` gives the sufficient test
`C + D + Eₛ < c.missed × v`. Quantitative bounds on Eₛ and the
residual probe charge in C are still needed. No weight region
has passed this test under the full prior.

#### Which delivered blocks survive until the request?

[`RequestBuffer`](../lean/Unisono/Bellman/RequestBuffer.lean) examines
the receiver's cache just before the event that requests a slot.
Write b for the capture block size in frames, f for the nominal rate,
E for `exp(maxClockLogRate)`, g for b/(Ef), and τ for the speaker's
transit allowance. Shift the capture time of the first frame **after**
each block by

    lag = g + τ + E × (speaker lead + nominal output block duration).

Select that block from this boundary up to, but excluding, the next
shifted boundary. The receiver itself never observes these true times.
At every open slot in the interval the request falls strictly after
the original's deadline. If the lag fits within
`(2 × cacheCap − 2) × g`, too few subsequent handovers have occurred
to evict a timely block. For lookahead L with 2L ≤ b + 1,
`resampling_window` verifies the receiver's interpolation check at
every real position from frame L − 1 to frame b − L relative to this
block's start.

The fastest source and the slowest speaker guarantee
`q = min(b, floor(g × f / E))` whole output slots per interval once
the device has started. Startup and truncating the final interval cost
an integrable number of slots independent of horizon length.
[`Transit.available_buffer_rate`](../lean/Unisono/Bellman/Transit.lean)
gives the following lower bound on the liminf of the expected number
of open slots with that window per speaker-second, under the same
fresh audio and delivery assumptions as the transit bound.

    max(0, (q / b) × f / E − D_transit − erasureLimit)

The quota charges a whole late block at most once. Its rounding cost
relative to the delivery comparison is `(1 − q/b) × f/E` slots per
second. The evaluator uses the same scalar formulas as the proof.

For the service comparison, select only the first q slots in each
interval where the original itself met the deadline. Retain only
open slots with the reference block still cached. The same lower
bound applies to this smaller set by `RequestBuffer.selected_rate`.
This removes two possible overcharges. A late original can reach the
cache through repair, and the interval may contain more than q slots.

[`RequestClock`](../lean/Unisono/Bellman/RequestClock.lean) checks
freshness at the request event. Suppose the sender admitted the clock
header on an original d blocks earlier and the packet met its own
deadline. Write δ for the sender's update period. The age of the
receiver's current clock record in receiver seconds is at most

    age(d) = E × (lag + E × (((d + 1) × b + 1) / f + δ)).

Indeed, when the receiver accepts that header, it records its own
receipt time. If the receiver declines it, the stored sender timestamp
is within δ of the incoming stamp or ahead of it. The stored receipt
cannot predate generation. Later updates can only advance the receipt
time, even when packet order changes. The extra frame accounts for
the last sample of the earlier capture block.

A slot is confirmed if its speaker is local or any such packet has
`age(d) ≤ syncWin`. Every confirmed open slot passes `syncIsFresh`.
Let H be the limsup expected rate of selected open slots without
confirmation. It depends on the sender, the direct network path and
the device times. A standalone sync or a repair can also refresh
the estimate, so H can exceed the actual stale rate.
`Transit.fresh_buffer_rate` bounds the liminf expected rate of open
slots with a complete window and a fresh clock from below by

    max(0, (q / b) × f / E − D_transit − erasureLimit − H).

[SenderClock](../lean/Unisono/Bellman/SenderClock.lean) bounds H from
the sender's probe exchanges. Choose a combined forward and return delay
budget τₚ for each speaker. The analysis checks that a probe and its reply fit in
a quarter-window, including timer waits (`ProbeGrid.Fits`). It also checks the
sender's schedule timeout, the minimum round-trip time used by its
estimator, and the time available to keep the header fresh through the
request (`RequestBuffer.ProbeContract`). These are inequalities on the
known parameters.

Let W be the synchronization window and F the maximum header age.
The sender rejects an individual reply older than W/4. Its stored
minima can cover a longer interval. Define

    P = max(W/4, min(W/2, F)).

Admission requires P ≤ F, equivalently W/4 ≤ F. After the schedule
timeout, the RTT floor plus its drift allowance must fit the budget.
Under these tests, [`ready_of_recent`](../lean/Unisono/Bellman/SenderClock.lean)
needs one valid reply strictly inside the last P seconds. Its half
round trip plus the drift allowance must fit the admission budget.
This suffices for the actual header even if the next observation
rotates the sender's windows.

The replay test `ready_of_timely` is stronger. It reuses the clock
error calculation over W + F of history. `byProbes` subdivides
this history into half-open cells of length P/2. Every open interval
of length P contains a complete cell, even when its left endpoint
is on the grid. `ProbeGrid.timely_of_cells` therefore certifies the
sliding condition from a finite log. An empty cell can lose this
certificate even when each required interval has a timely reply.

For the prior calculation, let O be the limsup rate of
`ProbeGrid.admissionOutage`, weighted by capture duration and averaged
over speakers. The event requires an open interval of length P where
every feasible starting point encounters a failed exchange. Either a
leg is lost or the combined delivery delay exceeds τₚ. Local speakers
contribute zero. The [signed RTT check](#clock-drift-during-a-reply)
passes on every eligible exchange. Waiting for the initial schedule
has zero long-run charge. The proof makes no
extra independence assumptions about packet deliveries, device times
or clock updates.

`RequestBuffer.unconfirmedRate_le` pairs each unconfirmed selected
slot with a distinct capture frame for that speaker. Its index is the
block's first frame plus the slot offset within the shifted interval.
The quota is at most b, and each frame lasts at least 1/(f E).
Consequently, `Transit.probe_buffer_rate` can replace H in the lower
bound by

    H ≤ f × E × O.

The value of O under the full prior is open. Passing the freshness
check alone does not guarantee a valid timing fence or a reachable
position.

The stronger [`Transit.beacon_buffer_rate`](../lean/Unisono/Bellman/Transit.lean)
uses one set of wire cutoffs for audio and clock probes. Let D_wire be
the full wire debit, including partial exposure on timely originals.
Let B be [`ProbeGrid.evaluatedShare`](../lean/Unisono/Bellman/ProbePrice.lean),
the mean of the probe allowances plus the mean of the
[delay bounds](#shared-budget-for-a-clock-probe-and-its-reply). Then

    fresh cached slots/s ≥ max(0, (q / b) × f / E − erasureLimit − D_wire − f × E × B).

[`RequestBuffer.selectedFresh_rate`](../lean/Unisono/Bellman/RequestBuffer.lean)
and `Transit.beacon_selected_rate` prove this same lower bound even
when counting only slots in the disjoint delivery quotas. This
restriction lets the [playback proof](#from-timely-delivery-to-playback)
use the same slots as the network calculation. On a remote
route above all its wire cutoffs, each block pays for b frames, enough
to cover its entire quota q. On other routes, each selected open slot
either has a fresh cached window or contributes one stale slot. This
is why B need only count failures on those other routes. The early
boundary costs have finite expectation and disappear after division
by the horizon. The proof compares a liminf on the left with limsup
charges on the right.

For a positive probe cutoff g, [`Gates.Valid.clip` and
`Gates.longest_clip`](../lean/Unisono/Bellman/TransitDirection.lean)
allow replacing every wire cutoff by its minimum with g. This
eliminates the propagation band from the probe allowance. The entire
directional wire estimate must be recomputed at the clipped cutoffs.
The choice can increase the wire charge even while lowering the sum.
All cutoffs are proof parameters. Neither sender nor receiver knows
the path's true round trip.

For each speaker j, let Iⱼ count silent selected slots. Split these
into fresh and stale clocks by `RequestBuffer.unused_split`. Let Jⱼ
count issued commands, Lⱼ count frames in late originals and K count
source blocks in the common prefix. No speaker contributes more than
q K slots to the guaranteed supply. For the charge against that supply,
`RequestBuffer.demandAt` uses

    Tⱼ = min(q K, Jⱼ + Lⱼ + Iⱼ).

The first branch holds because every issued command uses up a slot
that cannot be charged again for failure to issue. Device erasures
are paid separately. The second branch follows from the selected
window count, up to the same integrable endpoint cost as before.
Applying the minimum per speaker prevents a speaker with a fast
clock from using another speaker's quota. Write

    Δ = ∑ⱼ (Jⱼ + Lⱼ + Iⱼ − Tⱼ).

Let X be the receiver clock charge on the same prefix and p be
`c.missed / R`. The delivery and buffer credits Q and A have the
same meaning as in the [wire comparison](#one-failure-per-original).
`RequestBuffer.joint_eq` cancels the cost of late blocks and deducts
the excess Δ before taking the positive part. For each sender prefix
the charge becomes

    max(0, p × ∑ⱼ Iⱼ + X − p × (Q + A + Δ)).

Take the infimum, integrate and take the limsup per second to obtain J_cache.
If C₀ is `Balance.fixedCost` (timing, roughness and extra skips), the
two [transit comparisons](../lean/Unisono/Bellman/Transit.lean) give

    settled between-decision loss + c.missed × (q / b) × f / E
      ≤ silence cost + C₀ + D + J_cache
    controller cost + c.missed × (q / b) × f / E
      ≤ silence cost + C₀ + D + J_cache + callback cost bound.

Closed slots enter the controller comparison once, through the final
term. The first inequality bounds the settled receiver component of
`betweenLoss`.

Now let gⱼ be the largest round-trip cutoff in the wire bound for
speaker j. For a remote path with base round trip above gⱼ, Lⱼ and
the timely allowance Qⱼ already sum to b K. This covers all of Tⱼ,
including any stale clocks. For every other path, recompute Tⱼ with
only fresh idle slots in Iⱼ. Keep the same commands, timing and
delivery credits, then take the same positive part and long-run
average to obtain J_fresh. `RequestBuffer.freshBefore_le` bounds
the charge before buffer credits by X and fresh idle on these
remaining paths. Extra delivery credit can still offset X.

Write O_short for O with the fully charged routes set to zero **before**
averaging. The cutoff itself belongs to the short side.
`Transit.settledBetween_add_probes_le` and
`Transit.controller_add_probes_le` apply the following substitution
in both comparisons.

    J_cache ≤ J_fresh + c.missed × f × E × O_short.

For probe deadline τₚ > 0, a route with base round trip above τₚ can
contribute to O_short only in the interval (τₚ, gⱼ]. `ProbeGrid.pathBand`
bounds its mass by the upper tail estimate at τₚ minus the lower tail
estimate at gⱼ, or zero for an empty interval. Use any nonnegative
threshold zⱼ for the private packet draws. Let Bⱼ be this band bound
and Nⱼ the [private noise allowance](../lean/Unisono/Bellman/ProbeAttempts.lean)
`noiseRisk`, both zero on a local path. The two
`Transit.*_add_attempts_le` theorems give

    O_short ≤ meanⱼ(Bⱼ + Nⱼ) + O_remaining.

The remaining event is the original outage on a remote path with
base round trip at most min(τₚ, gⱼ), excluding the runs charged to
Nⱼ. For each speaker, choose a count kⱼ ≥ 0 and a block width wⱼ ≥ 0
in whole attempts. Charge a run to private draws if at most kⱼ attempts
avoid extremes, or if every attempt that avoids extremes fits within
wⱼ consecutive attempts. Width zero disables the second test.

On the remaining event `ProbeGrid.admissionResidual_witness` exhibits at
least kⱼ + 1 failed exchanges with bounded private draws in one open
probe interval. Each uses a disjoint time interval on the actual schedule.
The last start is at least wⱼ attempt lengths after the first.
This split requires no independence between the outage and the
receiver's commands. It uses the full prior throughout.

With `MarkBudget.retry` (kⱼ = wⱼ = 0) or `MarkBudget.repeated` (any kⱼ, wⱼ),
the private allowance covers a run of exhausted link-layer retries
even during a storm.
`ProbeGrid.admissionResidual_retry_witness` locates a ping or its
reply that encountered an outage, a storm loss, an ordinary packet
drop above the uniform cutoff, or a late delivery. If the ping
arrived in time, its delay is subtracted from the reply's budget.
The peer timer wait is already in the attempt length. Retries that
eventually succeed can still make a packet late.
At kⱼ = wⱼ = 0, `ProbeGrid.residualRate_retry_le` proves that including
retry exhaustion can only reduce O_remaining at fixed deadlines and zⱼ.
The explicit allowance Nⱼ can increase, so the total need not decrease.

The [ordinary drop proof](../lean/Unisono/Bellman/ProbeDrops.lean)
bounds one more part of O_remaining. If the packet's uniform draw
is at least exp(−zⱼ), a drop requires the logit to exceed −zⱼ.
The modulation contributes at most one. Write a, b and σ for the
intercept, slope and standard deviation of the prior's drop logit.
At least one regime in the release window must satisfy

    a + 1 + zⱼ + b × ξ_pair + σ × G_regime ≥ 0.

Here ξ_pair is the larger network score of the two endpoints and
G_regime is that direction's Gaussian drop draw for the regime. Let
W be the synchronization window and F the maximum fence age.
A timely original is handed over after capture and within W on the
sender clock, by the existing header age check. The ordinary drop
bound allows W + F before capture and W after capture. This covers
the [shorter header search](#which-probes-can-affect-a-timely-header)
as well. The clock error at actual playback still uses its own longer
search interval.

The true-time width Wⱼ = E × (2W + F) + E / f + τₚ covers that
history, one source period and the wait for release. For any βⱼ ≥ 0,
the exponential moment gives one upper bound on a remote path.

    w = min(τₚ, gⱼ)
    n = 1 + Wⱼ × mean link switch rate
    M = admittedNetExpUpper(π, βⱼ × b, w)
    P_moment = min(1, 4 × n × M × exp(βⱼ × (a + 1 + zⱼ) + (βⱼ × σ)² / 2)).

M retains the base round-trip cutoff in the exponential moment for
one endpoint. A second bound uses the same cutoff directly. For a
specified endpoint, let X be its centered drop logit before modulation,
and Y its centered log base RTT. They share the endpoint's network
score. Write D and V for their variances and C for their covariance.
On a route still charged here with w > 0, one endpoint satisfies

    −X ≤ x = a + 1 + zⱼ
     Y ≤ y = log(w / median base RTT parameter).

For any γ ≥ 0 this implies −X + γY ≤ x + γy. That linear combination
is Gaussian, with variance D − 2γC + γ²V. `ProbeGrid.dropDirection`
chooses γ from the prior and the two cutoffs.

    u = −(xV + yC)
    v = −(yD + xC)
    γ = max(0, v / u) if u > 0, otherwise 0
    P_projected = min(1, 4 × n × normalCdfUpper(π, (x + γy) / √(D − 2γC + γ²V)))
    Pⱼ(zⱼ) = min(P_moment, P_projected).

For x < 0 and C ≥ 0, `ProbeGrid.dropNormalRisk_le_projection` proves
that this γ gives the smallest allowance among all nonnegative linear
combinations of this form. The allowance remains valid for other signs.
This result concerns the proof's tail estimate. It gives the controller
no information about the realized network. Local paths and nonpositive
cutoffs have zero ordinary drop charge.

The factor four covers two possible endpoints and two directions.
`linkWindow_hit_le` sums over the regimes visited, counting the
initial regime and all redraws. It uses independence of the switching
times from each regime's score. Different scores may share static
network variables. `ProbeGrid.charge_of_trueTime` integrates over
disjoint source intervals. At each deterministic time in an interval,
the enlarged window contains the entire window for that frame. Only
the last interval can extend beyond the horizon, by at most E / f.
This argument allows the actual send and release times to depend on
the link state.

An elevated logit alone does not imply that any exchange failed.
Let Aⱼ(z) denote exposure to such a logit in either direction, including
the route cutoff. For any second threshold 0 ≤ yⱼ ≤ zⱼ, apply the
private test again on Aⱼ(zⱼ). Reducing the threshold raises the minimum
uniform draw for ordinary loss and lowers the maximum jitter and retry
draws for an attempt to count as bounded. Keep the
deadline, kⱼ and wⱼ unchanged. With Qⱼ(y) denoting `noiseRisk` at that
threshold, `ProbeGrid.screenedPaid_rate` gives the allowance

    Pⱼ = min(Pⱼ(zⱼ), Pⱼ(yⱼ) + Qⱼ(yⱼ) × Pⱼ(zⱼ)).

The second expression pays for the rarer exposure Aⱼ(yⱼ) in full. It
also pays for the private test failing **on Aⱼ(zⱼ)**. The product follows
from the [conditional bound on fresh packet draws](#repeated-probe-attempts).
It requires no independence between the route and the failure of the
exchange. One can recover the first allowance by taking yⱼ = zⱼ and
using the same moment parameter. Both events are private to the proof.

`Transit.settledBetween_add_drops_le` and
`Transit.controller_add_drops_le` apply the resulting inequality

    O_short ≤ meanⱼ (Bⱼ + Nⱼ + Pⱼ) + O_physical.

The remaining outage uses yⱼ on exposed frames and zⱼ elsewhere.
`ProbeGrid.screenedResidual_obstructed` shows why this new split
can improve the bound with the same physical event. Every late
packet passing the test at yⱼ also passes at zⱼ. The outage, storm
and release tests are unchanged.

For each of at least kⱼ + 1 disjoint attempts,
`ProbeGrid.physicalResidual_witness` identifies a ping or first reply
with a link outage, storm loss, release beyond budget or late arrival.
`ProbeGrid.physicalRate_antitone` shows that increasing kⱼ or wⱼ
can only decrease O_physical at fixed packet cutoffs. The
[private charge](#repeated-probe-attempts) Nⱼ and the screened
drop allowance Pⱼ can rise.

`ProbeGrid.physicalRate_le_obstructed` replaces O_physical by an
upper bound that requires only the world path. For any split of τₚ
between the two directions, look for an interval of length P with kⱼ + 1 disjoint
intervals, each containing a physical obstruction in either direction.
This test can use any packet index with bounded draws. It need not
reconstruct which packets were actually sent. If a ping consumes more
than its share, it already witnesses a delay. Otherwise the reply has
at least its own share of the deadline remaining.

Charge a late leg at its send time. Check the outage queue at link
release. For a storm loss, the loss queue must be busy at departure
from the host. A local medium storm at that instant or a shared
channel storm at the corresponding sender reference time must also
be active. The latter time includes propagation back to the sender.
If release itself misses the remaining deadline, charge the delay at
send time instead. This puts a point in the half-open interval
(x, x + L] of each attempt, including the reply timer. Here L is
`attemptSpan` in sender seconds. Write hⱼ = max(kⱼ, wⱼ). For hⱼ ≥ 1,
the first and last starts are at least hⱼ L apart. The first point
can be at the right edge of its interval and the last can be arbitrarily
near its left edge.
`ProbeGrid.obstructed_span` bounds their separation in true seconds by

    exp(−κ) × (hⱼ − 1) × L < separation ≤ exp(κ) × P.

This allows one long shared outage to account for multiple failures.
No positive minimum separation is available for two adjacent attempts.

The `request ordinary drops` line recomputes Nⱼ with the same zⱼ
used for Pⱼ(zⱼ) and deducts all three allowances from the savings budget.
The `request repeated failures` rows sweep kⱼ holding zⱼ fixed and wⱼ at zero.
At the 12.857143 ms deadline in the 48 kHz HiFi example, 52 attempts
fit in an open interval of 6 s. The release window is 43.534633 s.
Charging every exposed frame gives 500.754 slots/s per speaker.
The native evaluator's `request screened` rows try fractions of zⱼ
in increments of 1/(attempts + 1) and keep the smallest ordinary
drop allowance. These Float evaluations use the replay prior.

| Required failures | Span lower bound (ms) | Private allowance (slots/s) | Second threshold / first | Screened ordinary drops (slots/s) |
|---:|---:|---:|---:|---:|
| 1 | 0 | 10^(−21.608) | 26/53 | 7.632 |
| 3 | 112.917 | 10^(−17.631) | 29/53 | 12.903 |
| 6 | 451.669 | 10^(−13.055) | 32/53 | 22.012 |
| 9 | 790.420 | 10^(−9.307) | 34/53 | 33.578 |
| 12 | 1,129.172 | 10^(−6.115) | 37/53 | 51.247 |
| 14 | 1,355.006 | 0.000058 | 38/53 | 67.535 |
| 15 | 1,467.923 | 0.000439 | 39/53 | 79.563 |

For nine required failures, the original joint calculation needs
J_fresh + 48,024.006 × O_physical below about 26,081 cost units
per second. Screening frees another 467.175 units/s with the same
world event. That event requires obstructions spanning over 790 ms
in one probe interval. Neither allowance predicts how many samples
a listener will miss.

At that same deadline with nine required failures, Unit, Live and
Smooth also leave a positive budget. LipSync, Monitor, Video and Stage exhaust it before
the probe charges. Even perfect exchanges would leave the present
bound inconclusive for those profiles. The objective weights remain
symbolic in both comparisons.

J_fresh and O_physical still need bounds. A small idle count alone
cannot establish useful playback. For example, if every original
misses its deadline, the selected count vanishes even in silence,
and D still charges all late originals.

#### Pricing service and synchronization separately

Spare delivery credit can offset clock error in J_fresh. A different
estimate of synchronization uses both the sender and receiver
[probe histories](#when-both-probe-histories-leave-uncertainty).
To use it without charging timing twice, set X to zero in the same
positive part on every path. Call the resulting rate S_fresh.
[`Balance.jointRate_zero`](../lean/Unisono/Bellman/DeadlineBalance.lean)
identifies it with the service deficit for `RequestBuffer.freshTarget`.
`RequestBuffer.freshRate_le` bounds S_fresh by the weighted rate
of unused fresh slots on routes that the wire bound has yet to
pay in full. The actual deficit also deducts surplus commands,
timely delivery credit and slots released by buffer adjustments.
On those same routes, `RequestBuffer.freshIdle_le` bounds unused
fresh slots by fresh slots where the [feedback test](#counting-service-from-request-inputs)
fails. A forced command on an open callback must play.
`RequestBuffer.freshRate_le_unconfirmed` carries the resulting upper
bound through the joint prior and the long-run limit. At each finite
cutoff, the extra slots counted are plays the test could not certify.

We can keep the surplus credit even when estimating costs from
receiver inputs. First leave all actual commands in the accounting
and make no deduction for slots released by buffer increases. Call
the resulting rate S_before. Then

    S_fresh ≤ S_before ≤ S_fresh + switchRate(h).

The first inequality follows by dropping a nonnegative credit.
[`Balance.before_rate`](../lean/Unisono/Bellman/DeadlineBalance.lean)
proves the second. The separate comparison now pays S_before directly.
It needs neither the list of released slots nor a bound on their
frequency. The joint comparison with clock error still uses both.

**What can the receiver inputs establish?** For a slot, write F for
the feedback test forcing playback and A for the existence of any
position in the timing and cache bands. A ignores motion limits by
calling `ServiceOffer.firstIn` with no previous position.
If I indicates an issued command, then F ≤ I ≤ A.
The first implication uses the implemented velocity and restart
constraints. The second follows from `SlotChoice.command_legal`.
All three indicators refer to commands before device erasure.

For X equal to F, I or A, let Nⱼ(X) count all its positive slots
and Vⱼ(X) count the selected, open, fresh opportunities it leaves
unused. Zⱼ counts selected stale slots only on routes fully paid by
the wire bound. Lⱼ counts late frames. Kₜ is the common count of
source blocks, q the per-block quota and p = c.missed / R. Set

    Tⱼ(X) = min(q Kₜ, Nⱼ(X) + Lⱼ + Vⱼ(X) + Zⱼ)
    Bₜ(X) = max(0, p × ∑ⱼ(Tⱼ(X) − Nⱼ(X)) − wireBillₜ).

Here `wireBill` includes late frames and fractional credit on timely
deliveries. Keep the signed differences until after summing over
speakers. One speaker can have more commands than its quota.
Adding an issue can remove at most one slot from Vⱼ. Thus Tⱼ can
increase by at most one and can never decrease. On every trajectory,

    Bₜ(A) ≤ Bₜ(I) ≤ Bₜ(F)
    Bₜ(F) − Bₜ(A) ≤ p × ∑ⱼ(Nⱼ(A) − Nⱼ(F)).

[`RequestBuffer.offerCost_mem` and `offerCost_width`](../lean/Unisono/Bellman/RequestBuffer.lean)
prove these inequalities. `beforeRate_mem` carries the first through
the full-prior integral and long-run limsup. In particular S_before
is bounded above by the rate of Bₜ(F), which `offerRate_le_unconfirmed`
bounds by the earlier price of all unconfirmed fresh slots on unpaid
routes. The endpoints require requests, cache and clock inputs, callback
status and delivery data on the same path. Neither uses the actual
commands. The width bounds uncertainty in this service term alone.

Write K for `ProbeGrid.scheduledMoment` with zero residual and Z
for `overlapRate`, both in s². Let B be `ProbeGrid.base`, and let
C_admit be the weighted synchronization cap from admission. The
separate synchronization charge is

    C_sync(Z) = min(C_admit, c.sync × (√B + √(K + Z))²).

This is the pooled estimate. All the inequalities below that use
C_sync(Z) also hold with the smaller [combined charge](#the-sync-guard-and-the-path-mean)
C_best(Z, Z_g). The evaluator retains the pooled results in the
original rows so that each change can be read separately.

Let C_common include the non-sync frame costs, roughness and extra
skips. Write C_fixed for the fixed synchronization part of C₀,
so C₀ = C_common + C_fixed. Define

    H = c.missed × f × E × (meanⱼ(Bⱼ + Nⱼ + Pⱼ) + O_physical)
    G = c.missed × (q / b) × f / E
    D_wire = c.missed × D_transit
    M = min(C_fixed + J_fresh + switchRate(h), C_sync(Z) + S_before).

[`Transit.settledBetween_add_buffer_min_le` and `controller_add_buffer_min_le`](../lean/Unisono/Bellman/Transit.lean)
give the following bounds under the full prior.

    settled between-decision loss + G ≤ silence cost + C_common + D_wire + H + M
    controller cost + G ≤ silence cost + C_common + D_wire + H + M + callback cost bound.

Both estimates use the same decisions, deployment and weights. The
minimum compares long-run bounds after integration. The controller
never has to know which estimate wins on a particular draw.
`Transit.excess_le_buffer_min` uses the first line to cap the settled
part of the comparison against any admissible policy. The sender
and continuation losses remain explicit.

`Transit.separateAllowance_le_switches` shows that replacing S_before
by S_fresh + switchRate(h) gives a valid, possibly looser comparison.
The following Float examples using S_fresh include that switch price
in the fixed cost. With S_before one can add it back to each budget.

For the same HiFi example with nine required failures, the native
`request separate` line leaves 33,875.26 cost units/s before sync.
C_sync(0) uses 13,264.28. This leaves 20,610.98 units/s. With the
second threshold at 34/53 of the first, the `request screened` line
would certify savings if the following sum fell below about
21,078.158 cost units/s.

    S_fresh + 48,024.006 × O_physical + (C_sync(Z) − C_sync(0))

The `request cluster` rows keep the count and vary the width.
At width 15, the same second threshold costs about 10^(−9.305)
slots/s for private draws and 33.584 slots/s for ordinary losses,
averaged across speakers. The budget falls to 21,078.152 cost units/s.
O_physical now requires failures spanning more than 1.58084 s,
up from 0.79042 s. This helps if the reduction in the physical
failure charge exceeds the extra 0.00605 units/s. At width 44,
only 7,362.70 units/s remain.

With the original allowance and the first two terms zero, the limit
on Z would be about 177.524 ms². These Float values describe the
boundary. Whether the three rates meet it remains open. A low `FreshBalance` value
on a finite replay cannot discharge any full-prior rate.

#### Using delivery credit for whole-slot rounding

The interval proof guarantees q whole output slots per timely
source block of b frames. For the default hardware q = 239 and
b = 240. The missing slot is a loss of precision in the proof.
It says nothing about whether the receiver actually plays that slot.

Let X be the forced, issued or possible commands defined above.
Include the difference between the full prefix and the quota in
the same room balance, before taking a positive part.

    Δₜ = R × Kₜ × (b − q)
    Dₜ(X) = p × (∑ⱼ Tⱼ(X) + Δₜ)
    Eₜ(X) = p × ∑ⱼ Nⱼ(X) + wireBillₜ
    unpaidₜ(X) = max(0, Dₜ(X) − Eₜ(X))
    spareₜ(X)  = max(0, Eₜ(X) − Dₜ(X))

[`RequestBuffer.sourceBalance_eq`](../lean/Unisono/Bellman/RequestBuffer.lean)
proves Dₜ + spareₜ = Eₜ + unpaidₜ. A unit of credit that covers
rounding cannot also count as spare. For command sets X ⊆ Y,
`sourceBalance_bounds` proves that unpaid decreases and spare
increases, both weakly, and

    unpaidₜ(X) − unpaidₜ(Y) + spareₜ(Y) − spareₜ(X)
      ≤ p × ∑ⱼ (Nⱼ(Y) − Nⱼ(X)).

The same inequality prices the simplification from the feedback
test to comparisons between offers. `RequestBuffer.coneBalance_bounds`
uses the latter commands for X and the full feedback guarantee for Y.
The native `ConeBalance` row checks the sum of the increase in unpaid
cost and the decrease in spare credit against this limit over the
scored window. Both sets concern issued commands before the device
deadline check.

Thus the forced set gives an upper charge and a lower credit for
the same receiver. The possible set gives the other endpoints.
Use the forced set for both of the following rates under
`unifiedMeasure`.

    U_full = limsupₜ E[unpaidₜ(F)] / t
    V_full = liminfₜ E[spareₜ(F)] / t
    G_full = c.missed × f / E

The lower limit ensures the credit remains available along the
horizons with the highest expected cost. `sourceCredit_ne_top`
bounds V_full by the cost of silence plus G_full. The proof only
uses the number of speaker slots and the fact that each block's
wire fraction is at most one. It requires no independence between
playback, failures and credit.

[`Transit.settledBetween_add_sourceBalance_le` and `controller_add_sourceBalance_le`](../lean/Unisono/Bellman/Transit.lean)
give, with H evaluated using the probe exposure bound,

    C = C_common + C_sync(Z) + D_wire + H + U_full
    settled between-decision loss + G_full + V_full ≤ silence cost + C
    controller cost + G_full + V_full ≤ silence cost + C + callback cost bound.

`Transit.excess_le_sourceBalance` uses the first inequality to cap
the settled part of the comparison against each admissible policy.
It leaves all other decision losses in the comparison.

`sourceBalance_cost` bounds unpaidₜ(F) between Bₜ(F) and
Bₜ(F) + p × Δₜ. The deterministic prefix has at most f × t / E
frames per speaker. Consequently `sourceCost_le_offers` proves

    U_full + G ≤ limsupₜ E[Bₜ(F)] / t + G_full.

Even with V_full set to zero this recovers the previous comparison
using forced commands and the same probe and wire bounds. With the
actual commands, S_before can be smaller than the rate of Bₜ(F).

#### Playback from consecutive reference intervals

The [comparison with earlier offers](#counting-service-from-request-inputs)
can depend on a very old request. For a bound that can use just two
consecutive offers, propose a pair of reference endpoints at each slot.
These are proof inputs. They have no effect on buffering, speed or scoring.

Write f = 1 + u and s = max(1 − u, f/2) as above. Let rₖ be s if the
target passes the current guard and f − s otherwise. Start with an empty
reference. Test the current guard with `OfferCone.forces` using the
reference from the previous slot. Then enlarge the proposed pair to
include `OfferCone.source` for slot k. If the proposal is absent, keep
the previous endpoints before including the new source.
[`reference_of_proposal`](../lean/Unisono/Bellman/Reference.lean) shows
that supplying a pair at every slot removes the dependence on previous
references. The offers and proposals themselves can depend on past input.

Let (l, h) and (l′, h′) be the old and new endpoints. For any positive
recovery margin ε in frames per slot, define the displacement in frames

    Dₖ = max(0, l′ − (l + f − ε), h + rₖ + ε − h′).

Use zero when there was no earlier reference. This is a one-sided
test on each endpoint. Expanding the reference is free, but can
make the next guard test harder to pass.

Let X count successful reference tests. A test is unsupported if the
full offer history fails to certify the same command. It is possible
for the receiver to issue that command anyway. For a scored window let
v be the excess of the full history beyond the reference at the start,
taking the larger nonnegative endpoint violation. Set O = 0 when v = 0
and O = v + ε otherwise. At startup O is always zero.
[`Service.Cone.motion_losses`](../lean/Unisono/Bellman/Service.lean) gives

    unsupported ≤ min(X, (O + ∑ₖ Dₖ) / ε).

The proof keeps the same opening allowance at each slot. When the
reference misses part of the history, the allowance falls by at least
ε unless the displacement replenishes it. Summing over the slots leaves
one opening allowance, even for a suffix starting in mid-playback.
The prefix bound is capped by the actual slot count, so its long-run
cost rate is finite under the clock limits for any reference schedule.

**Using the available room.** A reference can move without displacing
any earlier constraint. Keep the same X tests and opening charge.
Start a second pair at the reference at the beginning of the scoring
interval. At slot k transport that pair (x, y) and compare it with
the new outer reference (l′, h′).

    a = x + f − ε
    b = y + rₖ + ε
    Pₖ = max(0, l′ − a, b − h′)
    next pair = merge((a + Pₖ, b − Pₖ), sourceₖ).

The merge takes the smaller lower endpoint and the larger upper one.
An empty incoming pair contributes no constraints and pays zero. The
two endpoints can cross when there is no new source. The same payment
can restrict both inequalities because the charge is their maximum.
The [shared kernel](../lean/Unisono/Bellman/PlaybackKernel.lean)
implements this update as `OfferCone.fit`. The two numbers can retain
information from arbitrarily old requests. Only the direct estimate
can be computed from consecutive proposals and offers alone.

[`fitFee_le`](../lean/Unisono/Bellman/Reference.lean) gives Pₖ ≤ Dₖ
at every slot. More generally, fix the starting pair and allow any
reference schedule that contains each new source and stays inside
the prescribed outer reference. Spending more early might reduce a
later charge. `fitFee_sum_le` shows that the competing schedule's
cumulative extra payment always covers any difference that would
favor it on the next request. `fitFee_eq` shows the second pair
attains the minimum cumulative displacement on every prefix.

[`fitted_losses` and `unsupported_le`](../lean/Unisono/Bellman/Service.lean)
give the revised correction

    unsupported ≤ A = min(X, (O + ∑ₖ Pₖ) / ε)
    issued commands ≥ X − A.

**Connection to the objective.** For n output slots, at most n − X + A
commands were withheld. `Service.motionMutes_least` proves the minimum
over the same class of reference schedules survives the speaker
cutoffs, averaging under the full prior and the long-run upper limit.
It keeps the claims, ε and receiver fixed. It leaves open how to
choose the outer intervals and how close the controller is to optimal.
`Service.serviceExcessRate_le_motion` uses this corrected count.
The upper long-run rate times `c.missed`, plus the existing extra skip
allowance, bounds the excess missed-sample term in `betweenLoss`.
[`ProbeGrid.excess_le_motion`](../lean/Unisono/Bellman/ProbePlayback.lean)
keeps the other decision losses, probe timing and speed-change costs
in the comparison with every admissible policy.
[`Transit.controller_add_motion_le`](../lean/Unisono/Bellman/Transit.lean)
uses the lower rate of X − A in the comparison with silence, charging
late callbacks separately.

For the joint clock and service bound, let F be the selected fresh
opportunities and Y the ones that passed the reference test on a route.
At most F − Y + min(Y, A) remain uncertified by the feedback test.
[`RequestBuffer.clockCost_le_motion`](../lean/Unisono/Bellman/RequestBuffer.lean)
uses this on short routes only. `Transit.settledBetween_add_motion_le`
also retains the integer rounding allowance and the timing credit
from distinct first crossings on fully paid routes.

**Replay check.** The native `MotionBalance` row uses the same ε as
`WindowBalance`. The reference advances one frame per slot, shifting
only as far as necessary to include the new source. Its proposed
radius is the larger of three feedback radii and half the receiver
timing gate in frames. If the source is too wide, the reference
centers on it and expands. The row reports X as `claims`, the original
correction as `directSlots`, A as `motionSlots`, and the corrected
rate as `issuedLowerPerSec`.
`freshOutside` counts F − Y on short routes. `freshLimitPerSec`
prices the corresponding corrected bound before rounding and timing.

With `--proof-prior --runs 1 --warm 0 --history 0 --seed 0 --seconds 12 --drain 3 --windows`,
the following values come from the native Float evaluator. Counts
cover both speakers. The last column averages over speakers and time.

| Profile | Claims | Unsupported | Direct slots | Fitted slots | Issued lower estimate per second |
|---|---:|---:|---:|---:|---:|
| Unit | 0 | 0 | 0 | 0 | 0 |
| HiFi | 1,062,621 | 0 | 20,405.42 | 8,514.88 | 43,921.09 |
| Live | 1,115,539 | 9,897 | 563,558 | 563,558 | 22,999.21 |
| LipSync | 1,115,737 | 76,961 | 563,754 | 563,754 | 22,999.29 |
| Monitor | 1,116,335 | 189,613 | 1,116,335 | 1,116,335 | 0 |
| Video | 1,116,565 | 189,787 | 1,116,565 | 1,116,565 | 0 |
| Smooth | 1,115,510 | 17,519 | 563,539 | 563,539 | 22,998.79 |
| Stage | 1,116,332 | 190,586 | 1,116,332 | 1,116,332 | 0 |

The zero estimates have two causes. Unit made no claims. In Monitor,
Video and Stage the movement allowance exhausted the entire count.
For HiFi every claim passed the history test. Using the available
room saved 11,891 slots in the accounting. The remaining 8,515 slots
illustrate how even the minimum displacement charge can overstate
the number of unsupported claims.

With the same 12-second score after 40 seconds of warm-up, HiFi
seeds 0–63 gave the following commands per speaker per second. SE
measures variation across seeds.

| Correction | Mean | SE | Minimum | Maximum |
|---|---:|---:|---:|---:|
| Direct | 19,095.36 | 2,595.65 | 0 | 47,959.04 |
| Fitted | 36,095.83 | 1,201.17 | 11,127.63 | 47,979.25 |

The estimate increased on 53 draws and tied on 11. The mean paired
gain was 17,000.47 commands per speaker per second (SE 1,582.35).
All nine draws that had zero credit now retain some. The full history
test averaged 47,916.18. On 40 draws the fitted correction was positive
even though that test supported every claim. On seeds 23, 29, 32 and 63
both movement calculations retained credit when the
[two-window correction](#how-much-offer-history-does-the-proof-need)
consumed every candidate. These calculations can credit the same
commands, so their results cannot be added.

This choice of reference is too conservative to estimate playback
quality. The proof allows different proposals and margins. Quantifying
the joint distribution of guard failures and movement under the full
prior remains open. None of these replay values certifies savings
over silence or a small gap to an optimal policy.

#### When a command is withheld

If a request produces no command, `playSampleStep` retains its saved
position, velocity and jump balance. Waiting can let the target catch
up to a receiver that is ahead. A receiver behind the target still
has to catch up within its speed limit. This distinction changes the
proof of service. Each silent output still costs one miss.

Use the [reference intervals above](#playback-from-consecutive-reference-intervals)
and any ε > 0. Write λ = ε + 2s − f. Since s ≥ f/2, λ ≥ ε.
In the proof, replace the offers at earlier silent requests in the
scored interval by empty offers. Replaying them gives exactly the same
memory and commands. Keep the original offer at the slot being tested.
If a guard test passes and the receiver withholds the command, the
upper endpoint in the replay advances by f − s instead of s. The
difference 2s − f explains the extra room in λ.

**Counting commands from offers.** Start (x, y) at the outer reference
at the beginning of the scored interval. Test the current guard with
`OfferCone.forces` on (x − ε, y + λ). This reserves room for one missed
claim. Use the original offers throughout the calculation. Given the
next outer reference (l′, h′), [`OfferCone.recover`](../lean/Unisono/Bellman/PlaybackKernel.lean)
updates the two constraints in frames and charges Cₖ in slots.

    a = x + f − ε
    b = y + rₖ + ε
    Cₖ = max(0, (l′ − a) / ε, (b − h′) / λ)
    next pair = merge((a + ε Cₖ, b − λ Cₖ), sourceₖ).

An empty pair contributes no constraints or charge. At startup the
opening charge is zero. On a suffix, compute it by the same maximum
using the initial reference and the full history at the boundary in
place of (l′, h′) and (a, b).

[`Service.Recovery.losses`](../lean/Unisono/Bellman/Recovery.lean)
proves the following for every window of the implemented receiver.
Let X be the number of successful tests and A the smaller of X and
the opening charge plus ∑ₖ Cₖ. At most A of these tests can produce
silence, so the receiver issues at least X − A commands.
The proof tracks the remaining allowance v after subtracting silent
claims. The replay's earlier positions lie within the two constraints
up to εv on the lower side and λv on the upper side. When v < 1 the
reserved room forces a command. Otherwise a silent claim consumes one
unit and the reduction in advance covers the extra λ − ε. This pays
for arbitrarily long sequences without a charge per gap.

**Long-run comparison.** At each speaker's physical cutoff let D
count commands guaranteed by [feedback](#counting-service-from-request-inputs).
Let E count recovery claims outside those D slots. Keep the larger
of the disjoint interval count and

    D + max(0, E − A).

At most A of the extra claims can fail. This preserves all D
commands even if A exceeds E, and is at least X − A since X ≤ D + E.
`Service.combinedCount_le` bounds the result by the number issued.
Subtracting it from the slot count bounds withheld commands by a
quantity between zero and the slot count. The hardware clock bound
therefore controls its long-run rate for every choice of references.
`Service.motionCount_le_combined` uses the fact that the earlier
fitted count cannot exceed D. `Service.combinedMutes_le` and
`Service.motionRate_le_combined` carry the comparison through the
full joint prior for any positive recovery margin.

* [`ProbeGrid.excess_le_recovery`](../lean/Unisono/Bellman/ProbePlayback.lean)
  uses the withheld rate times `c.missed` plus the existing skip
  allowance in the settled part of `betweenLoss`. Timing, changes
  of speed and future decisions retain their separate charges.
* [`Transit.controller_add_recovery_le`](../lean/Unisono/Bellman/Transit.lean)
  credits issued commands against silence. A proof of positive savings
  still needs their lower expected value per second to exceed the
  timing, roughness, skip and device allowances.
* [`RequestBuffer.beforeRate_le_recovery`](../lean/Unisono/Bellman/RequestBuffer.lean)
  restricts D and E to the F selected fresh slots on each unpaid
  route. At most F − D − max(0, E − A) go unused, using the same
  allowance A for the whole prefix. `JointService.freshLimitPerSec`
  reports the corresponding weighted rate.
* `RequestBuffer.jointServiceRate_mem` takes the smaller of this
  price and the [pooled offer price](#pricing-service-and-synchronization-separately)
  on each draw at each cutoff. Both bound the same service deficit
  before credit for buffer increases. The integral and the long-run
  limsup preserve the two upper bounds. `serviceLimitPerSec` reports
  the resulting price on a replay.
* [`Transit.controller_add_fresh_recovery_le`](../lean/Unisono/Bellman/Transit.lean)
  combines that price with delivery, stale probes, timing, roughness,
  skipped frames and late callbacks in the comparison with silence.
  `Transit.excess_le_fresh_recovery` uses the receiver bound for
  settled between-decision loss against each admissible competitor.
  The remaining decision losses and the numerical expectation of
  the service price are open.

**Replay check.** The native `RecoveryBalance` row uses the same
references, margin and eight startup runs as `MotionBalance` above.
`withheld` counts silent claims across both speakers. It excludes
untested slots and later device erasures. `allowance` sums A over
speakers. The rate columns count commands per speaker per second
before device erasures. `RecoveryBalance.combinedLowerPerSec` takes
the larger of the motion and recovery estimates for each speaker.
`JointService.issuedLowerPerSec` keeps the feedback guarantees too.

| Profile | Claims | Withheld | Allowance | Motion /s | With recovery /s | Joint /s |
|---|---:|---:|---:|---:|---:|---:|
| Unit | 902,205 | 0 | 0 | 0 | 37,591.88 | 45,356.00 |
| HiFi | 1,062,665 | 0 | 3.56 | 43,921.09 | 44,277.56 | 44,295.67 |
| Live | 1,116,229 | 0 | 22,994.05 | 22,999.21 | 45,551.46 | 46,548.29 |
| LipSync | 1,116,405 | 0 | 356,769.68 | 22,999.29 | 31,651.47 | 46,548.38 |
| Monitor | 1,116,768 | 2 | 1,116,768 | 0 | 0 | 46,338.08 |
| Video | 1,116,789 | 2 | 1,116,789 | 0 | 0 | 46,422.46 |
| Smooth | 1,116,169 | 0 | 72,612.46 | 22,998.79 | 43,481.52 | 46,543.25 |
| Stage | 1,116,769 | 2 | 1,116,769 | 0 | 0 | 46,320.38 |

Only Monitor, Video and Stage had recovery claims outside the
feedback guarantee. The allowance consumed all of those claims.
On these eight replays the joint estimate therefore came entirely
from feedback. Across 8,855,830 issued commands, retaining the motion
limits after a rejected target reduced the number left uncertified
from 57,594 to 14,890. All eight pooled offer prices were already
zero. The playback score and this part of the cost bound were
unchanged.

On the same 64 warmed HiFi draws as above, the recovery estimate
increased on every draw. It averaged 36,996.42 commands per speaker
per second (SE 1,158.28), up from 36,095.83. The median paired gain
was 12.71. A gain of 36,613.21 on seed 7 accounted for most of the
mean increase of 900.59 (paired SE 596.34). Every recovery claim
produced a command, yet 44 draws incurred a positive correction.
The full-history `ConeBalance` test still averaged 47,916.18.

On those same draws, `JointService` averaged 47,926.89 commands per
speaker per second (SE 54.25). The feedback test alone gave 47,926.76.
Keeping the motion limits after a rejected target reduced the count of
issued commands outside the feedback guarantee from 40,542 to 31,500
out of 73,647,005. Seed 29 accounts for 26,535 of those remaining.
Only seed 47 gained further credit from recovery. Its bound on the
cost of unused fresh slots fell from 90.75 to 82.44 units/s. The
pooled service deficit was already zero on every draw. This leaves
the expected deficit over the full prior open.

#### How much offer history does the proof need?

The [comparison between offers](#counting-service-from-request-inputs)
stores two numbers, but a very old offer can still determine either of
them. This matters when bounding the probability of service. A local
test uses two windows and pays explicitly for any optimistic claims.

For a positive margin ε in frames per slot, maintain a second pair of
extrema. Start at (0, 0). Before including the current offer, transport
the lower endpoint by 1 + u − ε and the upper endpoint by
`OfferCone.rise` + ε. Call the transported pair (l, h). Include every
offer using `OfferCone.source`, even before the first target passes.
Track the current window alone by the same rule starting from an empty
pair. At a boundary replace the running pair by the current window's
pair (a, b), or use a specified anchor for both endpoints if empty.
Clear the current window. The boundary charge in frames is

    Bₖ = max(0, a − l, h − b).

Between boundaries Bₖ = 0. The two endpoints constrain different
inequalities and can cross. The local test uses the running pair before
processing slot k. [`Service.Cone.two_resets`](../lean/Unisono/Bellman/Service.lean)
shows that after two boundaries its state depends only on the offers
and reset data since the first of them. The upstream clock and buffer
estimates used in those offers can still depend on older observations.

The interval alone can miss commands that the receiver issues on a
second attempt. [`RetryWindow`](../lean/Unisono/Bellman/Kernel.lean)
also replays the position, speed and jump allowance bounds for up to
L slots. Initially it uses the receiver's empty state. After a reset
it allows any prior speed and command age, assumes no saved funds
and widens both new endpoints by εL. A candidate passes either
the interval test or one of the two replay tests. With L = 0 only
the interval test can pass.

Let dₖ be the debt in frames just before testing slot k. A boundary
after slot k contributes Bₖ to the next update.

    d₀ = 0
    dₖ₊₁ = max(0, dₖ + Bₖ − ε)
    Φₖ = dₖ + ε × 1{dₖ > 0}.

The debt bounds the largest endpoint violation relative to the full
history. [`Service.Cone.encloses_seed`](../lean/Unisono/Bellman/Service.lean)
shows why the replay can discard the old velocity and saved funds.
If dₖ ≤ εL just after a reset, the widened endpoints enclose the actual
receiver state. If dₖ > εL, the debt cannot reach zero before that
replay expires or a new reset supplies another enclosure. At every slot
with zero debt, either test passing implies the receiver issues a
command. The two-window test itself never reads dₖ or any command.

For a tighter calculation, keep dₖ and the two extrema of the full
offer history. Let H be the slots passing the full interval test and
X the two-window candidates. The set of confirmed commands is

    Y = H ∪ { k ∈ X | dₖ = 0 }.

By `confirmed_command` every member of Y is issued. Neither H nor Y
requires running the receiver on its past commands. Unlike X, both can
depend on offers before the last two boundaries. The pending candidates
X ∖ Y include every candidate for which no command was issued.

For any scored interval [i, j),
[`retry_window_losses`](../lean/Unisono/Bellman/RetryWindow.lean) proves

    ε × number of pending candidates ≤ Φᵢ + ∑ᵢ≤ₖ<ⱼ Bₖ.

Each pending candidate consumes one slot of this allowance, even when
the last positive debt is smaller than ε. The allowance can exceed the
number of pending candidates. At startup Φ₀ = 0. The proof
allows dependent offers, arbitrary reset schedules and any L. The
correction has no factor of L. `replay_two_resets` proves the replay
itself uses only the last two windows. The correction can depend on
earlier resets.

For each speaker take the smaller of its candidate count and the
right side divided by ε. Sum over speakers
to obtain A. Use the same demand and funds as for the full prefix.

    unpaid_window = max(0, Dₜ(X) + p A − Eₜ(X))
    spare_window  = max(0, Eₜ(X) − Dₜ(X) − p A).

[`RequestBuffer.windowBalance_bounds`](../lean/Unisono/Bellman/RequestBuffer.lean)
intersects X with Y in the proof. Removing a pending candidate costs
at most one issue and can only lower demand. The two-window unpaid
amount bounds unpaidₜ(Y) from above and the adjusted spare bounds
spareₜ(Y) from below. `window_rates` preserves both inequalities
under the prior integrals and limits. Because Y includes H and every
command in Y was issued, using Y also improves or preserves both
bounds from H while still covering the receiver.
`windowCost_le_source` bounds the adjusted rate by G_full even if every
boundary correction is large. This finiteness bound can consume the
entire source credit.

The local service comparison also has a lower endpoint. Let P contain
every slot with any position permitted by the current guard, ignoring
motion and previous commands. Every candidate is in P, including any
false claims. `windowBalance_width` prices the whole interval, including
a possible change of sign,

    unpaid_window − unpaidₜ(P) + spareₜ(P) − spare_window
      ≤ p × (∑ⱼ (Nⱼ(P) − Nⱼ(X)) + A).

The left side is `widthPerSec` after division by the scored duration.
The right side is `limitPerSec`. This bounds the uncertainty from
using the local service test in the receiver comparison. The possible
commands need not form a feasible playback sequence. In particular,
this interval cannot serve as an optimality gap for the controller.

With Y in place of X, the debit disappears. `confirmedWindow_width`
bounds the corresponding combined width by p × ∑ⱼ (Nⱼ(P) − Nⱼ(Y)).
This cannot exceed the previous limit. The native row reports these
two rates as `confirmedWidthPerSec` and `confirmedLimitPerSec`.

`window_width_rate` takes the upper long-run rate of the expected
width over the whole prior. Its limit is finite because A is at most
the number of candidates. The price on the right can therefore never
exceed the cost of silence on that prefix. This last bound alone is
a coarse finiteness bound.

[`Transit.settledBetween_add_window_le`, `controller_add_window_le` and `excess_le_window`](../lean/Unisono/Bellman/Transit.lean)
allow the two-window rates to replace U_full and V_full above.
`settledBetween_add_confirmedWindow_le`, `controller_add_confirmedWindow_le`
and `excess_le_confirmedWindow` use the charge and credit from Y instead.
The remaining decision terms, probe failures, clock error and all
five prices stay unchanged. To prove savings one still needs a smaller service bound or
enough sustained spare alongside bounds on the other terms.

The native `WindowBalance` row sets the period and L to the number of
slots in a synchronization window. It uses ε = (1 − s)/2 for
s = max(1 − u, (1 + u)/2). If s = 1 it uses one
frame per period. An empty window uses the capture count at the last
output time as the anchor. That count is available to the evaluator
only. Neither the controller nor the theorem requires that choice.

#### Sustained link outages

Two separated probe failures can belong to the same long link outage.
[`ProbeGrid.served_pair_ge`](../lean/Unisono/Bellman/ProbeOutage.lean)
counts the time the two directed outage queues spend draining. For
cumulative incoming work X, set F(t) = X(t) − backlog(X, t). If at
least one queue is busy at every instant in [a, b], the two increments
of F sum to at least b − a. The busy direction can change arbitrarily
often. This uses no independence of the two links.

Write Gⱼ for the lower bound on separation from
[`obstructed_span`](../lean/Unisono/Bellman/ProbeDrops.lean).
For an attempt length wⱼ on the sender clock and a proof parameter
sⱼ in whole steps, `ProbeGrid.serviceSpan` uses the duration
gⱼ = min(Gⱼ, sⱼ × wⱼ / E). The `request sustained` rows use gⱼ = Gⱼ.
For capture time tₙ,
sum the two increments over [tₙ − L₀, tₙ + V] and call the result Rⱼₙ.
The following quantities cover the entire probe history in true time.

    L₀ = E × (W + F)       V = E × syncWin
    N = floor(E × f × (L₀ + V)) + 1        A = N × E / f

Let Bⱼ be the smaller of the probe deadline and the wire cutoff.
On a route with base round-trip time bⱼ > Bⱼ, the screened residual
already vanishes. For a remote speaker with bⱼ ≤ Bⱼ and gⱼ > 0,
subtract min(1, Rⱼₙ / gⱼ) from that residual, stopping at zero.
The cutoff is the same for both directions. `intermittent_eq` proves
that applying the cutoff leaves exactly the same remainder on each
frame as subtracting service on every route. This retains partial
credit even across several short outages. Let
O_intermittent be the remaining rate. For any split of the deadline
between directions, `intermittent_witness` locates two obstructions
more than Gⱼ apart with an instant strictly between them when both
outage queues are empty. A storm, a late reply or another outage can
still block the exchange.

To handle overlapping histories, shift by N captures. Even the fastest
source clock takes at least L₀ + V seconds for that shift. Summing
differences of F at shifted and original window starts counts each
second of service at most N times. Each frame has weight at most E / f.
For a horizon T, work served over [−L₀, T + V] is bounded by new
arrivals plus initial backlog. For sufficiently large T the initial
contribution is at most min(2T, backlog(X, −L₀)). Dividing by T and
applying dominated convergence removes it without requiring a finite
mean initial backlog.

Let ρ = `ProbeGrid.outageLoad` bound the mean incoming outage work
per second in one direction under the full prior. Write a, s and σ
for the intercept, slope and standard deviation of `outageLoad` in
the prior, and X for the larger endpoint network score.
[`Transit.pair_score`](../lean/Unisono/Bellman/TransitMoments.lean)
bounds the joint moment E[1{bⱼ ≤ Bⱼ} exp(s X)] by Mⱼ. The expectation
retains the mass of the event. Both the cutoff test and the work
depend on X, so multiplying their marginal means would lose that
dependence.

[`unified_link_inc_on_le`](../lean/Unisono/Solutions/Adaptive/UnifiedFullPriorDisturbances.lean)
integrates the independent load innovation and the time modulation
while keeping this joint moment. The cutoff depends only on the
static route draws. Within the event, the two phases of the switched
outage process agree with the original process at every time. This
lets us use the same event across the whole capture history.
[`ProbeGrid.routeOutageLoad`](../lean/Unisono/Bellman/Kernel.lean),
`sustainedPaid_rate` and `physicalShare_le_sustained` give

    Mⱼ = Transit.gatedMoment π s Bⱼ pairs true
    ρⱼ = min(ρ, queueModulationRatio × linkLoadCap × Mⱼ × exp(a + 1 + σ²/2))
    Dⱼ = min(1, 2 × A × ρⱼ / gⱼ)
    O_physical ≤ meanⱼ Dⱼ + O_intermittent.

The allowance is zero for a local speaker and one for a remote
speaker when gⱼ ≤ 0. [`Transit.settledBetween_add_sustained_le`,
`controller_add_sustained_le` and `excess_le_sustained`](../lean/Unisono/Bellman/Transit.lean)
make this substitution in H for the settled Bellman loss, the
implemented controller and the comparison with any admissible policy.
The charge uses the existing missed-sample weight.

For the 48 kHz HiFi replay prior at 12.857143 ms and nine required
failures, `request sustained` selects width 38 and a second threshold
of 41/53. At gⱼ ≈ 4.178 s and A ≈ 43.565 s, the cutoff reduces
the work bound from 0.003860 to 0.001102 s/s in each direction.
The allowance drops by 2,761.86 to 1,104.14 slots/s at this same
width. This leaves 19,877.43 of the 20,981.57 cost units/s on the
corresponding `request cluster` line. The same sweep at 5 ms
leaves 14,076.20 cost units/s at width 42. These are Float evaluations
of proof terms. For the 12.857143 ms example, the separate
synchronization bound would establish savings if the following sum
were below 19,877.43.

    S_fresh + 48,024.006 × O_intermittent + (C_sync(Z) − C_sync(0))

All three rates still need bounds. The width with the largest remaining
budget need not give the smallest total bound, since O_intermittent
depends on the width.

#### Repeated outages in a probe window

Shortening gⱼ increases the allowance Dⱼ for the same amount of
service. It also puts a stronger constraint on O_intermittent.
[`ProbeGrid.intermittent_recurrent`](../lean/Unisono/Bellman/ProbeOutage.lean)
uses k + 1 disjoint attempts in one interval of length P. For each
split of the probe deadline between directions, count the following
observations in that interval.

* N_other counts obstructed attempts where both link outage queues are
  empty. These include storms, late releases and delivery failures.
* J counts strict increases in the sum of cumulative work on both
  links between successive busy observations. The first busy
  observation contributes zero.

For a nonzero residual the following inequality holds on the path.

    N_other + 2J ≥ max(0, k − sⱼ).

To see the factor two, consider a short outage spanning a boundary
between attempts. It can catch the end of one slot and the beginning
of the next. With no increase of work between two busy observations,
at least one queue must drain throughout the interval. Measure service
in sender seconds by multiplying by E. If the observations have
offsets e and e′ within their slots, service is at least wⱼ + e′ − e.
The offsets telescope over a run of equal work levels. With M busy
observations at Q distinct levels, `busy_count` gives
M × wⱼ ≤ E × Rⱼₙ + 2Q × wⱼ. The residual requires Rⱼₙ < gⱼ.
Combine this strict inequality with M + N_other ≥ k + 1 and
J = max(0, Q − 1) to obtain the count above.

The times of these observations can depend on the network. To bound
their frequency, choose any spacing hⱼ > 0 and integer threshold
mⱼ ≥ 1. Define the number and duration of covering windows by

    Wⱼ = floor((L₀ + V) / hⱼ) + 1
    Tⱼ = hⱼ + E × P + E / f.

Let pⱼ be the supremum over deterministic starts of the full-prior
probability that the speaker is remote, bⱼ ≤ Bⱼ and the two links'
total cumulative work rises at least mⱼ times in a window of length
Tⱼ. Each rise is a strict increase between successive observations.
Right continuity lets us use only rational observation times,
making this a countable union. The earliest busy observation falls
in one of the Wⱼ cells. All later observations in the interval fit in
the same enlarged window. The E / f allowance covers the shift from
the actual capture to any time in its source interval.
`burstPaid_rate` integrates over those disjoint intervals, so the
last partial interval makes no contribution in the long-run limit.
The union bound needs no independence across windows or directions.

When fewer than mⱼ rises occur, at least
max(0, k − sⱼ − 2(mⱼ − 1)) attempts must have other obstructions.
Let O_other be the rate of this event as defined by `otherRun`, with
the same route cutoff and disjoint slots in one interval. The rate
retains the requirement for every split of the deadline.
`intermittentRate_le_windows` gives

    O_intermittent ≤ meanⱼ (Wⱼ × pⱼ) + O_other.

The `request recurrent` rows use width zero, hⱼ = E × P
and mⱼ = ceil((k − sⱼ) / 2). With twelve required failures, six
paid steps and the HiFi deadline of 12.857143 ms, the 37/53 screen
leaves 21,060.49 cost units/s. A duration of 677.50 ms charges
6,808.89 slots/s and leaves 14,251.60 cost units/s. Here
N_other + 2J ≥ 5, so three rises are necessary if all observations
are busy. Two rises require at least one other failure. One rise
requires at least three, and no rises require at least five.
The cover uses 8 windows of 12.006022 s each. If S_fresh, O_other
and the extra sync cost were zero, the remaining budget would require
the mean of pⱼ to be below 3.709500% for this certificate. This is a break-even
value from the Float evaluator. Bounds on those costs and on the
actual probabilities remain open.

#### Probe slots exposed to link outages

[`ProbeGrid.admissionOutage_le_exposure`](../lean/Unisono/Bellman/ProbeExposure.lean)
covers both long and short outages without estimating the probability
of several rises in one window. It replaces the whole stale admission
charge H above. Adding it to the sustained or recurrent charge would
count the same failures twice.

Fix a remote speaker and suppress its index. Let w be the length of
an attempt on the sender clock. Use the same lattice for every
interval of length P = max(W/4, min(W/2, F)) in the admission
history of one capture. For the full admission history, start
at offset −(W + F) and advance by w. There are U possible starts,
and every failed interval contains N consecutive attempts.

    U = floor((2W + F) / w) + 1
    N = max(0, floor(P / w) − 1)

For a given slot, let aₙ be the true time when the sender clock reads
the capture reading plus the slot offset. Mark the slot if a link
queue is busy at aₙ or its cumulative work increases by aₙ + E × w.
This covers a busy observation anywhere within the attempt. Let
γ = E³ / f. The intervals (aₙ − γ, aₙ₊₁ − γ] are disjoint and end
by aₙ. The original frame duration is at most E² times the length
of the corresponding interval.

For a marked slot, either the queue drains throughout that interval,
or for every time t in it, work increases in (t − γ, t + γ + E × w].
The first case uses the long-run service estimate above. The second
integrates a deterministic-time probability over the interval. This
avoids treating a random clock reading as independent of the network.

Let ρⱼ retain the same route cutoff Bⱼ as above.
[`ProbeGrid.route_jump`](../lean/Unisono/Bellman/ProbeOutage.lean)
bounds the probability of an increase on this route over a deterministic
interval of length t by λⱼ × t. For duration slope b, log standard
deviation τ and duration scales d₁ and d₂, set

    M(x) = Transit.gatedMoment π x Bⱼ pairs true
    λ_sep = queueModulationRatio × linkLoadCap × M(s − b)
            × exp(a + 1 + (σ² + τ²)/2) × (1/d₁ + 1/d₂).

This uses the sum of the reciprocal durations. In the actual process
the two rates add to the load divided by v D₁ + (1 − v) D₂. Here
D₁ and D₂ are the durations drawn for the current regime. Their mixing
weight v is the sigmoid of u = c − h X + wₘ Z, with network score X,
independent standard Gaussian Z, mixture center c, network sensitivity
h and mixture width wₘ. Since v D₁ + (1 − v) D₂ ≥ 2√(v(1 − v)D₁D₂),

    1 / (v D₁ + (1 − v) D₂) ≤ (exp(u/2) + exp(−u/2)) / (2√(D₁D₂)).

For either sign r = ±1/2, the dependence on X therefore changes the
slope in the route moment. Both independent log-duration draws enter
with coefficient −τ/2, contributing a combined variance τ²/2.
[`unified_link_jump_mix_on_le`](../lean/Unisono/Solutions/Adaptive/UnifiedFullPriorDisturbances.lean)
integrates these terms under the full prior, giving

    T(r) = linkLoadCap × M(s − b − r h)
           × exp(a + 1 + r c − (log d₁ + log d₂)/2 + (σ² + (r wₘ)² + τ²/2)/2)
    λ_mix = queueModulationRatio × (T(1/2) + T(−1/2)) / 2
    λⱼ = min(λ_sep, λ_mix)
    Lⱼ = E² × (ρⱼ + λⱼ × (E × w + 2γ)).

The reciprocal sum can still win for highly skewed mixtures. Both
bounds retain the cutoff event inside the expectation. The minimum
uses only known analysis inputs. Lⱼ bounds one slot in one direction.
Let A count the distinct slots in the history affected by either link,
capped at N. It is zero outside the route cutoff. `lattice_rate`
and the pointwise count give a frame-weighted rate bound 2 U Lⱼ for A.
A slot affected in both directions counts once in A. Bounding the rate
charges each direction separately.

For the private packet draws define

    q = trialRisk(retry zⱼ)
    P(v, k) = min(1, U × quietTail(q, v, k)).

Here v counts selected slots and k is the largest number of attempts
with bounded private draws allowed in the packet test. The union over
possible starts costs U. In the `request exposure` calculation choose
k < m ≤ N and try to select m clear slots. If fewer exist then at least
N − m + 1 slots are affected. The separate allowances are therefore

    min(1, 2 U Lⱼ / (N − m + 1)) + P(m, k).

#### Joint price for outages and packet draws

The `request combined` calculation keeps m and k fixed for comparison.
On the event A = a, every possible failed interval has at least N − a
clear slots. Count all clear slots in each complete interval. The
private tail at N − a slots bounds the tail at this larger count.
Define the affine price w(a) from the finite table of packet risks.

    b = max(P(m, k), P(N, k))
    s = max({0} ∪ {(P(N − a, k) − b) / a | 1 ≤ a ≤ N})
    w(a) = b + s a
    Jⱼ = min(1, b + s × 2 U Lⱼ)

For each a, take the largest t ≥ k up to N − a with
P(N − a, t) ≤ w(a), keeping k if there is no larger candidate.
[`exposureTest_spec`](../lean/Unisono/Bellman/ProbeExposure.lean)
shows that this price covers the chosen packet test at every count.
Where w(a) ≥ 1, pay one and leave no residual. Otherwise set

    credit(a) = w(a) − P(N − a, t).

Pay the credit plus the indicator that some complete interval has
at most t clear attempts with bounded draws. Partition the source
event by the set of all affected slots. This set is invariant under
replacing private packet draws. On each piece,
[`quietIn_bound`](../lean/Unisono/Bellman/ProbeNoise.lean) applies to
every interval, even though packet ordinals can depend on earlier
replies. The union bound over starts gives an expected payment on
that piece of at most its mass times w(a). The measure comparison
also holds when multiplied by the actual frame duration, by pushing
the weighted measures forward along that duration. Summing over
frames and taking the long-run limit gives `combinedPaid_rate` with
price Jⱼ. Fixed shifts at the endpoints vanish in the limit.

In the remaining event, `remaining_others` requires at least t + 1
disjoint attempts in a single interval with both link queues empty,
for every split of the deadline. Their obstructions can include a
storm, late release or late delivery. Let O be the frame rate averaged
over speakers of this event weighted by 1 − credit(A), with zero
contribution where w(A) ≥ 1. `residual_le` bounds this payment by the
indicator at k + 1 for the same history and interval on each frame.

For m ≤ N, `quietTail_antitone` gives b = P(m, k). Up to N − m
affected slots this already covers the packet risk. Beyond that
count 1 / (N − m + 1) is a sufficient slope, so s is no larger.
`exposureShare_le_separate` proves that the entire replacement,
including the residual, never exceeds the separate calculation.
[`Transit.settledBetween_add_exposure_le`, `controller_add_exposure_le`
and `excess_le_exposure`](../lean/Unisono/Bellman/Transit.lean) take
the minimum over both histories and five choices of queues, from
outages alone through [shared channel storms](#including-medium-and-shared-channel-storms).
Each bound has the form

    H = c.missed × f × E ×
        (meanⱼ(pathBandⱼ + dropShareⱼ + Jⱼ) + O).

Local speakers contribute zero. These formulas use the original
ordinary drop allowance. The second screening threshold is unnecessary.

At `e44b33f` the HiFi replay prior at 12.857143 ms gave
U = 386 and N = 52. With both outage durations, the rate bound
is 0.0107973/s and Lⱼ is 0.0023256. At m = 10 and k = 0 the separate
link allowance falls from 3,736.33 to 2,005.16 slots/s. The private
allowance is 43.36 slots/s. The joint price uses s ≈ 0.020815 and
costs 1,838.03 slots/s. It requires 22 other failures at A = 0
and covers the whole failure by A = 48. The remaining test for savings
over silence is approximately

    S_fresh + 48,024.006 × O + C_sync(Z) − C_sync(0) < 18,772.95.

At m = 19 and k = 4 the residual requires at least five other
failures, rising to 23 at A = 0. The joint price leaves 18,380.15
cost units/s, up from 17,996.22 at the same parameters. Each
`request exposure` row chooses m by maximizing the remaining budget
in the separate calculation for the displayed k. The `request combined`
row reuses that m to isolate the change in the proof. All three costs
on the left remain open. Positive budget alone does not prove savings
or bound the optimality gap by that amount.

#### Including MAC stalls

Packets can wait behind earlier transmissions at the network
interface. The second bound marks a slot when either directed MAC
queue is busy at the start or gains work during the slot. It keeps
the outage marks too. The receiver has no access to either set of
marks. For the stall load logit with intercept a, slope s and noise
scale σ, let d and τ be the median and log standard deviation of the
stall duration. With the same route moment M as above, set

    ρ_mac = stallCap × M(s) × exp(a + σ²/2)
    λ_mac = ρ_mac × exp(τ²/2) / d
    L_mac = E² × (ρ_mac + λ_mac × (E × w + 2γ)).

[`unified_stall_inc_and_jump_on_le`](../lean/Unisono/Solutions/Adaptive/UnifiedFullPriorDisturbances.lean)
uses the independent duration draw in each regime. The two arrival
rates sum to the load divided by that duration. The load shares the
network score with the round-trip cutoff, so
[`route_stalls`](../lean/Unisono/Bellman/ProbeOutage.lean) keeps both
inside M. These are bounds under the full prior, with zero charge
outside the cutoff.

Replace Lⱼ by Lⱼ + L_mac in Jⱼ. Count each affected slot once in A,
even if several queues touched it. Apply the same selection and
credit calculation with this new count. For each remaining failed
attempt, [`obstacle_of_attempt`](../lean/Unisono/Bellman/ProbeDrops.lean)
first checks whether the host and link queues used up the one-way
deadline. If they did, late release suffices. Otherwise the packet
reaches the interface within the slot. Any remaining late arrival
then has zero MAC backlog at the actual release time.

The new count can leave fewer clear attempts and change the threshold
t. For each history, [`historyShare`](../lean/Unisono/Bellman/ProbeExposure.lean)
therefore compares complete sums, each with its own O. Taking the
smaller explicit charge and the smaller residual separately would
need another proof.

For the same HiFi case at m = 10 and k = 0, the Float `request stalls`
row gives ρ_mac ≈ 0.00002853 and λ_mac ≈ 0.006832/s per direction.
The total allowance for queues and private draws rises from 1,838.03
to 2,456.77 slots/s. Using the stall moments for all routes would
cost a further 5,877.93 slots/s. With the new residual O_mac the
test for savings is approximately

    S_fresh + 48,024.006 × O_mac + C_sync(Z) − C_sync(0) < 18,154.22.

#### Which probes can affect a timely header?

Write W for the synchronization window, F for the maximum fence
age and P = max(W/4, min(W/2, F)). At handover time h on the sender
clock, a timely reply in (h − P, h) puts the latest estimator update e
in (h − P, h]. This holds even if a later update replaced that reply.

The sender retains three half-windows. It publishes the minimum
round trip and the two directional minima over the current and
preceding fresh halves. Each direction retains the timestamp of
its own winning observation. The sum can come from two exchanges
and the round trip from a third. The estimate is never copied back
into the halves. This keeps the expiration rule and memory fixed.
The older completed half is still available to estimate slope.

[`PeerSyncCov.recent`](../lean/Unisono/Solutions/Adaptive/UnifiedTightSyncWin.lean)
places each processed reply newer than e − W/2 in the current half
or in a preceding half starting no earlier than e − W. In the latter
case its stored stamps pass the freshness tests. Thus even a slower
reply at the same time cannot erase the timely RTT. The proof uses
the order of processed events to handle ties. [`EdgeWinCov`](../lean/Unisono/Solutions/Adaptive/UnifiedTightSyncWin.lean)
also bounds the sum of directional minima using any two valid replies
in the open interval (e − W/2, e).

Since h ≥ e and P ≤ W/2, the timely reply used above is covered.
[`StoredRtt.le_of_recent`](../lean/Unisono/Solutions/Adaptive/UnifiedTightSyncWin.lean)
bounds the actual published RTT by the larger of the configured
floor and that reply's RTT. The slope correction is at most the
slope cap times F. [`ready_of_recent`](../lean/Unisono/Bellman/SenderClock.lean)
then proves readiness. The individual age check on a new reply
is still W/4. [`admissionFault_rate`](../lean/Unisono/Bellman/ProbeDelivery.lean)
charges the initial blocks and time before the first scheduled
probe to a prefix of zero long-run cost. All later failures must
be paid for, even on a path where no valid reply ever arrives.

For speaker j let τⱼ be the transit budget for an original, separate
from the probe budget τₚ. A frame can wait at most E × b/f for the
rest of its capture block. The supply deadline then allows b/(Ef) + τⱼ
after the final capture. A timely original has already been handed
over by that deadline. Converting to sender time gives

    Dⱼ = min(W, E × (E × b/f + b/(Ef) + τⱼ))
    Uⱼ = floor((P + Dⱼ) / w) + 1.

Here b is the capture block size and w the attempt length. Use the
grid starting P before capture with Uⱼ slots. Keep the same N
attempts per interval. The ordinary drop allowance still uses the full
history. [`handoverOutage_le`](../lean/Unisono/Bellman/ProbeDelivery.lean)
shows that every failed interval in the new search also lies in the
old search. The startup blocks still contribute zero in the long run.

Changing the grid can move a queue mark onto a different attempt or
change which private draws get selected. Recompute A, the packet
price, the threshold and the residual on each grid.
[`admissionOutage_le_exposure`](../lean/Unisono/Bellman/ProbeExposure.lean)
keeps the smaller complete bound. This preserves the old guarantee
without assuming that a shorter grid always reduces the residual.

In the same HiFi example, τⱼ = 15 ms, τₚ ≈ 12.857 ms, W = 15 s
and F = 6 s. The Float `request header` row gives Dⱼ ≈ 25.013 ms.
With the latest estimator the general search takes 36 s and the
header search takes about 6.025 s. These contain 319 and 54 slots
respectively, down from 386 and 187 at `e44b33f`. At m = 10 and
k = 0, the header allowance for queues and private draws is
252.20 slots/s without stalls and 337.06 slots/s with
stalls. For the latter calculation, a remaining failure needs at least
22 other obstructions when A = 0. At A ≥ 49 the allowance covers
the entire failure. With the corresponding residual O_header the
sufficient test for savings becomes

    S_fresh + 48,024.006 × O_header + C_sync(Z) − C_sync(0) < 20,290.59.

At h = 0 the switch allowance is 12.730701 units/s. With no deduction
for released slots, the same example instead requires

    S_before + 48,024.006 × O_header + C_sync(Z) − C_sync(0) < 20,303.32.

[`Transit.settledBetween_add_offers_le` and `controller_add_offers_le`](../lean/Unisono/Bellman/Transit.lean)
also allow the rate of Bₜ(F) in place of S_before, using the same
probe exposure bound. The difference in budgets is the removed
allowance. The service rate itself can increase by up to that amount.

With [the full source prefix](#using-delivery-credit-for-whole-slot-rounding)
the same row gives the following sufficient test.

    U_full + 48,024.006 × O_header + C_sync(Z) − C_sync(0) < 20,503.22 + V_full.

The extra 199.90 units/s is the difference G_full − G. U_full
can increase by up to this amount relative to the rate of Bₜ(F).
The service cost, probe failures and clock overlap still need
full-prior bounds. V_full can conservatively be set to zero.
The header search saves 1,693.59 equivalent slots/s in the probe
allowance. Actual playback misses and the optimality gap both
depend on the remaining costs.

#### Including directed link pauses

For a send at time s let v be the time the packet leaves its host.
It reaches the loss and MAC tests at

    r = v + backlog(linkPaused, v).

For a one-way budget δ, if v − s > δ, host delay alone suffices
to explain a late release. Otherwise an empty FIFO at v implies
r = v. This is why the FIFO test can stop at the latest timely host
departure, even when the packet may spend much longer on the link.

Write x for the start of an attempt on the sender clock, t for the
timer period and E for the maximum clock rate. The ping is sent by
x + t. Since δ ≤ τₚ, a timely ping departure occurs by x + w₁,
where w₁ = t + E τₚ. The reply can also wait for a peer timer.
Its latest timely departure uses the full attempt length w.
[`obstacle_of_attempt`](../lean/Unisono/Bellman/ProbeDrops.lean)
uses these intervals on the actual path. On a clear attempt a late
release requires a late host, and a late arrival following timely
release has zero FIFO and MAC wait. The selection of clear slots
still uses only the clocks and queues, before private packet draws.

[`route_fifo`](../lean/Unisono/Bellman/ProbeOutage.lean) uses the same
route moment M and mixture calculation as for outages, with
`linkLoad` and `linkPause` in place of `outageLoad` and `outage`.
The FIFO mixture logit has h = 0 in T(r). The load and durations
retain their own network slopes s and b. Write a and σ for the
FIFO load intercept and innovation scale. The extra contribution
per attempt summed over the two directions is

    ρ_fifo = queueModulationRatio × linkLoadCap × M(s) × exp(a + 1 + σ²/2)
    λ_fifo = queueModulationRatio × (T(1/2) + T(−1/2)) / 2
    L_fifo(v) = E² × (ρ_fifo + λ_fifo × (E × v + 2γ))
    extra = L_fifo(w₁) + L_fifo(w).

[`lattice_rate`](../lean/Unisono/Bellman/ProbeExposure.lean) sums
these allowances over the same history, including the boundary
terms for moving each slot to deterministic time. This applies over
the full prior and allows the two queues to be dependent. The affine
payment uses the count of slots touched by any selected queue.
A slot touched by several queues still rules out only one attempt.

In the same example, the Float `request fifo` row adds 2,783.36
equivalent output slots/s and saves 628.26 slots/s compared with
charging the full attempt length in both directions. The total for
queues and private draws is 3,974.10 slots/s. Recompute the count
and residual O_fifo using the new deadline test. The resulting
condition for savings, with coefficients rounded for display, is

    U_full + 48,024.006 × O_fifo + C_sync(Z) − C_sync(0) < 16,849.51 + V_full.

The same probe allowance enters
[`Transit.settledBetween_add_sourceBalance_le` and `controller_add_sourceBalance_le`](../lean/Unisono/Bellman/Transit.lean).
The deadline test removes FIFO pauses from the unexplained delay.
Host queues, storm losses and slow delivery after release can still
cause failures.

#### Including both hosts

The sender's queue can be busy while a ping or its reply is in
flight. FIFO order implies that a packet reaching the kernel by
its deadline is observed on time if the receiving queue has drained
by that deadline. [`obstacle_of_attempt`](../lean/Unisono/Bellman/ProbeDrops.lean)
uses this fact even when the queue was busy at kernel arrival.

For an attempt starting at sender reading x, the ping leaves at
physical time t with reading in (x, x + tick] when the sender is
clear. If the other host observes the ping at a and sends the reply
at b ≥ a, the physical reply deadline for a total link budget d is

    b + (d − (a − t)) = t + d + (b − a).

Write E = exp(maxClockLogRate), D = 1/E and w = attemptSpan(d).
The deadline has sender reading in (x + D d, x + w]. The lower
bound uses the slowest sender clock. The upper bound includes
the remote timer wait. No equal split of d is needed.
[`hitLeg`](../lean/Unisono/Bellman/ProbeExposure.lean) checks the
sender over the two specified windows and the responder over the
whole attempt. The window endpoints use no packet draws.

Use [the two duration bounds](#probe-slots-exposed-to-link-outages)
with the fields of `osLoad` and `osPause`, cap `hostLoadCap` and h = 0.
The OS score is a standard Gaussian, so M(x) = exp(x²/2). The
`request hosts` row first drops the route indicator. The [route
calculation](#host-and-channel-costs-on-timely-routes) below restores
it. For each host the [work and start bounds](../lean/Unisono/Solutions/Adaptive/UnifiedFullPriorDisturbances.lean)
give

    ℓ = queueModulationRatio × hostLoadCap × exp(a + 1 + (s² + σ²)/2)
    j = min(λ_sep, λ_mix)
    L_host(v) = E² × (ℓ + j × (E × v + 2γ))
    L_sender = min(L_host(w), L_host(tick) + L_host(max(0, w − D d))).

The two windows each pay for an initial backlog. Covering both
with the full interval can cost less, especially for short deadlines.
[`hostPairExposure`](../lean/Unisono/Bellman/Kernel.lean) uses the
mean (L_sender + L_host(w)) / 2 per leg. The total per attempt is
L_sender + L_host(w).
The same deterministic-time interval calculation bounds the long-run
rate over the full prior. Affected slots are selected before looking
at packet draws. Recompute the count A and the private and residual
failure tests for that selection. The comparison takes the minimum of
five queue choices on each of the two grids, always pairing a charge
with its own remaining failures.

In the same HiFi example the Float `request hosts` row gives ℓ ≈
0.000804558 and j ≈ 0.111139069 starts/s. Including the host queues
adds 5,006.17 equivalent slots/s for a total of 8,980.27. Using
both phase lengths saves 5,771.49 slots/s compared with using only
the sum of their reciprocals. For this selection the test becomes

    U_full + 48,024.006 × O_hosts + C_sync(Z) − C_sync(0) < 11,843.35 + V_full.

O_hosts still allows storm loss and slow delivery up to kernel
arrival. Joint control of that rate, receiver service and clock error
remains open. These Float allowances do not measure actual misses.

#### Including medium and shared channel storms

The complete probe test first checks the sending host at transmission
time s. If it is clear, the packet leaves the host at s. An empty
link FIFO at that instant also gives release at s. Thus the medium,
FIFO and MAC queues on the outgoing leg can all be checked during
the first timer period t. A pause that begins later cannot delay
these lookups. The proof still includes backlog at the start of the
window. Only the charge for new arrivals shrinks.

The reply still needs the full window w because its transmission
depends on the ping delay and the remote timer. The outage test
also keeps the full window in each direction. The partial tests above
keep their original intervals. For the complete test,
[`releasedExposure`](../lean/Unisono/Bellman/Kernel.lean) averages
the following sum over the two directions

    2 L_outage(w) + L_MAC(t) + L_MAC(w) + L_FIFO(t) + L_FIFO(w).

Both legs sample the same radio channel at the sender's reference time

    t_ref = s + baseSplit(i, sender) × baseRtt(i, sender).

For the ping, t_ref = s. For the reply the offset is nonnegative.
If t_ref − s exceeds the leg's deadline δ, the split has already
allocated too little time for propagation. Otherwise t_ref belongs
to the same attempt as s. A single channel window of width w covers
both checks. [The physical test](../lean/Unisono/Bellman/ProbeDrops.lean)
retains the case δ < t_ref − s explicitly. Since the residual requires
an obstruction for every split, one can allocate at least the reverse
propagation time to the reply whenever the base round trip fits.
On an attempt with empty outage queues this leaves late kernel
arrival with immediate release and empty MAC and storm queues.

Use the [mixture calculation](#probe-slots-exposed-to-link-outages)
with h = `stormMixSensitivity` and the load, duration and cap of
each process. For the transmitting host, use
M(x) = `Transit.gatedMoment π x Bⱼ pairs false`. This integrates
the host score with both route cutoffs. For the channel, the
`request storms` row first drops the route indicator and uses
M(x) = exp(x²/2). The [work and input
bounds](../lean/Unisono/Solutions/Adaptive/UnifiedFullPriorDisturbances.lean)
give the extra allowance per attempt

    ρ = queueModulationRatio × cap × M(slope) × exp(a + 1 + σ²/2)
    L(v) = E² × (ρ + λ_mix × (E × v + 2γ))
    extra = L_medium(t) + L_medium(w) + L_channel(w).

[`lattice_rate`](../lean/Unisono/Bellman/ProbeExposure.lean)
counts each affected attempt at most once when selecting the
remaining packet draws. It bounds the resulting count by summing
the three charges with the earlier queue charges. Initial backlog
vanishes in the long-run rate by the same service argument as for
outages. Neither the queue sum nor the use of one channel window
requires independence between directions.

For the HiFi example above, the Float `request storms` row gives
ρ ≈ 0.003587795 and λ_mix ≈ 0.018653976 starts/s for the channel.
Checking the outgoing MAC and FIFO at send saves 241.91 equivalent
slots/s relative to the host test. The two medium windows then add
965.30 slots/s and the single channel window adds 1,066.48. This
brings the total to 10,770.14 slots/s. Counting the shared window
twice would add another 1,066.48. The sufficient test is now

    U_full + 48,024.006 × O_storms + C_sync(Z) − C_sync(0) < 10,053.48 + V_full.

O_storms uses the remaining failures for this selection alone.
The calculation leaves the joint bound on those failures, unpaid
service and excess clock error open. The displayed margin assumes
full source credit and does not prove savings over silence.

Of the 66 HiFi `request storms` rows in the `--proof-prior --limits-only`
sweep, 27 have positive margin with zero residual costs.
None of the rows for LipSync, Monitor, Video or Stage do. These
results describe the allowances at the tested points. They do not
exclude those preferences from the target region or establish that
the receiver is worse than silence.

The Float `request guarded` row uses C_best on the same histories,
as defined in [the sync calculation](#the-sync-guard-and-the-path-mean).
With the same ten selected attempts and private noise included, the
sufficient condition becomes

    U_full + 48,024.006 × O_storms + C_best(Z, Z_g) − C_best(0, 0) < 10,807.18 + V_full.

At zero residual cost, 28 of 66 HiFi rows now have positive margin.
Another row selects thirteen attempts and requires at least two other
failures. Its margin is 10,344.23 units/s. Each row leaves a different
event to bound. These are Float evaluations of the right-hand side.

#### Fixed interface delays on clear paths

Even when every queue is idle, a probe needs time to travel and to
pass through both network interfaces. Let d be the round-trip
deadline, B the smaller of d and the wire cutoff, and t the actual
base round-trip propagation time. For a remote route choose a
positive propagation gate g, a positive reserve v for half the
interface time and a natural moment order k, with g + 2v ≤ d.
The additional propagation charge is `pathBand(π, g, B, pairs)`.
It covers g < t ≤ B and vanishes for g ≥ B.

The transmit and receive shares at one host sum to the host’s
interface delay. Write A for the average of these totals over
the two endpoints. With M the [one-host network moment](../lean/Unisono/Solutions/Adaptive/UnifiedTightMoments.lean)
`admittedNetExpUpper` gated at min(g, B), the additional charge
for A > v on the surviving routes is at most

    min(1, (nicShare × nic.median / v)^k
           × exp((k × nic.logSd)² / 2) × M(k × nic.slope)).

[`interfacePaid_rate`](../lean/Unisono/Bellman/ProbeKernel.lean)
uses convexity to bound the moment of A by the average of the
two host moments. This keeps the dependence on the propagation
gate and allows arbitrary correlation between the hosts. The
charge is a full-prior share of captures. A persistent delay can
affect many successive probes, so this probability is never
raised to the number of probes. Local routes pay zero.

On the remaining routes, split d − t − 2v between ping and reply.
Each leg also gets its own propagation and fixed interface time.
For every such split, [`varyingFailures_of_other`](../lean/Unisono/Bellman/ProbeKernel.lean)
requires the selected number of disjoint slots in one probe interval
where at least one leg exceeds its share. The varying delay
includes the beacon wait, host and link jitter, dynamic propagation
and a bound on the private packet draws. For a non-extreme packet
with threshold z and instantaneous MAC failure probability p, the
last two private delays together cost at most

    z × pktJitterScale + z × retrySlot × macRetryBackoff(p, macCut).

The smallest allowed MAC uniform gives the largest backoff. The
actual receive time can depend on the packet draws. If the packet
arrives in time, test receive jitter at that time. If it arrives
after the whole deadline, the earlier terms already suffice. In
both cases the test only needs receive jitter between the earliest
propagation arrival and the deadline.

[`storms_le_interface`](../lean/Unisono/Bellman/ProbeExposure.lean)
preserves the count threshold and unused credit from queue
exposure. It bounds the outstanding term by the two static charges
and a new rate O_varying. The latter still needs a probability
bound. [`settledBetween_add_interface_le` and
`controller_add_interface_le`](../lean/Unisono/Bellman/Transit.lean)
apply the result to the settled Bellman cost and to playback.

The Float `request interface` rows use the wire cutoff when it
lies strictly between zero and d. Otherwise the gate is
d × (pairs + 1) / (pairs + 2). Half the spare time covers the
interfaces, with v = (d − g)/4. These choices only illustrate the
parametric bound. In the HiFi example g = 11.667 ms and v ≈ 298 μs.
At least 0.595 ms remains for varying delays, with more time on
faster routes. The second moment charges 597.61 equivalent slots/s
and order six charges 3.79. For the earlier ten selected attempts,
the latter gives the sufficient test

    U_full + 48,024.006 × O_varying + C_best(Z, Z_g) − C_best(0, 0) < 10,803.40 + V_full.

The thirteen-attempt row leaves 10,340.44 units/s plus spare credit.
Both tests remain open. The packet column is a stress calculation
at the failure cap and median scales. Its 14.90 ms for one leg
exceeds d. Using that value everywhere would lose the comparison
even on an otherwise clear path. The proof retains the actual
probability and scales at each send time.

#### Host and channel costs on timely routes

Let A be the event that the base round trip is at most B, the smaller
of the probe deadline and the wire cutoff. For distinct endpoints,
[`route_pass`](../lean/Unisono/Bellman/ProbeOutage.lean) bounds P(A)
by zero when B ≤ 0, and otherwise by

    q = min(1, 1 − longRttMass(π, B, pairs), gatedMoment(π, 0, B, pairs, false)).

The last term uses the host moment at zero tilt, where its integrand
on A is one. The second uses a lower bound on the complementary event.
Both bounds integrate over the full population.

Actual OS work shares a load limit with medium storms and can depend
on the route. The pointwise bounds on OS work and start intensity use
only the OS draws. The corresponding channel bounds use channel draws.
For either bound C at a fixed time in a fixed regime,
[`Envelope.restrict`](../lean/Unisono/Solutions/Adaptive/UnifiedQueueModulation.lean)
therefore gives E[1_A C] = P(A) E[C] ≤ q E[C] for nonnegative C.
The product still uses no switch coordinates. Restricting both phase
intensities preserves the entire process on A, including switches
inside an attempt. The same long-run service argument removes initial
backlog. No probability is divided by P(A).

[`survivingExposure`](../lean/Unisono/Bellman/Kernel.lean) replaces
the host and storm contribution per attempt by

    q × (L_sender + L_host(w) + L_channel(w)) + L_medium(t) + L_medium(w).

The medium moments already include A. Each direction receives half
the total in [`meanPrice`](../lean/Unisono/Bellman/ProbeExposure.lean).
This change flows through the same exposed-slot count into
`interfaceShare`, the settled Bellman comparison and the playback
bound. It leaves the failure threshold on each history unchanged.

In the Float `request surviving` row, q ≈ 0.914496 for the HiFi
example. The host allowance falls by 428.05 equivalent slots/s and
the shared channel allowance by 91.19. With the same ten selected
attempts, queues and private draws together cost 10,250.90 equivalent
slots/s. The sufficient condition becomes

    U_full + 48,024.006 × O_varying + C_best(Z, Z_g) − C_best(0, 0) < 11,322.63 + V_full.

Selecting thirteen attempts leaves 10,882.32 units/s plus spare credit.
Each selection changes O_varying. Of the 66 HiFi rows, 31 have a
positive margin when the unresolved costs are set to zero. The calculation still needs bounds
on unpaid service, time-varying path delays and excess clock error.

#### Beacon waits on admission probes

The probe bound can trade a larger charge for slow routes against
more time on all remaining routes. Choose a propagation cutoff g,
a half-interface reserve v and a per-leg beacon allowance a, all
positive, with g + 2v + 2a ≤ d. These are proof parameters. The
receiver has no access to the true propagation time t.

Let c be the wire cutoff and q = min(c, g). On a remote route
[`beaconWindowAllowance_eq`](../lean/Unisono/Bellman/ProbeExposure.lean)
gives five terms with the default retry test. The first covers g < t ≤ c.
Only routes with t ≤ q can contribute drops, queue hits, fixed
interface delays or beacon waits. The private packet bound still
includes its baseline charge for a window with zero queue hits.

    pathBand(π, g, c, pairs)
      + dropShare at q
      + combinedShare for queues and private packet draws at q
      + interfaceRisk(π, q, v, k)
      + beaconRisk(π, q, W, a).

Here W is the [release window](../lean/Unisono/Bellman/Kernel.lean).
Local routes pay zero. The calculation includes the discarded routes
in the expectation under the original law.

For the [beacon model](#beacon-buffering-and-jitter), write b for
the logit intercept, s for its slope, τ for its standard deviation,
C for the amplitude cap, T₀ for the median period and σ for the
log-period standard deviation. For q > 0, define

    x = b + log C + log T₀ − log a
    y = log(q / rtt.median).

If a wait exceeds a, its peak does too. Since sigmoid(u) ≤ exp(u),
this implies x + s X + τ Z + σ P ≥ 0, where X is the larger host
score, Z is the regime draw and P is the persistent period draw.
Fix one possible winning host and use its score for X. Write Y
for the centered log RTT with that host. On t ≤ q, Y ≤ y, so
for any γ ≥ 0 the same event implies

    γ Y − s X − τ Z − σ P ≤ x + γ y.

The left side is a centered Gaussian before selecting the host.
[`projectedVariance` and `projectedDirection`](../lean/Unisono/Bellman/Kernel.lean)
use the covariance between Y and X. The private variance is τ² + σ².
If D is the resulting variance, the upper share is

    min(1, 4 × (1 + W × E[link switch rate]) × Φ₊((x + γ y) / √D)).

Φ₊ bounds the standard normal CDF. The factor four covers both
hosts and both directions. [`beaconPaid_rate`](../lean/Unisono/Bellman/ProbeDrops.lean)
charges all regimes in the window once per capture, allowing arbitrary
dependence across probes and retention of the same P across switches.
When q ≤ 0 no remote route passes.

Outside that charge, [`beacon_or_jitter`](../lean/Unisono/Bellman/ProbeKernel.lean)
reserves a on each leg. Each split of d − t − 2v − 2a gives a split
of the former deadline with the same packet times. The remaining event
tests jitter, dynamic propagation and MAC retries. Denote its long-run
rate, including the unused queue credit, by O_jitter.
[`admissionOutage_le_beacons`](../lean/Unisono/Bellman/ProbeExposure.lean)
applies the split to each header. [`settledBetween_add_beacons_le`,
`controller_add_beacons_le` and `excess_le_beacons`](../lean/Unisono/Bellman/Transit.lean)
carry it into the settled Bellman cost, actual playback and comparison
with each admissible policy. Unsettled decisions remain in that last bound.

The `request beacons` rows illustrate this calculation at seven
cutoffs in the example sweep. They keep v fixed and divide the
remaining time at g equally between the two beacon waits together
and all other variable delays. For HiFi at d ≈ 12.857 ms, v ≈ 298 μs
and ten selected attempts, the 11.667 ms cutoff would leave
only 149 μs per beacon and charge 21,427.16 equivalent slots/s for
beacons alone. At g = 5 ms each beacon gets about 1.815 ms. That leaves
about 3.631 ms across both legs at t = g and more on faster routes.
The table gives the Float charges in equivalent slots/s.

| Propagation band | Drops | Queues and private draws | Interfaces | Beacons |
|---:|---:|---:|---:|---:|
| 6,501.69 | 37.51 | 7,576.83 | 1.30 | 684.88 |

The resulting numerical target for beating silence is approximately

    U_full + 48,024.006 × O_jitter + C_best(Z, Z_g) − C_best(0, 0) < 7,275.86 + V_full.

Of the 462 HiFi rows, 74 have positive margin before unresolved costs
and spare credit. At the same deadline with ten selected attempts,
g ≈ 6.667 ms leaves 7,120.28 units/s. The remaining events depend on
the cutoff, so a larger margin need not imply a smaller total charge.

For comparison, revision `de746bd` used a 3.75 s interval and
nine of 32 attempts. At the same deadline and 5 ms cutoff it charged
12,397.65 slots/s for queues and private draws and left 813.16 units/s.
The active half-window argument uses a 6 s interval and ten of 52
attempts. Both use the same age check, policy and five objectives.
These are Float evaluations of symbolic bounds with unresolved terms.
They establish neither positive savings nor a small optimality gap.

#### Removing retry delays from the remaining probe failures

The [private packet test](../lean/Unisono/Bellman/Kernel.lean)
can rule out retries on the ping and its reply. The choice belongs
to the proof. The receiver still uses every eligible reply. No
parameter of the network becomes visible to the controller.

Let f be the physical cap on the failure probability and L the retry
limit. With `RetryScreen.exhaustion`, the minimum MAC uniform is
max(exp(−z), f^(L+1)). This excludes exhaustion but can leave a retry
delay. With `RetryScreen.clear`, raise that minimum to at least u.
Either take u = f or choose any logit ceiling h and take
u = f × sigmoid(h). This has two costs.

* Both packets must pass the stricter test. The uniform cutoff enters
  `trialRisk`, hence every row of the [joint price for queues and
  private draws](#joint-price-for-outages-and-packet-draws), including
  the credit and number of obstructions required at each exposure.
* For finite h, pay once for any regime in the release window that can
  exceed the ceiling on an otherwise clear leg. With the notation of
  the beacon calculation, use the failure logit's slope, its innovation
  variance and

      x = failure.intercept + |linkFailureMod| + |channelFailureMod| − h.

  Both storm backlogs are zero at the witness. The absolute values
  bound the two time-varying tanh terms. The same Gaussian projection
  as for the beacon covers both directions and every regime, including
  when the failure logit and RTT share network draws.
  [`failurePaid_rate`](../lean/Unisono/Bellman/ProbeDrops.lean)
  adds `failureRisk(π, q, W, h)` to the remote allowance. For u = f
  the additional charge is zero.

Outside the second charge, the probability p at the send satisfies
p ≤ u. The packet's MAC uniform is at least u. All subsequent tests
compare this same draw strictly against powers of p, each at most p.
[`backoff_zero` and `packet_le_of_screen`](../lean/Unisono/Bellman/ProbeKernel.lean)
therefore reduce the packet delay bound to z × pktJitterScale for
every retry limit. The remaining event tests jitter and dynamic
propagation. Call its rate with the corresponding credit O_clear.
The same three comparison theorems above apply with this choice of
`BeaconBudget.retry`. The charge is per capture under the full prior,
so it enters the long-run expected cost without assuming independent
probes or a bound on the receiver's success rate.

The intermediate test `RetryScreen.limited j h` uses the MAC cutoff

    max(exp(−z), f^(L+1), u^(min(j,L)+1)).

At j = 0 this gives the clear test. At j ≥ L the added power
cannot exceed the exhaustion cutoff. The proof evaluates exactly
the packet kernel's backoff at probability u and this minimum
uniform. [`backoff_le`](../lean/Unisono/Bellman/ProbeKernel.lean)
proves monotonicity in both inputs. On an eligible leg the sum of
packet jitter and backoff is bounded by

    z × (packet scale + RetryScreen.backoff(z) × retry slot).

This leaves the choice of j, the logit ceiling and z symbolic.
The backoff is a delay charged against the probe deadline. No new
objective or retry policy is involved.

The `request retries` sweep uses all available attempts at zero
exposure and starts with one required obstruction. For the 48 kHz
HiFi example at d ≈ 12.857 ms and g = 5 ms, n = 52. The unaffected
charges are the propagation band, ordinary drops, interfaces and
beacons in the preceding table. The following are Float evaluations.

| u / f | Queues and private draws (slots/s) | High failure logits (slots/s) | Remaining budget (units/s) |
|---:|---:|---:|---:|
| 5/7 | 10,067.60 | 9,560.59 | −4,775.50 |
| 6/7 | 12,566.60 | 1,175.18 | 1,110.91 |
| 1 | 23,737.37 | 0 | −8,884.68 |

For u / f = 6/7 the sufficient numerical test becomes

    U_full + 48,024.006 × O_clear + C_best(Z, Z_g) − C_best(0, 0) < V_full + 1,110.91.

The HiFi budget at 6/7 has changed sign. It was −500.55 before
the Gaussian second moment refinement. Of 147 choices per profile,
39 have positive budget for Unit, two for HiFi, seven each for Live
and Smooth, and none for the other four profiles. The still unbounded
terms on the left could use up the entire budget.

#### Overlapping probe intervals

The `request overlap` rows keep the [retry test](#removing-retry-delays-from-the-remaining-probe-failures)
and reduce the union bound over interval starts. With S slots in
the history and n attempts per interval, there are S − n + 1
possible starts when S ≥ n. Fix an integer b between 0 and n.
Group b + 1 successive starts together, including a final partial
group. Each group i has a common interval of length w = n − b
starting at i(b + 1) + b. If a full interval has at most k clear
attempts passing the private draw test, its common interval also has
at most k. This implication allows the proof to test fewer intervals.

Suppose a slots in the whole history are affected. Any two common
intervals that each contain at least t affected slots share at least
2t − a of them. When this is positive, their starting positions
differ by at most w + a − 2t. Thus the number of groups with at least
t affected slots is bounded by

    G = 1 + floor((S − n)/(b + 1))
    C(t) = G                                                   if 2t ≤ a
           min(G, 1 + floor(max(0, w + a − 2t)/(b + 1)))        otherwise.

Let F(t) = quietTail(q, max(0, w − t), k) for private trial risk q.
Its increments are nonnegative. Charge F(0) to every group, then
charge each increment only where the corresponding hit can occur.

    R(a, k) = min(P(n − a, k), G F(0) + Σ_{t=1..a} C(t) (F(t) − F(t−1)))

[`crowdedGroups_bound` and `scarceIn_bound`](../lean/Unisono/Bellman/ProbeOverlap.lean)
prove this bound with a capped at n. At the cap both tests allow
probability one. With S < n there is no complete interval to test.
The proof uses disjoint attempts inside each group and allows groups
to overlap. It sums over the actual sets of affected slots, including
shared disturbances, under the full prior.

When k = 0, one clear attempt passing the private draw test suffices.
Let W(j) be the set of clear trials in test j, for starts 0 through b.
After fixing the queue mask, successive tests add at most one trial.
This remains true when we move early trials into a later gap.

[`scanWindows_bound`](../lean/Unisono/Bellman/ProbeOverlap.lean)
charges the last test in full and subtracts an overlap from each
earlier test. With f(W) = q^|W|, the upper bound is

    f(W(b)) + Σ_{j<b} (f(W(j)) − f(W(j) ∪ W(j+1)))
      ≤ (1 − q) Σ_{j≤b} f(W(j)) + q f(W(b)).

The last inequality follows from |W(j) ∪ W(j+1)| ≤ |W(j)| + 1. For example,
two adjacent four-slot windows with one common blocked slot and independent
private failures of probability q have union probability 2q³ − q⁴.
Discounting both tests would give only 2(1 − q)q³.

The first bound holds even with adaptive send times. Expose the
trials in chronological order. At the next slot, compare the histories
that lead to a failed test if the slot is quiet with those that lead
to failure if it is noisy. The first set is contained in the second.
Only their difference needs a new failed trial. [`advance_quiet_history`](../lean/Unisono/Bellman/ProbeNoise.lean)
bounds the cost of that difference using q. The expression on the
left obeys the same recursion with weights q and 1 − q. Once all
trials are decided, it counts runs of consecutive failed tests, so it
is at least one whenever any test failed. This avoids assuming a
lower bound on the probability of an intersection of failures.

For ordinary windows W(j) = [j,j+n) ∖ A and b = S − n.
[`scan_bound`](../lean/Unisono/Bellman/ProbeOverlap.lean) bounds the
sum by the increment calculation with zero trim and the last tail
by q^(n−a).

Use the smaller of R and this sliding bound for k = 0, and R for k > 0,
in the [affine price](#joint-price-for-outages-and-packet-draws).
For m ≤ n the intercept remains P(m, k). For m > n there is
no subset of m attempts. The evaluator uses m = n + 1 to start
the line directly at the interval bound with zero exposed slots.
The slope still covers all counts from one to n. This avoids paying
for a union over individual slots when consecutive intervals share
most of their attempts. No extra trial is assumed.
For m ≤ n, [`combinedShare_le_grouped`](../lean/Unisono/Bellman/ProbeExposure.lean)
proves that the explicit price cannot increase at the same intercept.
When m > n the line can have a different slope and intercept.
The raised threshold and the credit on the remaining delay event
can both change. To compare
like with like, `unpaidJitter` caps that residual by the indicator of an
actual failed probe interval. `beaconShare_le_common` bounds it using
the same joint event across all choices of m and grouping. This event
requires a failed interval and the original k + 1 delay obstructions
for each split of the available time. Denote its rate for the clear
retry test by O_common. The two witnesses can use different intervals.
The [joint delay proof](#shared-budget-for-a-clock-probe-and-its-reply)
bounds this same share using physical window moments.
No playback rule or objective weight changes.

For k = 0 and 0 < q < 1 the sweep uses b = min(n, floor(q/(1 − q))).
This minimizes q^(−b)/(b + 1), the factor in the zero-hit estimate
before rounding the group count. The proof accepts any grouping.
The 48 kHz HiFi example at `e44b33f` uses the same 12.857143 ms deadline, 5 ms
gate and u / f = 6/7 as above. The 187 slots give 136 possible
starts of 52 attempts, in 34 groups sharing 49 attempts each.
The Float queue and packet charge falls from 12,566.60 to 7,949.87
equivalent slots/s when the proof accounts for overlap. Using
the common event, the sufficient numerical test becomes

    U_full + 48,024.006 × O_common + C_best(Z, Z_g) − C_best(0, 0) < V_full + 5,727.64.

Of the 147 rows per profile, 43 for Unit, eleven for HiFi and nineteen each
for Live and Smooth leave a positive budget before the terms on the
left and spare credit. None do for LipSync, Monitor, Video or Stage.
No value for O_common or the other unpaid costs follows from these
figures. The unconditional bound still allows silence.

**Reading the replay diagnostics.** For a nonzero example, run
`unified-eval --proof-prior --profile HiFi --warm 0 --seed 0 --runs 1
--seconds 2 --drain 3 --windows`. The two speakers together have
103,127 forced commands, 103,129 actual commands and 103,625 possible
ones. The earlier unconfirmed-slot bound charges 15,747.50 units/s.
After pooling credit, `OfferBalance` gives 2,878.92 to 3,003.42 units/s
with an actual shortfall of 3,002.92. `JointService` keeps that upper
endpoint, which overstates the service charge by 0.50 units/s.
The 69,443 silent outputs on this
startup still cost 17,360.75 units/s at these weights.

On that same prefix `SourceBalance` adds 149.50 units/s of
rounding, raising the upper charge to 3,152.92 with zero spare.
The actual charge is 3,152.42. Extending the same replay to
12 seconds gives 191.50 units/s of rounding. Available credit
covers all of it and leaves 8,070.74 units/s spare at the forced
endpoint. Both runs end before the first 15-second reset. Replaying
both attempts gives the same service balance as the full feedback
test on these prefixes. The interval alone missed 2,414 candidates
at two seconds and 2,451 at 12 seconds. These finite observations
cannot be substituted for U_full and V_full.

A zero service deficit means the earlier allowances covered that part
of the loss. A gap can still occur.
For example, run `unified-eval --proof-prior --profile HiFi --warm 40
--history 0 --seconds 12 --drain 3 --windows --runs 1 --seed N`
for N from 0 through 31. All 32 draws reported zero for
`QuotaBalance.toProbes` and `FreshBalance.serviceCostPerSec`.
The earlier `OfferBalance.unconfirmedCostPerSec` was positive on
31 draws. The upper charge in both `OfferBalance` and `SourceBalance`
was zero on all 32, even without knowing the receiver's commands.
All 32 covered the 199.83 units/s of rounding. The remaining credit
ranged from 277.14 units/s on seed 11 to 47,998.92 on seed 16.
On seed 16 both routes were already charged in full by the wire
bound, yet the receiver issued a command on every slot. This large
credit reflects how much the delivery bound allowed for that draw.

On the same 32 draws, `WindowBalance` counted 36,753,850 candidates,
including 62,209 from the two attempts that the interval test alone
could not certify. The receiver issued every candidate. The full
interval test certified 36,738,443 commands. Replaying the full
feedback history certified 36,754,476.

The two-window calculation reserved 4,003,755 slots across five draws
for earlier history. All five had a positive upper charge. The mean
of the 32 upper charges was 4,934.90 units/s. The mean width against
the optimistic endpoint was 5,255.59 units/s. The opening debt can
overstate uncertainty long after the relevant constraint has ceased
to matter. A debt in frames can correspond to many slots when ε is
small. The evaluator also tests a reset that really does create a
false candidate.

Keeping the two historical extrema and the debt confirmed 36,753,052
commands. Only seed 29 had pending candidates (1,186). All 32
confirmed balances had zero unpaid service. Their mean spare credit
was 7,906.18 units/s and the mean width was 43.41 units/s. The full
feedback history gave 7,908.03 units/s mean spare and 41.56 units/s
mean width.

For the same command with seed 0, the following rows use different
weight profiles and the same 40-second warm-up. All prices are in
weighted cost units per second.

| Profile | Two-window unpaid | Confirmed unpaid | Confirmed width | Pending candidates |
| --- | ---: | ---: | ---: | ---: |
| Live | 18,980.31 | 0 | 879.21 | 17,239 |
| LipSync | 29,417.45 | 0 | 789.63 | 15,970 |
| Monitor | 29,410.13 | 0 | 5,230.63 | 122,166 |

The receiver issued every pending candidate in these three runs.
The confirmed test cannot use that fact. On the 12-second Monitor
trace starting at time zero, replay added 656,959 candidates and
left zero pending and zero unpaid. Timing, actual misses and the
other playback costs remain in the score.

#### Which clock history can still matter

For a capture at a and handover at h ∈ [a, a + Dⱼ], the single
required interval (h − P, h) lies inside (a − P, a + Dⱼ).
[`headerSlots`](../lean/Unisono/Bellman/Kernel.lean) counts the candidate
slots on that range. The same grid works across all possible handover
times. The proof no longer needs a second gap, a shifted set of probe
slots, or a separate charge near the first successful exchange.

[`admissionOutage_le_evaluated`](../lean/Unisono/Bellman/ProbePrice.lean)
bounds the full-prior rate of these failures. Multiplying it by the
fast sample rate and `c.missed` gives the probe term in
[`settledBetween_add_beacons_le` and `controller_add_beacons_le`](../lean/Unisono/Bellman/Transit.lean).
A better charge here increases the room for the receiver's unused
service and timing error. Neither of those two costs vanishes just
because the audio header was ready.

#### Shared budget for a clock probe and its reply

[`ProbeGrid.unpaidJitter_le_joint`](../lean/Unisono/Bellman/ProbeJitter.lean)
replaces the protocol-dependent part of a failed clock exchange by
a test on the physical path. Let d be the deadline, g the shared
round-trip cutoff, v the interface reserve per leg and y the beacon
allowance per leg. The time left for the two legs is at least

    r = d − g − 2v − 2y.

Choose a nonnegative ceiling x for the continuous exponential marks.
On a window covering the entire header history, each direction has
an upper bound

    A = x × (TX scale + RX scale + link scale) + dynamic propagation
        + z × (packet scale + backoff × retry slot).

The scales and dynamic propagation here are pathwise window bounds.
The packet kernel sets the backoff at the screened MAC uniform and
the ceiling on the failure probability. If all six continuous mark
processes stay below x and A_forward + A_reverse ≤ r, allocate
A_forward to the first leg. The return leg fits in the remaining
time. This contradicts a failure witness for every split. The argument
does not require the two legs to be independent or their delays equal.

[`beaconShare_le_window`](../lean/Unisono/Bellman/ProbeJitter.lean)
carries this inequality through the full-prior expectation and time
limit. The residual is now the rate of windows with excessive marks
or a large sum of delay envelopes on short remote routes. The proof
works for every time inside each source frame, with a window enlarged
by one slow sample period.

[`beaconShare_le_evaluated`](../lean/Unisono/Bellman/ProbePrice.lean)
bounds this residual under the full prior. The `request delay`
calculation uses the same scalar kernel. For r > 0 the bound is

    Mₖ = x × Sₖ + Dₖ + z × (Pₖ + backoff × Bₖ)     for k = 1, 2
    delay = min(1, N × exp(−x) + min(M₁ / r, (M₂ / r)²)).

[`Redraw.mark_mean`](../lean/Unisono/Bellman/ProbeRedraw.lean)
bounds the first term. Each leg uses a transmitter process, a
receiver process and a directed link process. The proof charges a
long base round trip separately. On routes passing the cutoff, each
process contributes one mark at the start plus its redraws over the
window of width w. Write G for the event that the base RTT is at
most g. The unconditional upper estimate of the count is

    N = 2 × (2 × (p + w × H) + p + w × L).

Here p bounds P(G). The rates H and L bound E[1_G × redraw rate]
for a host and the directed link respectively. For an exposure with
parameters (median, slope, logSd), the rate uses

    median × exp(logSd² / 2) × E[1_G × exp(slope × X)],

where X is the host network score or the maximum of the two host
scores for a link. [`gatedMoment`](../lean/Unisono/Bellman/Kernel.lean)
bounds this last expectation and gives p at slope zero. The network
score and G can be dependent. The arrival times select the range of
mark indices without reading those marks. A union bound over the
range pays exp(−x) per index. This covers lookups selected using
previous packets, including lookups in the reverse direction.

[`joint_envelope_mean`](../lean/Unisono/Bellman/ProbeWindow.lean)
gives upper bounds M₁ on the mean and M₂ on the root mean square of
the combined delay envelope, set to zero outside the base round-trip cutoff.
S, D, P and B cover the continuous jitter scales, propagation, packet
scale and retry slot duration. Each subscript denotes the norm used
for those components. The calculation doubles the Gaussian tilts for
the second moments and takes square roots before adding the bounds.
Minkowski's inequality allows arbitrary dependence, including perfectly
correlated delays.

The transmitter, receiver, link, packet and retry terms each use a
single scale at the time of the event. If a window intersects L regimes
with nonnegative scales sᵢ, the [regime norm](../lean/Unisono/Solutions/Adaptive/UnifiedTightSyncDelay.lean)
satisfies

    sⱼ ≤ √(∑ᵢ sᵢ²) ≤ ∑ᵢ sᵢ    for every j in the window.

This holds even if the event time depends on earlier delays. The
right inequality preserves the first-moment bound. Squaring the middle
term gives a sum of squares with no cross terms. After integrating the
independent regime draws, only the mean of L multiplies the gated
second moment of one scale. The RTT cutoff and network score remain
inside the same integral. The retry calculation uses the first moment
of a lognormal with squared median and doubled slope and log deviation.
The propagation bound D still uses the second moment of the regime
count because it sums contributions along the route.

Applying Markov's inequality to the sum and to its square bounds the
same event twice. Each speaker takes the smaller charge before the
average across speakers. The common mark charge is paid once. The
proof accepts any x ≥ 0. The evaluator compares the mean-based
choice x = max(0, log(N × r / S₁)) for S₁ > 0 with a candidate
for the squared term. For positive S₂ the latter minimizes a convex
function. Its minimum lies at zero or at the root of

    N × exp(−x) = 2 × S₂ × M₂(x) / r².

The evaluator uses bisection and keeps the cheaper of the two
witnesses. The inequality holds for the chosen x regardless of the
accuracy of the root approximation. A nonpositive r receives the
full charge on remote routes.

For fixed envelopes with M₁ > 0, the second moment gives the smaller
uncapped charge exactly when r > M₂² / M₁. Longer deadlines also
increase the interval in which the queues can affect the exchange.
Lowering the delay charge alone need not lower the total cost.

The same pair of host scores sets the base RTT and the jitter
scales. A large score increases both when their slopes are positive.
Charging that score without checking whether the path passes the RTT
test can therefore overstate the cost. For a score X, the quantity
needed at slope α and cutoff g is

    E[1{base RTT ≤ g} exp(α X)].

[`TruncatedScore`](../lean/Unisono/Solutions/Adaptive/UnifiedTightSyncCox.lean)
carries a bound on this expectation through the independent innovations
and the random number of regimes. The probe calculation uses
[`Transit.gatedMoment`](../lean/Unisono/Bellman/Kernel.lean) at the
same numerical resolution as the wire calculation. For transmitter
and receiver jitter, X is the score of the specified host, whether
or not its score is larger. For link jitter, packet jitter and the
retry slot, pair variation and route jumps, X is the larger score.
The same route draw multiplies every directional amplitude in the
window. Apply the [shifted cutoff](../lean/Unisono/Solutions/Adaptive/UnifiedTightSyncDelay.lean)
to that entire sum, with tilt t for D₁ and 2t for the squared
moment in D₂. Counting an independent route draw per regime would
give a different second moment.

The deterministic interval around each time in a source frame covers
the entire history. Integrating over these disjoint frame intervals
adds at most one sample period at the horizon. That boundary cost
vanishes after division by time. The resulting explicit charge
enters [`beacon_buffer_rate`, `settledBetween_add_beacons_le`,
`excess_le_beacons` and `controller_add_beacons_le`](../lean/Unisono/Bellman/Transit.lean).
The service and clock excess terms in the cost comparison remain open.

The `request delay` row reports two different quantities. The fresh
slot count uses the whole-slot quota q. The margin uses the full source
credit G_full because the [service balance](#using-delivery-credit-for-whole-slot-rounding)
already pays for any rounding deficit. Both use the same clipped wire
cutoffs. Write H for the missed-sample price times the fast sample rate
times `evaluatedShare`. With the [scheduled synchronization charge](#the-sync-guard-and-the-path-mean),
the sufficient test for positive savings is

    margin = G_full − D_wire − H − C_common − callback cost bound − C_best(0, 0)
    U_full + C_best(Z, Z_g) − C_best(0, 0) < margin + V_full.

The evaluator checks the budget before H against the calculation used
for the overlapping probe windows. The fixed clock part C_fixed from
the earlier joint shortfall calculation would leave out a portion of
the synchronization cost here. A positive margin alone does not
establish savings.

For the 48 kHz HiFi replay prior at d ≈ 137.143 ms, g ≈ 1.667 ms and
one permitted retry, charging the propagation band separately costs
19,580.85 slots/s. Recomputing the wire price at the common cutoff
adds 13,112.41 slots/s. This leaves **6,468.44 more slots/s** in the
inequality with the other terms fixed.

The arrows compare `9c8755a` with the calculation that retains
the RTT cutoff for route variation on both probes and data packets.
All columns use the same receiver, deployment, six-pair resolution
and weights.

| HiFi d in ms | Gate | Proof retries | Fresh slots/s before → after | Margin/s before → after |
|---:|---:|---:|---:|---:|
| 137.143 | 1/7 | 1 | 18,573.80 → 18,987.70 | 5,728.22 → 6,142.12 |
| 148.571 | 2/7 | 1 | 23,320.41 → 23,783.89 | 10,474.83 → 10,938.32 |
| 160.000 | 2/7 | 2 | 22,887.36 → 23,354.13 | 10,041.79 → 10,508.56 |
| 182.857 | 2/7 | 2 | 23,449.98 → 23,855.39 | 10,604.41 → 11,009.81 |
| 182.857 | 3/7 | 1 | 24,658.61 → 25,068.23 | 11,813.04 → 12,222.65 |

On the HiFi grid, 157 of 280 margins are positive. The largest
uses 182.857 ms, gate 3/7 and one retry in the proof. All 2,240
margins across the eight profiles increased at the displayed
precision. The receiver still needs a feasible position to use
the resulting playback opportunities.

At the largest six-pair HiFi margin, savings still require

    U_full + C_best(Z, Z_g) − C_best(0, 0) < V_full + 12,222.65

in cost units per second, subject to the rounding of the displayed
estimate. The left-hand side has no proved bound of that size.

At this setting the guarded clock estimate gives the smaller
intercept C₀ = 12,510.57 units/s. Its `guard mixed` output gives
Y² = 47.045 ms², K = K_guard(0) = 80.266 ms² and h = 3.23585.
For b = margin + V_full − U_full > 0, solving
C_guard(Z_g) = c.sync × (Y + √(K + h Z_g))² < C₀ + b gives a
sufficient target for the remaining clock term,

    Z_g < ((√(1 + b/C₀) × (Y + √K) − Y)² − K) / h.

This is a target for the full-prior excess clock energy. It does
not measure audible desynchronization.

Run `unified-eval --proof-prior --profile HiFi --limits-only` and
look for `request delay`. Add `--cdf-pairs 13` or `--cdf-pairs 20` for the finer sweeps.
The resolution changes the sampled deadlines, cutoffs and reserves.
Lean proves the symbolic inequalities over the reals. The Float
calculations do not certify savings or measure actual playback.

#### Paying for clock error with playback on the same route

The wire estimate charges every block in full on a remote route whose
base round trip exceeds the largest clipped cutoff. This can pay for
every miss on that route. If the receiver actually plays, the proof
can use some of that allowance for synchronization. The physical
round trip is available only in the proof and the offline evaluator.

[`heardFrames_le_plays`](../lean/Unisono/Bellman/Output.lean) counts a
source frame captured before T once if any continuous playback step
crosses it. A jump over it earns nothing. A second crossing earns
nothing extra. Let Hⱼ denote this count and u the allowed deviation
from unit speed. For each speaker,

    Hⱼ / (1 + u) ≤ played output slots before T + ceil(f exp(maxClockLogRate) × drain) + 1.

Here drain is the proved latency cap. The last two terms account for
late crossings and the endpoint of a playback step. They are fixed
for the deployment and controller, so their cost per second tends
to zero. Simulated windows use the same first crossings as the
timing score, including those resolved during the extended drain.

Use the same deadline and cutoff in the wire and probe bounds.
For each speaker, let N count source blocks, B be frames per block
and m the whole-slot quota per block. Write W for the wire charge
in frames, including the L frames in late originals. Let I count the
commands guaranteed by receiver feedback, J the commands actually
issued before callback erasure, and U the commands allowed by the
cache and timing bands when motion constraints are relaxed. These
sets are nested, so I ≤ J ≤ U. Let D be the
[disjoint interval count](#counting-service-from-request-inputs).
It satisfies I ≤ D ≤ J. An interval need not identify which slot
issued the command, so D cannot replace I in the selected-slot count.

For each of these sets X, let A(X) count selected fresh opportunities
outside X. Call a route fully charged when it exceeds the cutoff
above. Then W = N B and Z counts selected stale slots. Elsewhere
Z is zero because the probe bound already handles stale slots.
With h = Hⱼ / (1 + u), use

    C(X)   = min(N m, X + L + A(X) + Z)
    g(X)   = N m − C(X)
    demand = C(I) + N (B − m)
    credit = W + max(I, max(D, h) − g(I)).

[`clockRoute_eq`](../lean/Unisono/Bellman/RequestBuffer.lean) adds
the unused quota g(I) back to both sides. The net service cost in
slots becomes N B − W − max(I + g(I), D, h). This takes the strongest
bound independently on each route. For example, if
four commands fill a capped demand of four from a quota of seven,
six commands inferred from playback cannot earn two more slots of
credit. Three slots have already been removed from demand.

Choose any positive split a. The fixed sync price is
c.sync × (1 + a) × ProbeBand.base. The remaining clock charge Q
is c.sync × (1 + 1/a) times the accrued receiver energy on the
first covering steps, with the same speaker normalization and
simultaneous listener count as [the timing proof](../lean/Unisono/Bellman/Timing.lean).
For P = c.missed / R, [`clockBalance`](../lean/Unisono/Bellman/RequestBuffer.lean)
forms a single pair on the whole room before averaging over draws,

    net   = P × Σⱼ (demandⱼ − creditⱼ) + Q
    due   = max(0, net)
    spare = max(0, −net).

The evaluator keeps `shortNet` for the old service cost on routes
within the cutoff. The `credit` column adds `gainShort` and `gainFull`
to the former credit from distinct playback on fully charged routes.
The gains measure the reduction in signed cost (due − spare) in
units/s. `intervalGain` is the part attributable to D after comparing
against I + g(I) and h. In a finite window, `boundary` prices the excess
of max(I, max(D, h) − g(I)) over J wherever positive. Playback during the
drain can otherwise make an improvement look larger than it is.

For example, run the following command from the repository root.

```sh
lean/.lake/build/bin/unified-eval --proof-prior --profile HiFi --runs 1 \
  --seed 4 --warm 40 --history 0 --seconds 12 --drain 3 --windows --trace-levels
```

The feedback intervals accounted for five extra commands over 24
speaker-seconds. The signed service charge fell by 0.208333 units/s.
With seed 0 the intervals accounted for 470 extra commands, but the
first covers already earned that credit. The charge stayed the same.
These Float checks compare bounds on identical playback in each run.

**Error from estimating service.** Keep W and the timing charge
fixed. Replacing the estimate max(I + g(I), D, h) by J + g(J)
gives the balance at the actual commands. The excess of the
estimated signed cost over this balance is at most

    width = P × max(0, Σⱼ (U + g(U) − max(I + g(I), D, h)))
          ≤ P × Σⱼ (U − I).

The opposite error is at most P times the sum of the fixed endpoint
allowances above. [`clockBalance_error` and `clockError_rate`](../lean/Unisono/Bellman/RequestBuffer.lean)
carry both directions through a change of sign between due and spare.
The endpoint error has zero long-run rate.

If Kⱼ counts output slots, width also satisfies

    width ≤ P × max(0, Σⱼ max(Kⱼ, N B) − Σⱼ max(D, h)).

The [capacity bound](../lean/Unisono/Bellman/DeadlineBalance.lean)
absorbs the integrable startup difference between these counts.
[`serviceWidth_rate_add_coverage`](../lean/Unisono/Bellman/RequestBuffer.lean)
then gives the following inequality under the full prior, with no
assumed success rate for the receiver.

    limsup E[width] / T + liminf E[P × Σⱼ max(D, h)] / T ≤ cost of silence.

This controls the error from substituting the service estimate in
the settled part of `betweenLoss`. It leaves actual coverage and
timing costs to be bounded.

[`clockCost_le`](../lean/Unisono/Bellman/RequestBuffer.lean) also gives a
simpler upper bound. Only the routes still short of full wire payment
can incur an exposure charge. The remaining clock term uses all the
first covers on the fully paid routes together.

    loose = P × Σ_short (A(I) + N (B − m)) + max(0, Q − P × Σ_full Hⱼ / (1 + u)).

Let U_joint be the limsup of the prior integral of due divided by T,
and V_joint the corresponding liminf for spare. The integral and
division precede the horizon limit. [`controller_add_clock_le`](../lean/Unisono/Bellman/Transit.lean)
gives the sufficient savings test

    joint budget = G_full − D_wire − H − C_common − callback cost bound
                   − c.sync × (1 + a) × ProbeBand.base
    U_joint < joint budget + V_joint.

The theorem is an inequality over the full prior. The strict test
remains open. [`settledBetween_add_clock_le` and `excess_le_clock`](../lean/Unisono/Bellman/Transit.lean)
use the same payment for the settled part of `betweenLoss`. The
comparison to any admissible policy still includes unsettled decisions.

[`playback_clock_split`](../lean/Unisono/Bellman/Transit.lean)
lets all three comparisons use the [per-speaker moments](#which-probes-cover-playback)
for the fixed latency and tracking terms in H. Passing an empty
deadline list gives the original admission allowance. The clock
prefix Q, service demand and spare credit stay the same for either
choice. This keeps the entire joint balance available for bounding
the error on the actual first crossings.

The HiFi Float calculation chooses a = block duration / √ProbeBand.base.
At 182.857 ms, 3.333 ms and two proof retries on the six-pair grid, it
charges **7,450.00** fixed sync units/s and **149.60** units/s for
each ms² of receiver energy per second. The budget of **16,070.39**
would cover about 107.42 ms² per second if service and credit canceled.
This energy measures the interval used by the proof. The actual
squared synchronization error can be much smaller.

The `joint budget` column and the table below use the admission allowance.
For the same HiFi row, the latency and tracking reductions from
`playback timing` add 6.91 units/s, bringing the budget to **16,077.30**.

| Profile | Positive budgets on 280 settings | Largest joint budget per second |
|---|---:|---:|
| Unit | 280 | 25,840.34 |
| HiFi | 193 | 17,283.23 |
| Live | 272 | 17,352.62 |
| LipSync | 0 | −218,949.69 |
| Monitor | 0 | −50,492.13 |
| Video | 0 | −42,299,728.90 |
| Smooth | 272 | 17,344.47 |
| Stage | 0 | −78,442.66 |

On the six-pair HiFi grid 193 of 280 budgets are positive. The 157
positive scheduled margins above use a different residual. Neither
count estimates the fraction of draws with successful playback.
A negative budget means the proof would need additional credit or
a tighter charge. These diagnostics leave the target weight region
unchanged.

For the four profiles with no positive budget, this calculation
would still run out of room if the probe and synchronization charges were zero.
The 48 kHz silence reference is 48,000 units/s. One term in
[`timingCharges`](../lean/Unisono/Bellman/Kernel.lean) already
exceeds it. The right column shows the corresponding term on one
12-second cold start with seed 0, `--history 0` and three seconds
of drain. The simulation has no bearing
on the validity of the long-run bound.

| Profile | Term | Allowance per second | Replay per second |
|---|---|---:|---:|
| LipSync | Target tracking | 241,309.92 | 364.77 |
| Video | Target tracking | 42,287,147.62 | 4,248.94 |
| Monitor | Latency | 57,857.54 | 4,308.81 |
| Stage | Latency | 82,993.82 | 15,715.20 |

These are coarse finiteness bounds. Tracking uses the extremes
of the allowed delay interval. Latency uses the smaller of the
absolute delay guard and a bound on playback commands. To make
progress here the proof needs to use how the controller distributes
delay over time. Tightening the probe failure probability alone
cannot close these four deficits.

To check the balance on individual draws, use the default six-pair
grid and run each seed from 0 through 63.

```sh
for seed in $(seq 0 63); do
  lean/.lake/build/bin/unified-eval --proof-prior --profile HiFi \
    --warm 40 --history 0 --seed "$seed" --runs 1 --seconds 12 --drain 3 --windows
done
```

Read `ClockBalance` at `deadlineMs=182.857143 gate=2/7` alongside
`Playback`. The credit is part of the proof. It never changes the
playback score. In the earlier 64-draw run this setting gave zero due
and mean spare credit of 17,428.67 units/s. The stronger count increased
spare credit on 31 draws. The mean increase across all 64 was 32.28
units/s. The `boundary` allowance was zero on every draw here.
The simpler upper bound `loose` averaged 161.43 units/s and reached
1,308.64 units/s on seed 29.
Bounding its full-prior rate below the budget would suffice without
using any spare credit. These finite windows cannot establish that
inequality. Rare failures and the behavior over long horizons still
matter.

On seed 16, both routes were charged in full. The 1,151,994 distinct
speaker-frame pairs earned 47,959.78 units/s. The command test added
39.13 units/s. The receiver clock charge was 13,957.41 units/s.
This exceeded the budget then in use, 9,536.50 at this cutoff with two
proof retries. Including the credit left zero due and 34,041.50 spare.
On seed 11,
neither route was charged in full. The 277.14 units/s of spare service
covered 1.72 of clock cost.

Seed 29 accounted for 55% of the total improvement. Neither route
was charged in full. In `SourceBalance`, the spare credit at the
actual commands was 6,659.66 units/s, compared with 5,503.29 from
feedback alone. Distinct playback added 1,137.53 units/s. This
reduced the service overcharge from 1,156.38 to 18.84 units/s and
the width from 1,202.38 to 64.84 units/s. The receiver still had
1,626 silent output slots on that draw.

On seed 0, 6.70% of the output slots were silent despite zero due.
The wire estimate had already allowed for losing both streams.
Even a proof of savings would leave open how close the controller
comes to the best admissible policy.

#### Separating propagation from excess clock error

A long base round trip can make the receiver's clock interval wide
even when all probes arrive. The two directions share part of that
delay. [PathBalance](../lean/Unisono/Bellman/PathBalance.lean)
prices their difference under the full prior, then charges the excess
only on frames actually heard. This changes the comparison with
silence and with other policies. It leaves playback and scoring alone.

Write E = exp(maxClockLogRate), s = f/E and C = c.sync × (1 + 1/a).
For a remote speaker let b be E times its zero-delay clock radius.
Let t and o be the base round trip and signed midpoint offset, both
zeroed when the path is excluded by the admission bound. Then

    z = b + (E − 1)t/2 + |o|
    A = min(C b², c.missed × s / (1 + u))
    bill = C × pathMoment − A × longRttMass(cut).

For local speakers all three quantities are zero. On a participating
route, the known travel time common to the two legs cancels from the
midpoint allowance. The resulting squared path credit is at most z².
`moment_bound` bounds the expectation of z² using the joint moment
of round trip and directional split. It needs no deadline rounding.
`net_charge` then deducts A only on fully charged routes. The kernel
uses a lower bound on the probability of those routes. The first cap
in A ensures that the deduction never exceeds the path charge.

On each frame, subtract the path credits of the listeners from the
joint receiver energy before taking the positive part. This is
`ProbeGrid.jointExcess`. The new balance replaces Q above with

    overrun = C × accruedFrames(jointExcess / R)
    spent   = Σ_full Aⱼ × Hⱼ / (s R)
    Q_path  = overrun + spent.

Why add back `spent`? Each source frame lasts at most 1/s seconds.
The deduction can therefore cost at most A/s on a heard frame. The
second cap in A limits this to c.missed / (1 + u). The theorem
`spent_le` checks the total against the first-crossing credit on
each prefix. Only unused credit can cover the excess. The simpler
`cost_le` bound keeps the short-route service term from `loose`
and replaces its timing term with the positive part of overrun
minus that unused credit.

[`settledBetween_add_paths_le`, `excess_le_paths` and `controller_add_paths_le`](../lean/Unisono/Bellman/Transit.lean)
use this same split. The mean bill across speakers is a bounded rate.
The fixed endpoint allowance for first crossings vanishes after division
by the horizon. As above, let U_path and V_path be the upper rate of
expected due and the lower rate of expected spare, now using Q_path.
A sufficient test for savings is

    U_path < joint budget − mean(bill) + V_path.

The following Float values are in cost units/s. Each row uses the
largest `path budget` among the same 280 settings and the admission
allowance for latency and tracking. The gross charge omits the
deduction. The last column is the joint budget less the bill.

| Profile | Positive budgets | Gross | Bill | Path budget |
|---|---:|---:|---:|---:|
| Unit | 280 | 0.32 | 0.26 | 25,840.08 |
| HiFi | 183 | 1,420.96 | 1,333.07 | 15,950.16 |
| Live | 271 | 1,073.97 | 947.96 | 16,404.66 |
| LipSync | 0 | 1,063.93 | 939.30 | −219,888.99 |
| Monitor | 0 | 2,270.44 | 2,002.64 | −52,494.77 |
| Video | 0 | 2,040.04 | 1,846.56 | −42,301,575.47 |
| Smooth | 271 | 1,073.97 | 947.96 | 16,396.51 |
| Stage | 0 | 2,368.30 | 2,081.98 | −80,524.64 |

The HiFi row uses 182.857 ms, gate 3/7 and one retry in the proof.
The 87.89 units/s deducted from the fixed charge cannot be counted as
a reduction in expected loss. The new residual includes the amount
spent, and a positive budget alone says nothing about its rate.
This deduction applies to the balance only. All eight
[upper estimates](#which-probes-cover-playback) remain coarse finiteness bounds.

**What the outstanding charge measures.** For example, run

```sh
lean/.lake/build/bin/unified-eval --proof-prior --profile HiFi --runs 1 \
  --seed 13 --net-tilt 3 --warm 40 --history 0 --seconds 12 --drain 3 --windows
```

This deliberately stressed draw had zero misses and a measured total
loss of 1,081.72 units/s. At 160 ms and gate 2/7, `ClockBalance` showed
87,164.11 units/s due. In `PathBalance`, the excess clock charge of
93,209.48 and the transfer of 420.67 used all 47,992.96 units/s of
credit and left **45,637.19 units/s due**. The fixed path bill is
accounted for separately under the prior. Even the smaller outstanding
charge exceeds the entire measured loss on this draw.

Conversely, seed 0 with `--net-tilt 0 --warm 0` had zero due while
6.13% of its output slots were silent. The credit counts first
crossings, including frames resolved in the drain. Read `Playback`
and `OutputGaps` for actual quality. These are individual windows,
before importance weighting. Neither estimates the long-run rate.

#### Paying for timing from receiver estimates

The previous test charges the latency guard and the target extremes
even when the receiver plays close to the target. The following test
uses the receiver's delay estimate and its uncertainty at the first
crossing of each source frame. The playback algorithm is unchanged.

For a covered frame let z be the receiver's delay estimate, w its
clock and interpolation allowance, m the mean estimate among the
speakers covering this frame, and L the target at capture. Let k
count speakers covering the frame and R count all speakers. Compute

    h = 0 if k < 2, otherwise k/R
    S = h (|z − m| + w)²
    A = max(0, z) + w
    T = (|z − L| + w)².

Set all three to zero on a speaker that never covers the frame.
The sum of squared time differences over pairs is at most k times
the sum of squared deviations from a common center. The pair cost
divides by R². [`Readout.sharedSpread_sq`](../lean/Unisono/Bellman/Readout.lean)
uses h to apply this inequality. A solo frame has no pair to
synchronize and still pays latency and tracking.

There is a second estimate of the same delay. The receiver can
compute it once per callback using two running extrema from
[locally received packets](#pricing-the-receivers-clock-correction).
Let [l, u] be the resulting interval for the sender clock minus
the receiver clock, widened for drift through the last output.
At the start of the block the applied correction is δ. Its change
within the block is at most v. If the previous absolute error bound
is r, the possible correction to add lies in the intersection

    lo = max(−r, l − δ − v)
    hi = min( r, u − δ + v)
    x = (lo + hi)/2
    q = (hi − lo)/2.

Without a reply use x = 0 and q = r.
[`ProbeBand.adjustment_le`](../lean/Unisono/Bellman/ClockBand.lean)
proves containment and |x| + q ≤ r on every played endpoint.
For any candidate adjustment y, the worst error over this interval
is q + |y − x| by `recenter_max`. The midpoint minimizes that
worst case. A posterior mean would also use the probabilities
within the interval. The endpoints need not be equally likely.

[`Readout.adjusted_error`](../lean/Unisono/Bellman/Readout.lean)
bounds the physical delay error around z + x, using q and the
clock stretch of the adjusted estimate. Recompute m and S for
the adjusted readings. Compare the **room averages** of S from
the two estimates on each frame and take the smaller one.
Each calculation uses a single common center for the room.
In this first bound latency and tracking retain the original reading.
The proof accounts for device error separately in both calculations.
`refinedSpread_sq` gives the per-frame formula and
`refinedSpread_rate_le` bounds its full-prior long-run rate
by the previous finite rate. Neither the controller nor the
scoring of playback changes.

Average over **all** speakers, then sum with capture durations over
the prefix. Write Sₜ, Aₜ and Tₜ for these totals. Only the proof
and the offline evaluator use the common mean, eventual coverage
and true target. No receiver sees another speaker's estimates.

Let d = √Readout.deviceSq, the RMS allowance for device timestamps.
For any a, b > 0, [`Readout.reading_split`](../lean/Unisono/Bellman/Readout.lean)
splits the three timing costs into a device charge with a full-prior
rate bound D and a charge Qₜ on the same prefix as the playback credit.

    D = c.sync × (1 + a) d² + c.latency × d + c.tracking × (1 + b) d²
    Qₜ,separate = c.sync × (1 + 1/a) Sₜ + c.latency × Aₜ + c.tracking × (1 + 1/b) Tₜ

For example, splitting (x + y)² into (1 + a)x² + (1 + 1/a)y²
adds (a x − y)²/a. Here x is the frame's RMS device error allowance
and y is the square root of the frame's mean S. The bound keeps
the unscaled device allowance since √h ≤ 1. Tracking gets its
own ratio b. The device term has a duration-weighted second-moment
bound, so its accumulated expectation grows at most linearly in
the long-run comparison. A particular draw can have larger device
errors than the prior rate bound D allows on average.

**One delay per listener in each pair.** Maximizing latency and
tracking separately can put the same speaker at opposite ends of
its delay interval. A second bound uses both readings for all three
terms. Intersect the two intervals for each listener. If they are
disjoint, use the larger lower endpoint as a singleton.
[`delayRange_residual`](../lean/Unisono/Bellman/PairTiming.lean)
proves that subtracting one signed error within the device allowance
puts the true delay in the resulting interval, even in this last case.
The proof uses the same error for that speaker in every pair. The
variance identity bounds the contribution of all those errors by
the same room mean square used in D.

For R ≥ 2, let x and y range over the two listeners' intervals.
For each unordered pair compute

    B(x)   = [c.latency × max(0, x) + c.tracking × (1 + 1/b) × (x − L)²] / [R(R − 1)]
    P(x,y) = c.sync × (1 + 1/a) × (x − y)² / R² + B(x) + B(y).

With one listener use just B for that listener. With neither use
zero. [`Room.charge_eq`](../lean/Unisono/Bellman/PairTiming.lean)
counts every B exactly R − 1 times, including pairs with an absent
peer. The synchronization term counts only pairs that heard the frame.

P is convex in each delay separately. [`PairPrice.worst_isGreatest`](../lean/Unisono/Bellman/PairTiming.lean)
proves the maximum over the two intervals is attained at one of the
four corners. For example, with both intervals [0, 2], L = 2 and unit
coefficients on all three terms in P, the corner costs are 8, 10, 10
and 4. Maximizing the three terms separately gives 16. The interval
calculation says nothing about the probability of a particular corner.

For each frame sum the pair maxima, then take the smaller of that
sum and the separate room bound. Different pairs can require conflicting
delays for a shared listener, so the pair sum can be larger. With one
speaker keep the separate bound. Weight these minima by capture
duration and sum to obtain Qₜ,local.

**How does clock estimation enter the loss?** Let s be the request
time of the block containing the right endpoint k of the first crossing.
Let f be the sample rate, o the receiver's estimate of its device origin
and (α, β) the affine map used by the playback guard. The signed error
in seconds, with the sign chosen to correct the guard prediction, is

    offset(s) = sender clock at s − receiver clock at s
    correction(k) = α + β k/f − (o + k/f)
    δ = offset(s) − correction(k)

The receiver sees the correction. Only the proof and offline evaluation
use the true offset. Adding δ to z replaces the affine prediction by
the relative offset at this request while retaining the actual position
chosen by the controller. With E = exp(maxClockLogRate),
[`offsetAtRequest_le`](../lean/Unisono/Bellman/ClockBand.lean) bounds the
remaining relative clock drift until output by

    r = (E² − 1) E² (speaker lead + output block duration)

Use r = 0 on the sending host. The new interval has center z + δ and
radius E (r + (E − 1) |z + δ|) + E/f. Intersect it with the original
interval by the same rule as above. The device charge D is unchanged.

For two listeners let g be the difference of the guard predictions and
e the difference of their δ values. Their corrected difference is g + e.
[`worst_decomposition`](../lean/Unisono/Bellman/PairTiming.lean) gives the
sync square in the maximizing pair cost. If the maximizing delays differ
by g + e + v, the square is

    g² + e² + 2 g e + 2 (g + e) v + v².

The first three terms are reported by `RequestReading` as `controlMs2`,
`estimationMs2` and `interactionMs2`. Their sum is `spreadMs2`. The row
weights unordered pairs by capture duration and divides by R² and the
window duration. It excludes absent pairs. The last two terms account
for moving to the maximizing delays. Latency and tracking use those
same delays. Neither interaction is assumed to average to zero.
This accounts for a fixed playback trajectory. Changing the estimator
can change which frames are played and where the controller places
them, so a lower mean squared clock error alone cannot certify a lower
total loss.

Take the minimum of the local charge and the new pair sum **on each
frame** before accumulating by capture duration to get Qₜ. With one
speaker keep the local charge. [`Readout.reading_rate_le`](../lean/Unisono/Bellman/Readout.lean)
gives a coarse finiteness bound using the receiver guard, clock error
cap and prior second moment of the target. [`RequestBuffer.reading_rates_le_local`](../lean/Unisono/Bellman/RequestBuffer.lean)
proves the full-prior long-run debit cannot increase and the credit
cannot decrease when replacing Qₜ,local by Qₜ. The extra work is
quadratic in R in the offline evaluator. The receiver does no extra work.

Use Qₜ in place of Q in `clockBalance` above. Let U_read and V_read
be the resulting upper rate of `due` and lower rate of `spare`.
Only the device charge is separated from this timing calculation.
No independence between clock error, delivery and playback is used.
[`Transit.controller_add_reading_le`](../lean/Unisono/Bellman/Transit.lean)
gives the full-prior comparison and the following sufficient test.

    fixed = D + roughness bound + extra skip bound + callback cost bound + D_wire + H
    controller cost + G_full + V_read ≤ silence cost + fixed + U_read
    reading budget = G_full − fixed
    U_read < reading budget + V_read  ⇒  controller cost < silence cost

[`settledBetween_add_reading_le` and `excess_le_reading`](../lean/Unisono/Bellman/Transit.lean)
use the same balance for the settled component of `betweenLoss`.
The settled comparison omits the callback term. The comparison
against an arbitrary admissible policy still includes the cost of
unsettled decisions. Neither comparison supplies a numerical upper
bound on the unpaid rate small enough to prove savings.

The evaluator uses a = block duration / d and b = RMS target / d,
with a unit ratio if its numerator or denominator vanishes. These
are offline choices. `--proof-prior --limits-only` uses the same
280 proof settings per profile as the preceding table. The results
below give the best `reading budget` in cost units per second. Each
maximum uses the displayed gate. The retry column is a proof
threshold. It has no effect on packets sent or playback decisions.

| Profile | Deadline in ms | Gate | Proof retries | Positive budgets | Largest reading budget |
|---|---:|---:|---:|---:|---:|
| Unit | 251.43 | 3/7 | 1 | 280 | 25,861.23 |
| HiFi | 182.86 | 3/7 | 1 | 229 | 22,847.97 |
| Live | 251.43 | 3/7 | 1 | 280 | 25,385.25 |
| LipSync | 251.43 | 3/7 | 1 | 280 | 25,380.15 |
| Monitor | 251.43 | 3/7 | 1 | 279 | 25,165.74 |
| Video | 251.43 | 3/7 | 1 | 259 | 22,586.80 |
| Smooth | 251.43 | 3/7 | 1 | 280 | 25,377.10 |
| Stage | 251.43 | 3/7 | 1 | 260 | 24,249.41 |

For HiFi the same proof setting at `9c8755a` gave 22,438.35 units/s.
Retaining the RTT cutoff for probe delay raises this to 22,655.94.
Applying it to packet delivery raises it to 22,847.97. The receiver
and the definition of the residual are unchanged across these three
calculations.

This budget leaves latency and tracking in the residual. To compare
it with the joint budget, include the matching unpaid cost and spare
credit in each. Proving savings still requires a bound on the full-prior
rates U_read and V_read.

The replay table below uses gate 2/7 and seeds 0 through 7 for each
profile. It predates the Gaussian second moment and queue window
refinements. It uses the deadlines from revision `d8c80a7`, including
160 ms for HiFi, Video and Stage. The other five deadlines still
match the table above.
For example, run

```sh
lean/.lake/build/bin/unified-eval --proof-prior --profile Video \
  --warm 40 --history 0 --seed 0 --runs 1 --seconds 12 --drain 3 --windows
```

`ReadingPrice` reports the three terms of the separate charge.
`JointReading` compares that total with Qₜ,local per second.
`ReadingBalance` applies Qₜ,local to the same service and playback events
as `ClockBalance`. Compare the **measured silent fraction** from
`OutputGaps` with the unpaid charge. These finite draws do not
estimate the long-run error with a known precision.

The table gives means in cost units per second. Both calculations
use the same playback, service charge and credit on every draw.

| Profile | Separate timing | Combined timing | Due with separate timing | Due with combined timing |
|---|---:|---:|---:|---:|
| Unit | 2.060 | 2.059 | 0 | 0 |
| HiFi | 2,835.504 | 2,626.781 | 0 | 0 |
| Live | 828.745 | 780.385 | 0 | 0 |
| LipSync | 794.552 | 730.270 | 0 | 0 |
| Monitor | 3,456.341 | 3,280.169 | 192.850 | 180.306 |
| Video | 1,108.858 | 827.541 | 0 | 0 |
| Smooth | 828.095 | 779.718 | 0 | 0 |
| Stage | 10,827.444 | 10,407.264 | 2,418.901 | 2,405.743 |

The timing charge fell in all 64 replays. On Stage, the mean fell by
420.18 units/s, yet the mean unpaid cost fell by just 13.16 units/s.
Only seeds 2, 4 and 7 had any cost left to pay. The larger savings
on the other draws increased spare credit. The proof uses both rates.

| Profile | Runs with silence | Silent slots / 9,215,967 | Silent fraction | Extra skips | Maximum due/s |
|---|---:|---:|---:|---:|---:|
| Unit | 3/8 | 93,801 | 1.018% | 32,012 | 0 |
| HiFi | 4/8 | 80,270 | 0.871% | 63 | 0 |
| Live | 5/8 | 259,441 | 2.815% | 271 | 0 |
| LipSync | 5/8 | 265,890 | 2.885% | 276 | 0 |
| Monitor | 8/8 | 311,318 | 3.378% | 12 | 1,164.94 |
| Video | 7/8 | 300,137 | 3.257% | 11 | 0 |
| Smooth | 5/8 | 259,425 | 2.815% | 274 | 0 |
| Stage | 8/8 | 348,876 | 3.786% | 22 | 6,526.01 |

Each profile reuses the same eight worlds. The denominator pools
both speakers over those worlds. All eight profiles beat silence on
each replay, even though some draws have long audible gaps.

For Video on seed 0, 263,709 of 1,151,995 output slots were silent
(22.89%). The longest gap was 133,195 slots, about 2.77 seconds at
48 kHz. An additional 11 frames were charged at jumps. The controller
reported no audio at the candidate positions on every silent slot.
The 95th percentile of one-way transit for delivered fresh audio
was 1,017 ms. Mean latency on played frames was 51.90 ms.

Here `SlotChoice` found no single replacement that would have turned
a silent slot into a play with zero misses given the preceding state.
This leaves open whether earlier buffering or transmission decisions
could have prevented the gap. Both routes were already charged in
full. Playback earned 36,983.96 units/s of credit. The timing charge
fell from 547.69 to 429.95 units/s, leaving zero due in both cases
even on this poor draw.

The listener count matters in the tails. Repeat the warmed run with
`--profile HiFi --seed 14 --net-tilt 3 --transit-us 2000000`.
One speaker lacked fresh synchronization throughout the window.
The other missed one slot and skipped 280 source frames.
No pair played together, so the receiver part of the sync charge
is zero. The separate allowances for latency and tracking were 10.23
and 221.95 units/s. Using the same delay for both reduced their sum
from 232.18 to 231.67 units/s. Including the signed request error
reduced the charge to 221.71 units/s.
The separate device allowance remains. With this different transit
allowance the best of the 280 reading budgets is still negative
(−1,524.25 units/s at 160 ms, gate 1/7 and one proof retry).
Savings would require spare credit or a lower fixed charge. This
tilted draw gives no estimate of failure frequency.

#### Signed clock errors on the same playback

`RequestReading` compares Qₜ,local with Qₜ. `RequestBalance` uses Qₜ for
the corresponding debit and credit. Here is one startup draw per
profile, with the same seed, hardware and prior in all eight runs.
Each row compares two proof calculations on one trajectory.

```sh
lean/.lake/build/bin/unified-eval --proof-prior --profile HiFi \
  --warm 0 --history 0 --seed 0 --runs 1 --seconds 12 --drain 3 --windows
```

| Profile | Local charge/s | With request errors/s | Control (ms²) | Estimation (ms²) | Interaction (ms²) | Spread (ms²) |
|---|---:|---:|---:|---:|---:|---:|
| Unit | 1.051 | 1.043 | 0.00304 | 0.00258 | −0.00226 | 0.00336 |
| HiFi | 2,099.77 | 121.83 | 0.00079 | 0.00226 | 0.00003 | 0.00308 |
| Live | 661.84 | 334.42 | 0.00182 | 0.00675 | −0.00092 | 0.00765 |
| LipSync | 726.66 | 398.14 | 0.00233 | 0.01168 | 0.00228 | 0.01629 |
| Monitor | 4,622.66 | 4,312.63 | 0.00200 | 0.01288 | −0.00103 | 0.01385 |
| Video | 6,237.85 | 4,628.58 | 0.00158 | 0.01148 | −0.00047 | 0.01260 |
| Smooth | 663.41 | 334.58 | 0.00301 | 0.00675 | 0.00017 | 0.00993 |
| Stage | 16,563.92 | 15,730.16 | 0.00162 | 0.01148 | −0.00042 | 0.01267 |

At 160 ms and gate 2/7 the HiFi replay already had zero due.
The reduced charge increased spare credit from 45,860.10 to 47,838.03
units/s. Playback still missed 69,443 of 1,132,566 output samples
(6.13%). Each speaker had a single silent run. In 64,163 slots the
first target was still before the start of the stream. The remaining
5,280 slots lacked fresh synchronization. This example shows why the
balance alone cannot measure playback quality.

On the same HiFi command with `--warm 40 --seed 13 --net-tilt 3`,
both speakers played continuously in the scored window. Mean latency
on played frames was 2,008.28 ms. At 160 ms and gate 2/7 the charges
in cost units/s were

| Calculation | Timing | Due | Spare |
|---|---:|---:|---:|
| Local readings | 206,235.01 | 158,242.06 | 0 |
| Including signed request errors | 2,601.93 | 0 | 45,391.03 |

The 13.363 ms² of corrected spread came from 0.118 ms² of predicted
spread, 13.638 ms² of estimation error and −0.393 ms² of interaction.
The measured loss stayed at 1,081.72 units/s. The timing charges exclude
the common device allowance. This is a single tilted draw before
importance weighting. Proving savings still requires controlling the
joint service and timing balance over the full prior, including draws
with little playback credit.

#### Paying for timing on each source frame

How much synchronization, latency and tracking error can a frame
afford before playing it costs more than the missed samples it saves?
[`CrossingBalance`](../lean/Unisono/Bellman/CrossingBalance.lean)
uses the same request readings as above. The calculation is offline.
It changes neither the objective nor the receiver's decisions.

For source frame i, let hᵢ count the speakers that play it. Let qᵢ be
its contribution to Qₜ, including its capture duration. Let M be the
price of a missed output sample, R the number of speakers and u the
speed bound. For frames captured before T, compute

    valueᵢ   = M × hᵢ / (R × (1 + u))
    excessₜ  = Σᵢ max(0, qᵢ − valueᵢ)
    savedₜ   = Σᵢ max(0, valueᵢ − qᵢ)
    Qₜ + savedₜ = Σᵢ valueᵢ + excessₜ

Only the first continuous crossing counts for each speaker. A fast
step can cross two frames. Dividing by the maximum speed 1 + u
converts the count to a conservative number of rendered output
samples, up to a boundary at T. `value_le_rendered` bounds the
total credit by the value of actual playback before T plus at most
M × `crossingEdge`. This edge covers a final endpoint and the source
frames that could still play during the drain. It is independent of
T and vanishes after division by T in the limit. A command erased
at the device earns no playback credit.

Write Sₜ for the expected cost of silence on that prefix. E below
is Lean's nonnegative lower integral under the entire `UnifiedWorld`
law. It agrees with expectation for measurable quantities. The
proof keeps the two integrals separate and needs no measurability
assumption on the new positive parts.
The fixed charge includes the device allowance D from the reading
split, the bound on changes of speed and the extra skip bound.

    J = limsupₜ max(0, Sₜ + E[excessₜ] − E[savedₜ]) / T
    controller cost ≤ J + fixed
    device floor + limsup of all Bellman losses ≤ J + fixed

`controller_le_joint`, `settledBetween_le_joint` and
`allLosses_le_joint` give these comparisons for arbitrary symbolic
weights and positive reading split parameters. The same right side
bounds the settled portion of `betweenLoss`. The loss comparison
retains the hypotheses on the device floor witness. No rate of
successful delivery or playback is assumed.

The sum in J keeps both expectations on the same horizon.
If X is the upper rate of expected excess and V the lower rate of
expected unused credit, `jointRate_add_saved_le` gives

    J + V ≤ silence cost + X
    fixed + X < V  ⇒  controller cost < silence cost

The excess is bounded by the receiver's timing charge, which has
a finite rate by `Readout.reading_rate_le`. Even the upper rate of
unused credit is bounded by silence. These facts establish finiteness.
The strict inequality is open. The estimates using packet deadlines
above can still help to prove coverage. Adding that credit here
would count some output samples twice.

The evaluator's `CrossingBalance` row reports all prices per second.
Its `margin` is `saved − excess − fixed`. This mixes a finite window
with long-run allowances. In particular, in a cold Unit run on seed
0, the scored output window ended before some of its source frames
played. The margin was 47,870.75 units/s while `Playback` reported
45,397.91 units/s saved. Use `Playback` for the measured saving.

For the warm runs, replay seeds 0 through 7 on each profile with
`--proof-prior --runs 1 --warm 40 --history 0 --seconds 12 --drain 3
--windows --trace-levels`. These are the same eight synthetic worlds
at each set of weights. Prices below are means in cost units/s.
The final column compares actual loss with silence in the scored
window. Rounding follows averaging.

| Profile | Value | Timing Q | Excess | Saved | Fixed | Margin | Measured saving |
|---|---:|---:|---:|---:|---:|---:|---:|
| Unit | 47,572.76 | 2.04 | 0.00 | 47,570.72 | 88.07 | 47,482.64 | 47,342.70 |
| HiFi | 47,544.76 | 234.37 | 0.00 | 47,310.39 | 2,420.16 | 44,890.22 | 47,467.85 |
| Live | 46,609.06 | 372.13 | 0.00 | 46,236.93 | 564.05 | 45,672.87 | 46,283.14 |
| LipSync | 46,574.99 | 297.09 | 0.00 | 46,277.91 | 569.15 | 45,708.76 | 46,345.58 |
| Monitor | 46,327.57 | 2,781.11 | 0.00 | 43,546.45 | 783.56 | 42,762.89 | 43,590.87 |
| Video | 46,399.42 | 114.52 | 0.00 | 46,284.90 | 3,362.50 | 42,922.40 | 46,339.90 |
| Smooth | 46,609.15 | 372.30 | 0.00 | 46,236.85 | 572.20 | 45,664.64 | 46,283.11 |
| Stage | 46,153.24 | 9,313.45 | 0.00 | 36,839.80 | 1,699.89 | 35,139.91 | 36,961.44 |

All 64 windows reported zero excess to nine decimal places. This
also held for seed 0 from a cold start on each profile and the warm
HiFi stress run with `--seed 13 --net-tilt 3`. Setting X to zero in
the theorem would require controlling the tail of the timing charge
over the full prior. A finite set of draws cannot justify that step.

HiFi seed 0 earned a margin of 42,206.48 units/s despite a gap
of 60,324 samples on one speaker, about 1.26 seconds at 48 kHz.
Of the 80,269 silent output slots across the eight HiFi windows,
77,233 occurred on that draw. A silent output pays the miss price
even when every frame that did play covered its timing charge.

#### From timely delivery to playback

The [network calculation](../lean/Unisono/Bellman/Transit.lean)
gives a lower bound G on the long-run rate of eligible output slots,
averaged over speakers. A slot is eligible when the callback is still
open, the reference block met its delivery deadline, the slot is in
that block's quota, the interpolation window is in cache and the clock
is fresh. The controller may still be unable to reach the right position
without violating a speed limit or timing guard.

For a prefix ending at T let Aₜ be the eligible slot count per speaker.
Let Uₜ count eligible slots on which `Service.forcedAt` could not
guarantee a command from the history of local offers. For each speaker,
`RequestBuffer.selectedFresh_le_played` and `freshIdle_le` prove

    eligible slots ≤ rendered slots + eligible slots left silent
    eligible slots left silent ≤ eligible slots without a guarantee

These tests apply to the implemented receiver, including retries after
gaps. Late callbacks have already been removed from G. The proof does
not charge them again.

Credit for the same playback must be shared with the preceding
first-crossing estimate. Choose any s between zero and one as the
share reserved for delivery. With the same missed sample price M,
frame prices qᵢ, values and fixed charges as above, compute

    tailₜ(s)  = Σᵢ max(0, qᵢ − (1 − s) × valueᵢ)
    debitₜ(s) = tailₜ(s) + s × M × Uₜ
    D(s)      = limsupₜ E[debitₜ(s)] / T

[`CrossingBalance.reserve_payment`](../lean/Unisono/Bellman/CrossingBalance.lean)
shows that Qₜ + s × M × Aₜ fits within the rendered credit, the fixed
crossing edge and debitₜ(s). At s = 0 the tail is the original per-frame
excess. At s = 1 it is the entire request timing charge Qₜ. All s use
the same playback. The proof uses the lower integral of the combined
debit without an independence assumption.

`reserveRate_eq_recurring` lets the proof omit slots before each
speaker's initial cutoff from Uₜ. Their entire contribution is at most
s × M × `startupAllowance`, which has finite expectation independent
of T. Dividing by T removes this term. The receiver retains all its
state, the first frame still pays for timing, and a later restart never
resets the cutoff.

The three comparisons in `Transit` share the same right side. They hold
over the full prior under the delivery, cache, beacon and hardware
conditions of `beacon_selected_rate`, with arbitrary symbolic weights
and positive reading split parameters.

    controller cost + s × M × G ≤ silence cost + fixed + D(s)
    settled receiver losses + closed rate + s × M × G ≤ silence cost + fixed + D(s)
    device floor + all Bellman losses + s × M × G ≤ silence cost + fixed + D(s)

`controller_add_reserve_le` proves the first comparison.
`settledBetween_add_reserve_le` uses the upper limit of the settled
part of `betweenLoss` for arbitrary handover horizons. The closed rate
is the lower rate of the compulsory callback cost already removed from
those decisions. `allLosses_add_reserve_le` uses the upper limit of all
losses with the usual device floor witness.

`below_silence_of_reserve` needs **D(s) < s × M × G − fixed**.
This last step is open. `reserveRate_finite` uses all of the timing
charge and allows every slot to be unconfirmed. It only proves
finiteness. The established upper bound still exceeds silence on all
eight profiles.

With `--windows`, `service reserve /s` reports the budget on the
right of this strict test for each probe deadline, using the best
eligible rate from the tested gates and retry bounds. `ServiceReserve`
reports the actual window credit s × M × Aₜ / T, the timing tail and
the debit per second. `actualDebit` replaces unconfirmed slots with
eligible slots that actually went silent. The difference measures the
slack in the feedback test. The window margin uses observed credit
and long-run fixed allowances. Use `Playback` for actual savings.

For example, take s = 6/7, the last interior point on the default
reporting grid. The budget uses the largest G in the probe sweep.
The remaining columns use the eight warmed windows per profile above.
All entries are Float evaluations in weighted cost units/s. The
budget is a target for the full-prior rate. Neither the sample mean
nor the largest sampled debit bounds that rate.

| Profile | Budget | Mean timing tail | Mean debit | Mean actualDebit | Largest debit |
|---|---:|---:|---:|---:|---:|
| Unit | 21,982.84 | 0.00 | 725.41 | 0.00 | 4,185.75 |
| HiFi | 19,066.89 | 0.00 | 9.08 | 2.30 | 68.21 |
| Live | 21,506.86 | 0.00 | 8.41 | 2.49 | 29.21 |
| LipSync | 21,501.76 | 0.00 | 4.80 | 0.00 | 27.36 |
| Monitor | 21,287.35 | 0.00 | 20.59 | 16.23 | 89.32 |
| Video | 18,708.41 | 0.00 | 6.17 | 1.08 | 23.25 |
| Smooth | 21,498.71 | 0.00 | 14.10 | 2.50 | 35.07 |
| Stage | 20,371.03 | 2,720.12 | 2,778.62 | 2,772.91 | 8,085.26 |

The HiFi sweep gives G ≈ 25,068.23 slots/s per speaker. Of the
2,035 eligible slots without a feedback guarantee across both speakers,
516 actually went silent. Across **all** slots, 78,592 of 80,269
silent outputs lacked the audio for the positions the controller
tried. `SlotChoice.saveMute` was zero on every draw. Holding the
preceding state fixed, no single replacement turned a silent slot
into playback with zero misses. Earlier transmission and buffering
decisions can still affect what is available at that slot.

The reference deadline can miss real playback. In the warm HiFi
stress draw above the receiver played every slot, but none qualified
for the delivery quota. `ServiceReserve` reported zero credit and
a negative margin at s = 6/7, while `Playback` measured savings of
46,917.53 units/s. The network lower bound is on a rate under the
joint law. It need not hold on each draw.

#### Playback opportunities on the warmed HiFi draws

These tables record the controller before the
[fractional delay review](#holding-a-delay-between-two-grid-points).
The [warmed HiFi run](#paying-for-clock-error-with-playback-on-the-same-route)
uses a 12-second score window after 40 seconds of warm-up. Counts pool
both speakers. Each silent slot costs one miss, and extra source skips
also count as misses. The two halves of the sweep show how strongly
the pooled fraction depends on the sampled histories.

| Seeds | Draws with silence | Silent outputs | Output slots | Silent fraction | Extra skips |
|---|---:|---:|---:|---:|---:|
| 0–31 | 7 | 82,786 | 36,863,978 | 0.22457% | 63 |
| 32–63 | 4 | 1,442 | 36,864,013 | 0.00391% | 0 |
| 0–63 | 11 | 84,228 | 73,727,991 | 0.11424% | 63 |

Seed 0 alone had 77,238 silent outputs. Its longest gap on one
speaker lasted 60,326 slots, about 1.26 s. The requested audio was
unavailable on 76,718 of its silent slots. `SlotChoice.saveMute` was
zero on this draw. The one-step test found no way to replace a mute
with a zero-miss play given the state at that slot. Across all 64 draws the
median of the per-draw mean played latencies was 490.15 ms. The median
RMS separation between speakers was 0.330 ms. Seed 16 had the largest
RMS separation at 8.736 ms despite playing every slot. That draw
also had the largest `GuardProbes.guardedMs2` at 22.030 ms². Only
two draws had positive guarded energy and its mean was 0.356 ms².
This sample gives no upper bound on the full-prior mean.

The same 64 draws test the [midpoint adjustment](#paying-for-timing-from-receiver-estimates).
`ClockMidpoint` reports the squared error in the predicted **difference**
between speakers on their original first covers. It weights by capture
duration and divides by the window length and R², like synchronization.
The interval midpoint reduced this error on 24 draws and increased
it on 40. The mean rose from 0.54239 to 0.58021 ms². Excluding seed
16, it rose from 0.25239 to 0.27498 ms². This gives no evidence for
switching the playback controller to the midpoint.

Using the smaller of the two bounds per frame reduced the receiver
part of the synchronization charge on every draw. Its mean fell from
2,378.74 to 2,138.78 units/s. At the 148.57 ms deadline and gate 2/7,
the unpaid charge was already zero on all 64 draws. The reduction
increased spare credit at that setting. It leaves the actual scores
and the coarse analytic upper bound unchanged.

The [playback comparison](#changing-the-playback-history) partitions
the same 84,291 misses, including the 63 additional source skips.
For each row the last two columns together bound potential savings
from changing the whole playback history while keeping the offers
fixed.

| HiFi seeds | Late callback | Timely, empty offer | Constraints from past plays | Immediate comparison |
|---|---:|---:|---:|---:|
| 0–31 | 2,048 | 77,587 | 3,129 | 85 |
| 32–63 | 1,194 | 0 | 248 | 0 |
| 0–63 | 3,242 | 77,587 | 3,377 | 85 |

The 85 comprise 22 silent slots on seed 29 and 63 skips on seed 0.
The broad test found 132 open silent slots. Removing all motion
constraints opened another 3,267 slots. Including the skips gives
3,462 potentially avoidable misses. An empty offer can arise from
a timing check or a missing resampling window even if packets arrive.
These counts do not identify how many losses a different buffer
schedule or a different timing estimator would prevent.

The sender also had limited alternatives in this replay. To check,
run the seed 0 window above at the default grid size and add either
`--price-epoch N` or `--price-rise N`, for N from 1 through 5.
Nine of the ten tests returned the issued schedule. The only change
came from `--price-epoch 5` at 50.035 s. Both speakers' commanded
delays rose from 924.8 to 1,692.8 ms in that alternative. Their
combined miss count rose from 77,301 to 151,023. The extra 73,722
silent slots were attributed to timing. The 76,718 silent slots
attributed to unavailable audio and the longest gap were unchanged.
The alternative cost 3,104.33 more units per speaker-second in this
window. This prices one decision on one trajectory. The test gives
no lower bound on what an earlier change in buffer policy could save.

To locate the missing audio, keep the simulation end at 52 seconds,
set `--history 0` and score successively shorter suffixes with
`--warm "$t" --seconds "$((52-t))"` for integer t from 40 through 51.
Compare adjacent `OutputGaps` counts. On seed 0, all 76,718 slots
without audio fell between seconds 41 and 43. The sender chose a
914.47 ms target for both speakers at the 40.03 s review. The next
review at 50.04 s could only affect later playback. The 520 slots
attributed to timing checks fell between seconds 50 and 51.

On seed 16 the sender chose the same target for both speakers at each
review. For frames captured in the last second, playback still differed
by 8.98 ms RMS. Over all twelve seconds the [pair decomposition](#synchronization-from-two-local-readings)
gave 2.49 units/s from the difference in estimated delays, 940.62
from the error in that difference and 10.89 from their interaction.
The total before rounding was 953.99 units/s. This points to relative
timing estimation on that draw. It does not identify how much of the
error a causal estimator could avoid. Over all 64 draws, the relative
error term exceeded the estimated difference term on 62 draws. Their
means were 27.12 and 0.51 units/s respectively, with a mean interaction
of −0.50 and a total of 27.13 units/s.

None of the 64 draws had silent slots attributed to a missing clock
estimate or any slots charged to `toProbes`. To exercise the clock
test, rerun seed 14 with `--net-tilt 3 --transit-us 2000000`. One
speaker lacks a fresh clock for all 575,999 slots and `toProbes`
counts 344,128 after credit. This stress run is outside the 64 draws.
These observations do not establish a rate under the full prior.

#### Synchronization from two local readings

For a source frame and two speakers let Y be the difference between
their actual first playback times. Let Z be the difference between the
two local delay estimates at the selected requests. Set both to zero
unless both speakers play the frame. The capture time cancels from Y,
as does any common offset in Z. A missing crossing still incurs the
ordinary miss accounting where appropriate.

For a prefix ending at T, integrate with the full prior weighted by
the frame's capture duration if its capture starts before T, or zero
otherwise. Write ‖·‖² for this unnormalized second moment and P for
the conditional mean of Y given the selected slot indices and delay
estimates of both speakers. P is an offline benchmark. Neither receiver
can observe both sets of inputs. With H and M the corresponding means
given both selected histories and both retained states,
[`Readout.Relative.estimation_error`](../lean/Unisono/Bellman/Readout.lean)
and `sync_split` give

    ‖Y − Z‖² = ‖Y − H‖² + ‖H − M‖² + ‖M − P‖² + ‖P − Z‖²,
    ‖Y‖²     = ‖Y − P‖² + ‖P‖².

The terms in the first line measure uncertainty, state compression,
compression to the two estimates, and calibration. This decomposition
fixes the implemented policy's coverage. It gives no lower bound for
a different policy that changes which frames play.

Let A = ‖Z‖², E = ‖Y − Z‖² and K = ‖P − Z‖². Only P − Z can correlate
with Z. Orthogonality and Cauchy–Schwarz give

    ‖Y‖² ≤ A + E + 2√(A K) ≤ A + E + 2√(A E).

`expected_sync` sums the left side over source frames and unordered
pairs, dividing by the square of the full speaker count.
`syncRate_le_rate` carries the first bound to the long-run cost.
`rate_le` and `rate_le_pooled` allow the last bound and then pooling A
and E before the square root. The evaluator reports this pooled
expression on sampled windows along with the observed signed cross
term. The prior integral and sum over each prefix precede the time
limit. No independence across frames or speakers is required.

`Readout.Relative.timing_bounds` takes the smaller of the calibrated
pair charge and the previous marginal synchronization bound, keeping
latency and tracking unchanged. `settledTiming_bounds` also retains the
probe alternative. This timing charge enters both the settled part of
`betweenLoss` and the network comparison above.

### Pricing the receiver's clock correction

[`ProbeBand.atSlot_eq`](../lean/Unisono/Bellman/ClockBand.lean)
recovers a clock error radius from the receiver's observations at the
request. The two directions of each returned probe bound the sender
clock offset from opposite sides. Once a reply supplies both edges,
the receiver can use any subsequent ping, sync or audio message from
the sender. If s is its send stamp, y the local reading at network
receipt and d the relative drift bound, then at local time x ≥ y

    sender clock − receiver clock ≥ s − y − d (x − y).

Two running extrema suffice for this interval. The receiver keeps the
largest value of s − y + d y and the smallest reverse intercept from
a reply. A delayed handler still uses y. A repair carries its own
transmission time, even when the audio was captured much earlier.
[`ProbeBand.forwardTime_eq`](../lean/Unisono/Bellman/ClockBand.lean)
checks the actual sends from each controller event and
`inFlight_forwardTime` follows those stamps through the network.
The radius covers the implemented affine correction through the block
and is capped by the existing admission bound.

For the offline bound, tighten the two edges by the [physical travel
times](#when-both-probe-histories-leave-uncertainty). Use the larger
of the two resulting endpoint radii on a frame's first cover,
multiplied by the clock stretch. Use zero for uncovered frames.
Let Z be the long-run rate of the full-prior integral of these squared
radii, averaged over speakers and weighted by capture duration. Write
H for `ProbeBand.base`, the mean squared allowance for command spread,
controller slack and device reads. [`controller_le_probeCost`](../lean/Unisono/Bellman/Timing.lean)
takes the smallest of the admission bound from `admittedSync_charge`,
the sender calculation below and this receiver synchronization charge.

    c.sync × (√H + √Z)²

Coverage and clock uncertainty can be dependent. The proof bounds Z
by a finite cap. A useful bound on Z and the mean command charges
under the full prior remains open.

[`betweenLoss_le_settled`](../lean/Unisono/Bellman/Receiver.lean)
with timing enabled charges latency and tracking once a speaker's first
crossing is fixed, and synchronization once both crossings are fixed.
It clips these costs together with settled speed changes and
excess service cost once per path. Both continuation searches deduct
each candidate's own new charge before reoptimizing. The increments
telescope, so `excess_le_settledRate` pays the timing rate once
over the horizon. The initial decision, sender choices and effects on
future playback remain in the residual comparison.

[`settledBetween_rate`](../lean/Unisono/Bellman/Receiver.lean)
sums the positive part of each original `betweenLoss` minus its
reoptimized remainder. It bounds the sum uniformly in the number of
handovers and the clipping level. For timing it takes the smaller
of the probe and first-crossing estimates. For service and roughness
it takes the smaller of the uniform output allowance and the actual
excess with the carried-pace bound. `settledRate_le` gives an analytic
ceiling from admission and output prices. `excess_le_settledRate` retains the
reoptimized remainder in the full comparison. The analytic ceiling
is a coarse finiteness bound.

### Pricing the sender's probe history

[`ProbeBand.error_le_distance`](../lean/Unisono/Bellman/ClockBand.lean)
applies the same two extrema in either direction. Suppose a host has
seen at least one reply from a given peer. With stored intercepts l and
u, local reading t and relative drift bound d, the peer's offset lies
in [l − dt, u + dt]. For an estimate x, the sender can therefore bound
its absolute error by max(0, x − l + dt, u + dt − x). This holds for
every history of the implemented solution, including rejected offers.
The evaluator checks this inequality at the chosen handover. It gives
no probability for where the offset lies inside the interval.

[`ProbeGrid.offset_le`](../lean/Unisono/Bellman/ProbeGrid.lean)
uses the sender reference time in the clock estimate the receiver used.
Let W be the synchronization window, F the allowed fence age, s the
slope cap and B the admission budget. Define P = max(W/4, min(W/2, F)).
A valid probe costs half its round trip plus sF. A proposed price d
suffices if every open interval of length P in the preceding W + F
seconds contains a valid probe costing at most d. Alternatively,
choose a width w between P and W/2 and check only intervals of
length w ending in the last F seconds. The analytic price is the
infimum of nonnegative prices satisfying either test, capped at B.

The [active minima](#which-probes-can-affect-a-timely-header)
cover the half-window ending at the edge update. That update was
at most F old when the header was sent. Thus either test bounds the
sum of the directional minima, even at startup. The finite replay
uses the first test. It takes the maximum over complete P/2 cells
of the best price in each cell, using B as the fallback. This
bounds the analytic price from above.
The remote clock allowance starts at d/(1−s) plus bounded slope
extrapolation. The two directions of the exchange share at least
the smaller base delay. With base round trip b, forward fraction f
and clock log-rate bound κ, the proof subtracts
C = exp(−κ) b min(f, 1−f) from the radius and clips at zero.
Local speakers pay zero for this term.

`ProbeGrid.covered_energy_le` shows how the finite histories at the
two callbacks bound the squared allowance on a frame's first crossing.
Deleting replies can only weaken this bound. A frame without a crossing
contributes zero. `ProbeGrid.error_le_width` takes the smaller of
this radius and the tightened receiver radius on the same frame
and speaker.

Let A contain the speakers playing the frame, k = |A|, and R be the
total number of speakers. For playback times tⱼ and any common
reference a, the sum over listening pairs is

    Σᵢ<ⱼ in A (tᵢ − tⱼ)² = k Σⱼ in A (tⱼ − a)² − (Σⱼ in A (tⱼ − a))².

The objective divides by R², including when a speaker is silent.
[`sync_le_shared`](../lean/Unisono/Bellman/ProbeGrid.lean) therefore
allows a factor q = k/R on the mean squared deviations with zero
for k < 2. The proof scales the clock radius by √q. It leaves the
remaining nonnegative error allowances unchanged, so their existing
moment bounds still apply without any independence assumption.
Write Zₛ for the resulting full-prior clock second moment weighted
by capture duration. Hₛ is the residual
mean squared allowance for command spread, drift and device reads.
The sender calculation charges c.sync × (√Hₛ + √Zₛ)². The receiver,
sender and admission calculations each bound the same timing bill.

[`ProbeGrid.moment_toReal_le`](../lean/Unisono/Bellman/Timing.lean)
allows a separate nonnegative price threshold for each speaker.
The ordinary term prices every frame at those thresholds. The excess
charges only the increase to the squared cap when some possible probe interval
relative to capture lacks a qualifying reply. This event is defined
before choosing a covering pair. The proof uses the whole prior and
allows correlations between delivery, drift and playback.

[`Supply.controller_add_probe_le`](../lean/Unisono/Bellman/Supply.lean)
and `Supply.allLosses_add_probe_le` use the same credit C from gross
receiver opportunities. With A equal to the timing bill plus the
allowances for speed changes, extra source skips and late callbacks,
both the controller cost plus C and the device floor plus accumulated
Bellman losses plus C are at most the cost of silence plus A.
`Supply.below_silence_of_probes` requires A < C. Proving enough
opportunities and sufficiently small probe costs remains open.

In the evaluator, `sender probes` reports the RMS limit assuming an
issued rate of f exp(−κ) slots per second. This is a sensitivity
calculation. That rate is a lower bound on clock ticks, and the
algorithm can issue fewer plays. `SenderProbes` reports each raw draw
before importance weighting and before the deduction for common
propagation. The aggregate estimate uses the replay weights. A low
price can also result from a lack of covered audio.

### From packet delivery to clock error

Choose a nonnegative budget δ for each speaker on the sum of the two
packet delivery times. This is an analysis parameter. The controller
continues to see only its own timestamps and received messages.
Write E = exp(κ) and τ for the probe timer period in local clock seconds.

```text
L = Eδ + τ                        peer time from ping timestamp to reply
Q = Eδ + (E² − 1)τ                 measured round-trip ceiling
d = Q/2 + sF                       ordinary probe price
```

A later ping can replace the pending one. Its receive timestamp is
still after the original send. The peer replies within one tick of
the original delivery, so L bounds the measured peer wait. The measured
round trip subtracts the wait on the peer clock. At most (E² − 1)τ
of disagreement remains from that wait. `ProbeGrid.Fits` requires
the sender's ping budget to exceed two messages, L ≤ `maxReplyLag`,
Q ≤ 2 × `maxLat` and Q + 2τ < W/4. The last inequality leaves time
for both timers and deliveries within the individual age limit.

For a given source frame, take every possible probe interval in the sender
history allowed by the capture time, clock drift and playback deadline.
[`ProbeGrid.outage_of_slow`](../lean/Unisono/Bellman/ProbeDelivery.lean)
shows that after startup a probe interval of length P without a timely
reply implies failed exchanges throughout its usable part. At every
starting instant in that part, a ping in the next tick is lost, loses its reply, or
takes more than δ for the two deliveries. The proof uses
the actual message indices after the rate gate. It counts a speaker
at most once per source frame. It allows arbitrary dependence between
failures and needs no bound on the mean time to the first callback.

Let A(d) be the squared sender allowance at d in physical seconds,
and Δ = max(0, A(B) − A(d)). Local speakers have A = 0. Lean proves

```text
Zₛ ≤ speakerMean(A(d)) + packetRate
0 ≤ packetRate ≤ speakerMean(Δ)
```

`packetRate` is the long-run expected charge Δ on frames with such
a failed probe interval, weighted by capture duration and averaged over speakers.
The initial finite prefix vanishes by dominated convergence.
[`Supply.controller_add_delivery_le`](../lean/Unisono/Bellman/Supply.lean)
and `Supply.allLosses_add_delivery_le` substitute this price into the
same comparison against silence, retaining the admission cap.

The evaluator's `probe delivery sum` line uses one capture block for δ.
It gives the sufficient limit on `packetRate / speakerMean(Δ)` for the
stated issue rate. `any` means that the entire packet allowance fits,
and `none` means that even zero packet cost fails this sufficient test.
The share measures the extra price of affected capture time. It is
different from the fraction of packets lost and the fraction of output
samples missed. Both the actual share and the issue rate remain open.

#### Successive probe deadlines

A short budget can fail on every exchange along an otherwise reliable
route. Choose a finite list of positive budgets δᵢ per speaker.
Each δᵢ must pass `Fits`. Write aᵢ for
min(A(B), A(dᵢ)), with dᵢ computed from δᵢ as above. Append a final
price A(B) and let Δᵢ = max(0, aᵢ₊₁ − aᵢ). A successful exchange in
every possible probe interval gives aᵢ. Otherwise pay Δᵢ and test the next
budget. Increasing budgets make the increments telescope. An empty
list starts at the admission cap.

For each deadline, let tᵢ be the [propagation gate bound](#misses-from-the-propagation-gate)
on the probability that the base round trip exceeds δᵢ. In the sum
over deadlines, each reduction in tᵢ has weight Δᵢ.
On routes with base round trip at most δᵢ, `remainingFailure`
counts an outage at that same deadline. Longer routes are already
covered by the propagation term.

For a remote speaker, let L be the slope extrapolation allowance at
d = 0 and T = min(2B, b). The path pays at least the squared price of
L + T/2 from a₁ and the increments for deadlines below b. This remains
true when there is no covering endpoint. On paths where admission
remains possible,
[`ProbeGrid.rebate_le_difference`](../lean/Unisono/Bellman/ProbePropagation.lean)
shows that the gross price covers the corrected squared radius plus

    2 L min(B, C) + f (1−f) T².

The linear term uses `propagationMeanLower` for the mean of min(B, C).
For the quadratic term, `splitProduct_lower` bounds the conditional
mean of f (1−f) from below by max(0, 1/4 − splitMomentCap) for every
draw of the path parameters. This allows the split to depend on b.
`squareLayers_lower` bounds the mean of T² by summing the differences
of squared deadlines times lower bounds on the probability that b
exceeds the right endpoint. The sum starts at zero, clips at 2B and
ignores repeated or decreasing endpoints.

Let G = max(2B, baseRttCeiling(B, maxReplyLag)). If b > G, the sender
can never admit the remote speaker. The implemented receiver plays no
frames, so [`width_eq_zero_of_excluded`](../lean/Unisono/Bellman/ProbePropagation.lean)
gives zero clock width for every frame. The miss cost still applies.
On these paths T = 2B and we can replace f (1−f) T² by B² + L². The
linear term is at most 2LB, so the total deduction fits within
(L + B)². The earlier quadratic lower bound already uses
max(0, 1/4 − splitMomentCap) of T². Thus the additional deduction is

    (L² + min(1/4, splitMomentCap) (2B)²) × longRttMass(π, G, pairs).

[`propagationSaving_le`](../lean/Unisono/Bellman/ProbePropagation.lean)
integrates both cases over the full prior. The threshold depends on
path parameters alone. No independence of the directional split and
round trip is needed. Write S for the sum of all three deductions,
with S = 0 for local speakers.

There is a second way to price the same path. A large round trip
can consist of two almost equal delays. On that path the clock
estimate is sensitive to their difference. Write α = (E + 1/(pairs+1))/2.
The second term allows for the evaluator's subdivision of each
doubling of its deadlines. The proof works for any finite list.
Set δ₀ = 0 and include the final admission price in

    β = max(E L, maxᵢ (√aᵢ − α δᵢ₋₁)).

For base round trip b, every deadline below b can be passed over
without exceeding the radius β + α b. If the last deadline is below
b, the same inequality covers the admission cap. At any deadline
that could succeed, a failure still costs at most Δᵢ.
On b ≤ G, [`directional_eq`](../lean/Unisono/Bellman/ProbePropagation.lean)
subtracts the common travel time E C = b/2 − |(f − 1/2)b| from
that radius. The result is

    β + (α − 1/2)b + |(f − 1/2)b|.

Let t equal b on b ≤ G and zero otherwise. Set u = α − 1/2 and
d = t |f − 1/2|. Write R and D for the square roots of
`truncatedRttSqUpper` and `staticOffsetSqUpper` at G. They bound the
RMS values of t and d. One bound on the mean square of β + ut + d
is (β + uR + D)² by the triangle inequality.

The mixed terms admit a second calculation. Let M be the upper
bound on the mean of the full round trip. The endpoint with the
larger network score determines b. Integrating the exponential of
that score gives [`rtt_first_moment`](../lean/Unisono/Solutions/Adaptive/UnifiedTightStatic.lean).
With v = `rttLogVariance`, w = `rttPrivateLoad` and Φ₊ the normal CDF
upper bound at the chosen resolution, the evaluator uses

    M = 2 × prior.rtt.median × exp(v/2) × Φ₊(w/√2)
    q = max(0, 1/2 − splitShareLower(π, prior.splitCap, pairs)).

At fixed path parameters θ, [`splitDeviation_mean`](../lean/Unisono/Solutions/Adaptive/UnifiedTightStatic.lean)
gives E[d | θ] ≤ tq. This remains valid when the spread of the
directional split depends on b. The cross term 2(β + ut)d has a
nonnegative coefficient fixed by θ. Average it first, then use
E[t] ≤ M, E[t²] ≤ R² and E[d²] ≤ D² over the full population.
[`directionalMoment_bound`](../lean/Unisono/Bellman/ProbePropagation.lean)
therefore gives

    momentEnergy = β² + 2β(u + q)M + u(u + 2q)R² + D².

The calculation keeps the unscaled D² even if the mean split error is
small. [`directional_bound`](../lean/Unisono/Bellman/ProbePropagation.lean)
takes the smaller valid estimate before summing speakers. A speaker on
the sender has zero path price in both calculations.

[`ProbeGrid.moment_le_deadlines`](../lean/Unisono/Bellman/ProbeDelivery.lean)
proves the following inequalities over the full prior.

    pathEnergy = a₁ + Σᵢ Δᵢ tᵢ − S
    directionalEnergy = min((β + uR + D)², momentEnergy)    for a remote speaker
    knownEnergy = min(pathEnergy, directionalEnergy)
    Zₛ ≤ speakerMean(knownEnergy) + remainingRate
    0 ≤ remainingRate ≤ speakerMean(Σᵢ Δᵢ)

The last rate weights each outage by Δᵢ and capture duration before
averaging. The deduction is taken once per frame. The same path
bound applies over the whole horizon, so the proof needs no rate of
convergence of the observed round trips to their prior mean.
The finite startup prefix again contributes zero in the limit.
No independence of packet failures, path lengths and clock events
is required. The evaluator's packet allowance in ms² assumes zero
remaining receiver cost.

For the HiFi example at 48 kHz with the historical replay prior,
the Float evaluator gives M = 4.62333 ms and q = 0.163864. The
triangle and layered estimates are 26.38388 and 23.30287 ms².
The expanded square gives 17.98807 ms². With that allowance,
C_sync(0) is 13,264.28 cost units/s. At nonzero overlap use
the new known energy inside the square root in C_sync(Z). The
reduction at zero overlap cannot simply be subtracted from the
end-to-end bound. The sizes of the overlap, remaining probe failures
and service shortfall are still open.

#### The sync guard and the path mean

Let g be `syncRadius`, the fixed tolerance for a crossing after
startup. Let Y be the RMS allowance for drift and device readings,
so Y² = `ProbeGrid.deviceBase`. The pooled estimate puts g with the
readings and adds the RMS clock error. When the path error varies
greatly, its RMS value can substantially exceed its mean.

[`guardedEnergy_bound`](../lean/Unisono/Bellman/ProbePropagation.lean)
puts g in the path calculation instead. Choose ℓ as the smallest
remote grid intercept capped at the admission budget, using that
budget if there are no remote speakers. Raise ℓ to at least one
sample period so division is defined. On each remote path set
P = max(ℓ, β) + ut + d and a = g + max(ℓ, β). The previous
calculation of the mixed terms now gives

    Kⱼ = a² + 2a(u + q)M + u(u + 2q)R² + D².

This bounds the mean square of g + P. On a local speaker P = 0
and Kⱼ = g². Both cases keep the same g because the tolerance
applies even with an exact clock.

Let x be the clock width in true seconds multiplied by the square
root of the listening share. For a remote speaker, if x² ≤ P² + v
with v ≥ 0, then

    (g + x)² ≤ (g + P)² + (1 + g/ℓ)v.

For x ≤ P the first term suffices. Otherwise x + P ≥ 2ℓ gives
2ℓ(x − P) ≤ v. [`guardFactor_le`](../lean/Unisono/Bellman/ProbeDelivery.lean)
therefore covers the extra cross term on the same frame as the
failed exchange. The local clock width is zero. The finite startup
charge still has zero long-run rate after multiplication by 1 + g/ℓ.

Write N for the speaker mean of `noiseEnergy` and h = 1 + g/ℓ.
Let Aⱼ be the [individual overlap charge](#when-both-probe-histories-leave-uncertainty)
for speaker j, set to zero if fewer than two speakers play the
frame. Summing Aⱼ before taking the speaker mean gives the earlier
rate Zₚ. Multiplying this rate by h allows for the cross term even
if every excess occurs at the smallest possible path radius.

The proof pays (g + Pⱼ)² on *every* frame, including when the
receiver has a much narrower interval. Let Vⱼ be the receiver's
squared clock width in true time, zero without a cover. Let q be the
fraction of speakers playing this frame, zero for a solo listener or
an empty room. On this frame form the totals

    used = Σⱼ (g + √(q Vⱼ))²
    paid = Σⱼ (g + Pⱼ)²
    guardRemainder = max(0, used − paid) / h
    guardTotal = min(Σⱼ Aⱼ, guardRemainder).

The first total bounds the guarded timing error because the receiver
interval bounds the clock error independently of the sender probes.
The second is already included in the path moment. Both totals include
the same g² on a speaker with no cover. The spare allowance can cover
a peer only on this frame. All missed outputs still pay the full miss
price. Dividing by h puts both caps in the same units.

[`guardedWidthMoment_le`](../lean/Unisono/Bellman/ProbeDelivery.lean)
takes this minimum before integrating over the full prior and taking
the long-run rate. The packet calculation uses
min(noise + a, b) ≤ noise + min(a, b) to separate the private noise
charge. Write Z_g for the resulting duration-weighted rate of
`guardTotal` divided by the number of speakers.
[`guardedWidthMoment_le_pool` and `guardMoment_le_paired`](../lean/Unisono/Bellman/ProbeAttempts.lean)
give the following bound and comparison.

    0 ≤ Z = overlapRate ≤ Zₚ = pairedRate ≤ filteredRate
    0 ≤ Z_g = guardRate ≤ Zₚ
    K_guard = speakerMean(Kⱼ) + h(N + Z_g)
    C_guard(Z_g) = c.sync × (Y + √K_guard)²
    C_best(Z, Z_g) = min(C_sync(Z), C_guard(Z_g)).

There is no assumed ordering between Z and Z_g.
[`probeTimingRate_le_guarded`](../lean/Unisono/Bellman/Timing.lean)
applies the final RMS sum to the actual crossing times.
[`scheduledTimingRate`](../lean/Unisono/Bellman/Transit.lean)
uses the smaller synchronization charge in the settled part of
`betweenLoss`, the source balance and the controller comparison.
The receiver never needs the physical path parameters.

On the default six-pair HiFi grid, g = 5.18740 ms and ℓ = 2.32010 ms. At Z_g = 0,
K_guard is 80.26579 ms², including private noise. Y² is 47.04526 ms².
For each additional ms² of Z_g, K_guard increases by 3.23585 ms².
At Z = Z_g = 0 the Float `guard mixed` row gives C_best = 12,510.57
units/s, a reduction of 753.71 from the pooled estimate. That intercept
is unchanged by the tighter cap on the residual.

`GuardProbes` replaces Aⱼ by the receiver-only excess, still zero on
frames with no pair. `guardRate_le_receiver` proves that this change
gives an upper bound on Z_g when integrated under the full prior.
A finite replay measures only its own window. The full-prior excess,
missed probe and unused service rates remain open.

For seeds 0 through 63, run `unified-eval --proof-prior --profile HiFi
--warm 40 --history 0 --seconds 12 --drain 3 --windows --trace-levels
--runs 1 --seed N`. Across the [64 warmed draws](#playback-opportunities-on-the-warmed-hifi-draws)
the mean receiver cap fell from 1.454795 ms² (`pairedMs2`) to
0.356346 ms² (`guardedMs2`). Ten runs had a positive cap before
pooling. Only seeds 3 and 16 retained one, at 0.775928 and
22.030199 ms² respectively. These are two estimates on the same
playback. A zero cap means the allowance covered the clock term on
that window. It says nothing about the absence of audible errors.

#### Repeated probe attempts

Each packet has two private uniform draws for loss and contention
and two private exponential draws for timing. Write p = exp(−q) for
q ≥ 0. A draw is extreme if either exponential exceeds q, the drop
uniform is below p or the MAC uniform is below m. The clock estimate
uses m = p. For admission the proof allows any floor b, setting
m = max(p, min(1, b)). With `MarkBudget.retry` it uses

    b = failureCap ^ (retryLimit + 1).

The exponent counts the original try and each permitted retry.
`ProbeGrid.exhaustion_le_macCut` bounds the MAC exhaustion threshold
by m for every send, including those affected by shared congestion.
The model uses the same uniform for backoff and exhaustion.

[`ProbeGrid.streak_bound`](../lean/Unisono/Bellman/ProbeNoise.lean)
charges one ping and at most one reply per attempt. The
[timer proof](../lean/Unisono/Solutions/Adaptive/UnifiedTightSyncLive.lean)
identifies the first peer timer after the ping arrives. Arrivals take
precedence over timers at equal times. A newer ping can replace the
timestamp in the reply. Other traffic can use packet indices between
the ping and the reply.

For each selected send, changing the private draws of that packet
and later packets on the link preserves the selection and all earlier
attempts. Each of the four marks can be redrawn independently.
Consequently the probability of at least one extreme on a fresh
packet is a = 1 − (1 − m)(1 − p)³. The evaluator combines two risks
as a₁ + (1 − a₁)a₂ to avoid losing precision on small probabilities.
Within any history of earlier attempts with positive probability, let x
be the probability that the selected ping has an extreme draw. Then
x ≤ a. Only the remaining fraction 1 − x can incur a reply charge.
The total is at most x + (1 − x)a ≤ a + (1 − a)a. The Lean proof
uses measures directly, so it covers histories of zero probability too.
Shared congestion and delivery failures can remain correlated.

Let L be the length of one attempt in sender-clock time and
S = max(W/4, min(W/2, F)) the probe interval for fence age F.
The first grid point at or after the start of a failed interval loses
less than L. Let J = `starts` count possible
grid starts relative to the frame's capture. At each deadline Lean uses

    attempts = max(0, floor(S / L) − 1)
    r = trialRisk = a + (1 − a)a
    F(0, k) = 1 for k ≥ 0
    F(n, −1) = 0
    F(n + 1, k) = r F(n, k) + (1 − r) F(n, k − 1)
    noiseRisk at width zero = min(1, J × F(attempts, k))

Here F(n, k) is the binomial probability of at most k trials avoiding
extremes, used as an upper bound for the adaptive schedule. Suppose
at most k − 1 earlier attempts avoided extremes. Either outcome of
the next attempt leaves the count at most k. With exactly k earlier
attempts avoiding extremes, only a new extreme can do that. The
earlier count is fixed before the next draw, so the second case costs
at most r times its probability. This proves the recurrence bound
without assuming independent deliveries. `ProbeGrid.quietTail_zero`
gives F(n, 0) = rⁿ, the case used for the clock energy.

For width w > 0, let M = max(0, attempts − w). A block covering all
attempts with bounded marks leaves M attempts outside it. All M must
have extreme marks. There are M + 1 possible block positions, including
the two ends. For each position the proof visits just the outside
attempts in time order. The actual packet indices can change during
the skipped block. Earlier tested draws are still fixed before each
later send. `ProbeGrid.windowBad_bound` therefore uses

    noiseRisk = min(1, J × (F(attempts, k) + (M + 1) × rᴹ)).

The union bound may charge some windows twice. If k or w reaches
the number of attempts, the bound is one. To see what remains, put a
block at the first attempt with bounded marks and shift it left as
needed to fit the window. If some bounded attempt still lies outside,
it must be at least w positions later than the first.
`ProbeGrid.windowBad_separation` proves this on the actual schedule.

For every measurable event A determined by the hyperparameters and
source timeline, both inductions start with mass Pr(A). Changing a fresh packet draw
leaves these data fixed, even though the chosen packet index is adaptive.
`ProbeGrid.extremeRun_bound` therefore gives

    Pr(A and a run passing either private charge test) ≤ Pr(A) × noiseRisk.

For any nonnegative measurable frame charge depending only on those
data, take A to be the preimage of an arbitrary measurable set of
values of the charge times the frame duration, zero after the horizon.
Integrating this measure inequality and summing over source frames
gives `ProbeGrid.extremeCharge_mul`. It applies before the long-run
limit, so the probability prices the actual durations and frame count.
No worst-case clock factor is needed here.

The evaluator also tests the first grid deadline covering the wire
cutoffs. At 48 kHz with the unmeasured replay prior and HiFi weights,
that deadline is 12.857143 ms, just above the largest selected
round-trip cutoff of 11.666667 ms. The propagation band is empty and
the `request attempts including retry exhaustion` allowance is
about 10^(−32.834) slots/s with 52 attempts. At 182.857143 ms it rises
to about 5 × 10⁻⁹ slots/s with 20 attempts. This calculation picks q using the eight
private draws in an exchange. The joint calculation with ordinary
drops uses a different q to account for how the drop price depends
on the same cutoff.
These are Float evaluations of allowances. Actual missed samples and
the rate of the remaining outages require separate accounting.

For any nonnegative threshold per speaker and deadline,
[`ProbeGrid.moment_le_attempts`](../lean/Unisono/Bellman/ProbeAttempts.lean)
gives

    Zₛ ≤ speakerMean(knownEnergy) + speakerMean(Σᵢ Δᵢ noiseRiskᵢ) + filteredRate
    0 ≤ filteredRate ≤ remainingRate.

The filtered event requires the original outage and excludes runs of
extreme draws. For remote speakers, `filteredFailure_witness` exhibits
an actual ping with bounded draws. If it arrives in time, the first
reply has bounded draws and fails to meet the combined budget. The probability
of that event remains open. A larger q moves cost into this unresolved
term. Comparing the explicit charges alone cannot establish savings.

#### When both probe histories leave uncertainty

A receiver sends a ping to the sender and gets a reply. Let f be
the base delay from sender to receiver, r the reverse delay, κ the
limit on absolute log clock rate, and a = exp(−κ) the slowest clock
rate. The sender's clock advances by
at least a × r during the ping and a × f during the reply. On a
receiver interval [l, u], [`ProbeBand.directedEndpoint_le`](../lean/Unisono/Bellman/ClockBand.lean)
therefore uses [l + a × f, u − a × r] before allowing for drift.
The same forward credit applies to each later one-way packet from
the sender. The bound deducts a × min(f, r) from the admission cap.
This works for asymmetric paths and reordered replies.

The local interval uses d = exp(2κ) − 1. The offline calculation
replays the same observations with a drift bound specific to these
two clocks. With B = exp(2κ), let Δ be the absolute difference of
their persistent log-rate offsets plus the wander amplitudes of both
clocks. [`ProbeBand.receiver_drift`](../lean/Unisono/Bellman/ClockBand.lean)
allows

    d′ = min(d, B × min(d, B × Δ)).

The inner bound is per second on the sender clock. The outer factor
converts elapsed receiver seconds to an upper bound on elapsed sender
seconds. Both the stored intercepts and the allowance at the end of the
callback use d′. The physical delays and oscillator parameters stay
outside the controller. The calculation retains the local radius as
a cap.

For each speaker and source frame, `directed_energy` gives the
squared allowance V from the two endpoints of the first covering
step. Without a cover V is zero. Let P be the squared allowance
from `pathRadius` after deducting the common travel time and clipping
the radius at zero. The known path term covers P even if the
sender has no usable reply. A local speaker has P = 0.

Write F for the charge from `filteredPaid` on that same frame.
Use A and q from the listening-pair calculation above. The known
clock payment covers P on every listening speaker. Subtracting the
sum of those credits after weighting the receiver energy by q gives
a second cap on the whole frame. No allowance from a silent speaker
enters this subtraction.

[`ProbeGrid.moment_le_overlap`](../lean/Unisono/Bellman/ProbeAttempts.lean)
uses the following bounds over the full prior.

    overlapPaidⱼ = min(Fⱼ, max(0, Vⱼ − Pⱼ))
    jointExcess = max(0, q Σⱼ in A Vⱼ − Σⱼ in A Pⱼ)
    frame residual = min(Σⱼ overlapPaidⱼ, jointExcess) / R
    Zₛ ≤ speakerMean(knownEnergy) + speakerMean(noiseEnergy) + overlapRate
    0 ≤ overlapRate ≤ filteredRate ≤ remainingRate.

The proof weights the frame residual by capture duration, integrates
over the joint law and takes the limit superior of the resulting
averages to obtain `overlapRate`. The per-speaker cap still matters
when one receiver has a wide interval but its sender probes succeeded.
[`jointExcess_eq_zero`](../lean/Unisono/Bellman/ProbeDelivery.lean)
rules out a residual on solo frames regardless of probe failures.
`overlapRate_le_individual` retains the previous bound and
`overlapRate_le_joint` bounds the same rate by the long-run average
of jointExcess/R. The replay reports the latter calculation for a
finite window in `JointProbes.excessMs2` and the average individual
receiver cap in `ReceiverProbes.excessMs2`. Neither measurement
includes the additional minimum with the filtered sender charge.

[`Transit.excess_le_probe_balance`](../lean/Unisono/Bellman/Transit.lean)
uses the resulting timing price for the settled part of `betweenLoss`.
The same price enters the controller, accumulated Bellman losses and
the comparison to silence. The remaining decisions, the full-prior
supply shortfall and the size of the residual probe charge are open.

### Crediting actual playback

[`controller_le_jointRate`](../lean/Unisono/Bellman/Savings.lean)
uses the full prior and the receiver's input checks. Write S(T) for
expected silence cost, P(T) for the expected miss price of accepted
outputs and D(T) for the other four expected charges plus the miss price
of the whole-frame restart cap. All three use the same prefix. The
joint upper rate is

`limsup (S(T) + D(T) − P(T)) / T`.

The proof credits a slot only after the receiver accepts it, including
timing and availability checks. It charges extra skips at the ends
of gaps. `controller_excess_le_timing` takes the minimum of several
upper estimates of the same cost before subtracting the comparator
floor. Separately, `commandRate_eq` uses actual skips and keeps the four
timing and roughness charges on the original playback. This gives an
equivalent expression for the controller's cost.

How much can the whole-frame cap overcharge? Put
`a = exp(2κ)−1` and `F = 1+3a`, with κ the physical log-rate limit.
For g consecutive silent slots followed by a restart that actually
skips m extra frames, the cap is at most
`(1+a)m + 2ag + F`. The first term accounts for clock stretch on the
skipped distance. The second allows drift across the gap. The last
allows rounding and drift over the final interval. Completed gaps
use disjoint silent slots. Their count is bounded by the number of
missed samples, even when every gap consists of a single muted slot.

`jointRate_le_repriced` bounds the joint rate by the cost of the
**same playback** with only the missed-sample price multiplied by 2F.
`jointRate_le_ratio` gives

`actual average expected cost ≤ joint rate ≤ 2F × actual average expected cost`.

This measures the precision of the playback accounting. It leaves
the comparison with a competing policy open.

Let m be the liminf of the positive part of **expected** net credit
`(P(T)−D(T))/T`. Losses on individual draws still count. Every positive
q below m can be deducted from the average silence cost. By
`silence_least_eq_avg`, any strictly positive m suffices to beat the
silence comparator. Proving positive savings for a nonempty region of
networked inputs remains open. The prediction identity leaves open
how often the controller commands silence.

#### Crediting each played output

[`CleanWindows.optimum_eq`](../lean/Unisono/Bellman/CleanWindows.lean)
gives the minimum miss charge under fixed availability. For N slots,
miss price M and K open slots it is `M × (N − K)`. Playing at every
open slot attains it in the binary relaxation. This calculation
does not assume that a feasible path of source positions can use
all those slots.

For each receiver request, `posterior` predicts whether a slot is
both scored and covered, using the receiver's local history. The random
number of outputs before the physical cutoff belongs to the outcome.
`prediction_mse` separates conditional variation from the squared error
of a local predictor. `expected_eq` sums the probabilities and prices
them at M to recover expected credit for issued commands or actual
playback. The runtime receiver does not compute the posterior.

Let E be expected credit on rendered playback and B the expected
sum of actual integer skips priced at M, synchronization, latency,
tracking and speed-change roughness.
`spent_add` proves `expected cost + E = S(T) + B` on the same horizon.
`cost_eq` passes this balance to the long-run rate. For the sustained
margin G take the liminf of `max(0, E − B) / T`. `savingsMargin_le`
proves G is at least the earlier margin using the restart cap.

Let I use credit on issued commands before erasing late requests,
with the same B. Actual playback requires a play command and a timely
device request. The extra credit in I is bounded by the compulsory
device miss charge. Let A be [`Callback.creditLimit`](../lean/Unisono/Bellman/FirstLate.lean).
For nonempty deployments `margin_mem` gives
`max(0, I − A) ≤ G ≤ I`. `excess_le_issued` bounds the receiver service
excess by the price of commanded mutes plus actual skipped samples.
The comparator already pays the compulsory floor, so this upper bound
needs no additional A. `issuedRate_le` limits the
overestimate to A. Neither result assumes independent command and
device failures. Proving I exceeds A over a nonempty region of
networked inputs remains open.

For `positionMargin`, also replace the delivered skip count in B with
the [sum of requested advances](#skips-from-requested-positions)
priced at M. Keep timing and roughness on the physical trace. Then
`positionMargin_le` bounds this margin by `G + A + uM(E + B₀)`, where E
limits late output slots and B₀ limits affected blocks per speaker-second.
A covers the erased output slots and `uM(E + B₀)` covers the change in
skipped frames.
`below_silence_of_positions` requires this new margin to exceed
`A + uM(E + B₀)`. Its sign under the full prior remains open. The
evaluator's `position estimate` also checks the separate correction
based on observed erased commands. Its `long-run transfer limit`
applies to that per-command correction.

#### How forecast errors affect savings

Let R(T) and I(T) be the expected rendered and issued play credits
from the local posterior forecasts in [`CleanWindows`](../lean/Unisono/Bellman/CleanWindows.lean).
`expected_erased` identifies I(T) − R(T) with the expected price of
erased plays, including the random device cutoff. If D(T) is
`positionDebitMean`, then `forecastMargin_le` gives a lower bound on G.
Take the liminf of the positive part of

    R(T) − D(T) − 2u × (I(T) − R(T))

divided by T. The two forecasts use the same information at the
receiver request. No independence of device lateness is needed.

For approximate aggregate credits r and i the calculation uses
`max(0, i − r)` for the estimated erasure price. Let
`a = max(0, r − R(T))` and `b = max(0, I(T) − i)`.
`forecastMargin_error` bounds the possible overstatement of savings
by the limsup of `((1 + 2u)a + 2u b) / T`. These are errors in expected
totals. The bound does not establish accuracy at individual requests.

`predictedCredit` prices the local two-state predictor's requested
plays. `predictedCredit_error` bounds b by
`M × (commandMass + 1)` on every horizon. Consequently
`forecastMargin_prediction` leaves only the `(1 + 2u)a` term per
unit time. A small error in rendered credit and a positive net
margin after physical costs still need proof.

#### From issued plays to earned credit

Let I(T) be the expected miss price of the slots for which the actual
receiver issues play. A slot already commanded mute loses no credit if
its device request is late. The transport guard accepts every proposed
position. Consequently [`Callback.issuedCredit_eq`](../lean/Unisono/Bellman/FirstLate.lean)
splits the issued credit on every trajectory into accepted credit and
the price of play commands erased by late requests. The two pieces
refer to the same output slots, including a partial final callback.

For speaker i, let Bᵢ be its output block size, ρ the nominal rate,
κ the physical log-rate limit and g = Bᵢ exp(−κ)/ρ. For a host pause
allowance 0 < aᵢ < leadᵢ exp(−κ), define δⱼ = (leadᵢ + j/ρ) exp(−κ) − aᵢ.
The [shared kernel](../lean/Unisono/Bellman/Kernel.lean) gives an upper rate
for failures at each offset j from zero through Bᵢ − 1.

    λᵢⱼ = ρ exp(κ)/Bᵢ × min(1, Q/δⱼ⁴ + Q/(3gδⱼ³) + H Bᵢ exp(κ)/(ρ min(aᵢ,g))).

At a fixed callback scale A the jitter tail is exp(−δ/A). Since
x⁴ exp(−x) reaches its maximum at four, the [tail coefficient](../lean/Unisono/Solutions/Adaptive/UnifiedDeviceLaws.lean)
Q equals `callbackFourth × 4⁴ exp(−4) / 24`. The factorial removes
the fourth moment of the unit exponential already averaged out.
The second term sums spill from earlier callbacks. The host work
allowance H is `queueModulationRatio × fpHostPausedLoad`. Disjoint
busy intervals pay for the host pauses. Initial backlog contributes
zero to the long-run rate. The evaluator searches for a low first-slot
bound by bisection on aᵢ. The proof accepts every interior split.

A missed deadline at offset j implies the request was late by at
least j exp(−κ)/ρ relative to the first output. The proof uses
`Deadline.exposed_rate` with reserve −j/ρ, then sums the rates over the
finite block. Outputs before capture zero have vanishing average cost.
[`Callback.lostCredit_rate`](../lean/Unisono/Bellman/FirstLate.lean)
bounds the long-run expected loss of credit by

    L = c.missed × (∑ᵢ ∑ⱼ λᵢⱼ) / R.

This applies to any positive number R of speakers over the full prior.
It allows the command, clock and queue history to be correlated.
Define `U_issued` and `m_issued` by replacing P(T) above with I(T), retaining the
same physical debit D(T), including the whole-frame skip cap. Theorems
`jointRate_mem`, `controller_le_issuedRate` and `savingsMargin_mem` give

    U_issued ≤ jointRate ≤ U_issued + L
    actual average expected cost ≤ U_issued + L
    max(0, m_issued − L) ≤ m ≤ m_issued.

The expected difference is formed before taking the long-run limits.
The proof needs no convergence of the individual charges. The strict
test `m_issued > L` in `below_silence_of_issued` still needs a lower bound
on sustained issued plays net of those debits. This test does not
establish that the controller satisfies it.

### Which decisions can still affect a score?

For capture rate $r$, capture block size $b$ and clock log-rate limit
$\kappa$, the [shared cutoff](../lean/Unisono/Solutions/Adaptive/UnifiedTightDrainKernel.lean)
is $B(t)=\lceil r e^\kappa t/b\rceil$. The first $B(t)$ handovers cover
every sender handover strictly before $t$, even when several blocks arrive
together.

For a score from time zero through $n>0$ seconds, take a drain $D$ at
least as long as the controller's hard latency cap and strictly longer
than one maximum output period $e^\kappa/r$. Once the history through
$B(n+D)$ decisions is fixed, the only possible saving is a change to
the next continuous playback step across a gap. For speed bound $u$,
the remaining loss per second is at most

$$
\frac{c_{\mathrm{roughness}}}{n}
\frac{\big((1+u)e^{2\kappa}-(1-u)e^{-2\kappa}\big)^2}
     {D-e^\kappa/r}.
$$

The [playback lemmas](../lean/Unisono/Spec/PlaybackPrefix.lean) account
for the first crossing of a frame and for steps on either side of a gap.
At most one roughness charge per speaker can remain unresolved. The
objective averages those charges over speakers.

For the **long-run** comparison, score through $n-D$ and divide by $n$.
The fixed delay leaves the limiting upper rate unchanged and the displayed
allowance tends to zero. This is why $B(n)$ decisions suffice in
`excess_le_prefix_forecasts`. A single finite score still needs its
boundary allowance. Use `unified-eval --prior prior.json --warm 0 --windows` to inspect both cutoffs.

## 2. Supplementary analytical results

The theorems in this section operate in simplified component or
centralized/oracle models (explicitly named in each subsection) rather than
directly on `Unisono.Spec.Solution` and `Unisono.Spec.Objectives`.

### 2.1 Component clock, stream, single-mode regulation, and level models (`Model.*`)

| Theorem | Module | What it says |
|---|---|---|
| `Model.Exchange.error_bound` | `Model.Exchange` | A bidirectional packet exchange determines clock offset up to half the minimum-delay asymmetry plus half the excess delays. |
| `Model.SupportLine.highest`, `estimate_isGreatest`, `excess_le`, `excess_near`, `error_at_centre`, `error_ahead` | `Model.SupportLine` | The lower-hull support line through two samples straddling the mean time is the highest line under all samples, minimizes total excess (maximum likelihood for independent exponential delays, up to rounding), and has explicit error bounds independent of delayed outliers. |
| `Model.LineFit.cost_le`, `error_bound`, `schedule_invariant` | `Model.LineFit` | Weighted least-squares line minimization, error bound from point errors, and invariance of synchronization to sender-clock offset and rate. |
| `Model.Stream.group_misses_iff`, `sum_sq_errors`, `dueTime_position`, `groupNeed_errors`, `group_misses_errors` | `Model.Stream` | Fleet miss condition against group need, squared timing-error decomposition, packet-header due-position formula, and perturbation bound on group need under bounded timing errors. |
| `Model.Regulation.cost_add_value`, `total_cost_ge`, `total_cost_law`, `value_step`, `distance_from_rest`, `weight_gainFor`, `gain_unique`, `at_limit`, `next_shift` | `Model.Regulation` | Deterministic dynamic-programming minimization, geometric contraction, closed-form unique weight-to-gain relation, and limit behavior for the single-mode quadratic pace regulator. |
| `Model.RegulationRandom.mean_cost_sum`, `mean_cost_law_le`, `mean_value_law_le`, `mean_cost_rate`, `mean_square_split`, `unforeseen_revision`, `distance_step`, `unforeseen_pace` | `Model.RegulationRandom` | Stochastic separation and long-run cost minimization of the linear regulation law in the single-mode quadratic model under arbitrary martingale (unforeseen) schedule revisions. |
| `Model.Gains.gains_close`, `gains_of_integers`, `law_close`, `planned`, `cost_of_distance` | `Model.Gains` | Exact closeness bounds between integer floor-rounded gains/planned cycle reads and the real-valued regulation law, plus quadratic cost of deviation from the law. |
| `Model.Level.measure_largest`, `measure_largest_le`, `integral_predictive`, `stretchCost_eq_zero`, `volume_missed`, `missed_le`, `missed_ge`, `volume_lasts`, `move_pays_iff` | `Model.Level` | After N observed stretches, the exchangeable next-stretch exceedance probability is at most `1/(N+1)`. A stretch of length D and need y costs `missed × min(max(y−l, 0), D)` at level l. The module also gives predictive integrals, missed-time bounds and a criterion for changing level. |
| `Model.Descent.clampTo_mem`, `abs_clampTo_sub_le`, `mem_of_rule`, `abs_succ_sub_le`, `sum_sub_le`, `abs_needSlope_le`, `needCost_sub_le`, `sum_needCost_sub_le` | `Model.Descent` | **Choosing a value step by step without a model of what comes** (`sum_sub_le`). No world model: the statements hold for every sequence of costs. A value `x t` is chosen for each `t`; afterwards a cost `f t` of the choice is known. The rule starts at `x₀` and sets value `t + d + 1` to value `t + d` minus the step `η > 0` times a slope `g t` of the cost of choice `t`, moved into the interval from `lo` to `hi` (`clampTo`); the slope of a choice is used `d` choices later. If each slope bounds its cost from above against a fixed value `z` of the interval, `f t (x t) - f t z ≤ g t * (x t - z)`, as a slope of a convex cost does, and every slope is at most `G` in absolute value, then over the first `T` choices the rule costs at most what `z` costs, plus `(x₀ - z) ^ 2 / (2 * η)`, plus `η * G ^ 2 * (1 / 2 + d)` for each choice; and two values in a row differ by at most `η * G` (`abs_succ_sub_le`). The case meant for the level of a playback: a stretch with the need `y` costs `a * l + c * max (y - l) 0` at the level `l` (`needCost`), which lies above its slope line (`needCost_sub_le`), so the rule applied to the needs is within `η * (max a c) ^ 2 * (1 / 2 + d)` per stretch of every fixed level in the long run, whatever the needs are (`sum_needCost_sub_le`). Nothing here is about a solution of the specification yet: the controller does not use this rule. |

### 2.2 Multi-speaker modal control (`Analysis.ModalControl`)

*Boundary:* discrete-time per-cycle linear-quadratic approximation with uniform
aligned cycles `Δt`, unconstrained real-valued per-cycle reads (omitting
continuity, speed bounds, and data availability), assumed martingale expected
increments, and a centralized shared
filtration `ℱ`. Centralized minimization theorems serve as lower-bound
benchmarks on the auxiliary per-cycle cost `multiCycleCost` (not on
`Unisono.Spec.Objectives`) that decentralized nodes cannot beat within that
per-cycle model.

| Theorem | What it says |
|---|---|
| `Analysis.weight_gainForWeight`, `gainForWeight_unique` | Exact inversion of `Regulation.weight` on `(0, 1)`: `gainForWeight c = gainFor (c^{1/4})` is the unique gain with position weight `c`. |
| `Analysis.single_cost_split`, `single_law_minimizes`, `single_law_unique_ae` | Under a fixed filtration `ℱ` and martingale expected increments, applying `Regulation.law g` to the conditional-mean state uniquely (almost everywhere, a.e.) minimizes finite-horizon expected per-cycle quadratic cost plus terminal value. |
| `Analysis.multiCycleCost_modal_split`, `multi_lipsync_minimizes`, `multi_lipsync_unique_ae`, `multi_lipsync_cost_rate`, `multi_lipsync_law_cost_le` | Centralized full-information lip-sync benchmark on `multiCycleCost`: orthogonal modal decomposition into common mode (tracking weight `cΘ`) and differential mode (weight `cS + cΘ`, where `cS` is the synchronization weight), with two-gain `modalRead` as the a.e. unique finite-horizon and long-run minimizer. |
| `Analysis.multi_lowlatency_minimizes`, `multi_lowlatency_unique_ae` | Centralized `multiCycleCost` benchmark when tracking weight `cΘ = 0` and mean-latency/missed-sample costs are omitted: `consensusRead` holds mean pace constant and applies `law gDiff` (with differential-mode gain `gDiff`) to differential mode (requires an additional small common-mode loop in practice to prevent drift). |
| `Analysis.decentralized_star_cost_eq`, `symmetric_star_cost_split`, `decentralized_star_uncorrelated_minimizes`, `consensus_one_hot_var` | `multiCycleCost` decomposition for symmetric pure-star policies across `R` speakers into shared common vs. private uncorrelated components (weighting private errors by `((R - 1) / R) cS + cΘ`), minimization of `multiCycleCost` when cross-receiver errors are uncorrelated, and zero-mean projection norm `((R - 1) / R) Δ²` of a single-speaker step `Δ`. |

### 2.3 Spectral factorization and steady-state Riccati algebra (`Analysis.Spectral`)

*Boundary:* standalone frequency-domain and scalar random-walk algebraic
identities. `clockProcessCov_nonneg` proves positive semidefiniteness of the
2×2 state-space covariance formula. The hypotheses are local to this calculation.

| Theorem | What it says |
|---|---|
| `Analysis.weight_factor`, `step_step`, `butterworth` | Discrete unit-circle spectral factorization (in unit-circle variable `z`) of `weight g + |1 - z|⁴` matching the closed-loop characteristic polynomial of `Regulation.step g`, and continuous-time second-order Butterworth factorization with damping ratio `ζ = 1 / √2`. |
| `Analysis.filterRoot_eq`, `filterRoot_unique`, `estimate_factor`, `riccati_fixed`, `posterior_variance`, `revision_variance` | Unique root `a ∈ (0, 1)` of `a² - (2 + q / r) a + 1 = 0` (for process variance `q` and measurement variance `r`) giving the steady-state scalar random-walk Riccati fixed point, Kalman gain `1 - a`, posterior variance `r (1 - a)`, and squared innovation-revision variance `q`. |
| `Analysis.clockProcessCov_nonneg` | The 2×2 two-state oscillator process-noise covariance matrix `Q(dt)` parameterized by `ClockNoise` white and random-walk frequency-noise variance rates `(q₀, q₂)` is positive semidefinite for every time interval `dt ≥ 0`. |

### 2.4 Star and peer graph clock estimation (`Analysis.Estimation`)

*Boundary:* static linear algebraic and square-integrable (`L²`) random-variable
identities on fixed measurement graphs. `thomson_blue_least_variance` assumes
zero-mean, mutually uncorrelated edge errors (shared wireless media can
correlate links, and static asymmetries induce bias `graph_estimator_bias`).

| Theorem | What it says |
|---|---|
| `Analysis.star_pair_error_same`, `star_pair_error_heterogeneous`, `disciplined_schedule_error`, `residual_variance_sub`, `residual_variance_L2` | Sender-clock wander cancels across receivers sharing one linear filter, leaks under heterogeneous filters, is reduced by an index-aligned common schedule correction, and inverse-variance residuals have strictly smaller second moment `σ_r² - V_bc` (raw error variance `σ_r²` minus broadcast variance `V_bc`) under pairwise-uncorrelated `L²` errors. |
| `Analysis.linear_unbiased_iff_unitFlow`, `graph_estimator_bias`, `thomson_blue_least_variance` | On any directed measurement graph, linear unbiasedness for phase difference `φ(t) - φ(s)` between nodes `s` and `t` holds if and only if weights `f_e` form a unit `s → t` flow; static edge biases `α_e` yield exact bias `∑ f_e α_e`; the electrical (Laplacian) flow is the unique best linear unbiased estimator (BLUE), minimizing `∑ var_e f_e²` (for edge error variances `var_e`) and attaining the effective resistance. |
| `Analysis.star_effective_resistance`, `complete_graph_effective_resistance`, `complete_graph_equal_budget`, `wifi_sender_wired_peers_resistance`, `triangle_blue_bias` | Closed-form effective resistance on star graphs (`v₁ + v₂` for star edge variances `v₁, v₂`), complete `N`-node peer graphs `K_N` (`2 v / N` at common edge variance `v`, or `v` at equal total probe budget), and two-speaker wireless-sender/wired-peer triangles (`2 v_W v_P / (2 v_W + v_P)` for wireless variance `v_W` and peer variance `v_P`), plus exact triangle BLUE bias under link asymmetries. |

### 2.5 Continuous-time Campbell pause margin (`Analysis.Level`)

*Boundary:* standalone continuous-time Campbell-formula model of link pauses
only (not outages), measuring missed audio in seconds per second rather than
discrete missed samples, and omitting block boundaries, resampler lookahead,
background jitter tails, and overlapping pauses.

| Theorem | What it says |
|---|---|
| `Analysis.margin_best_missed`, `margin_best_tracking` | Global minimization quantile conditions for playout margin `m` under Campbell mean-latency plus missed-fraction cost `J_buf(m)` (and with quadratic target-margin tracking). |
| `Analysis.fleet_average_missed_cost` | Linearity of Campbell missed-audio cost over the fleet-averaged pause intensity measure. |
| `Analysis.margin_best_exponential` | For exponential pause duration of mean h, arrival rate λ and positive latency and miss prices, the global minimizing margin is `max(0, h log(λ w_M / w_Λ))`. Zero miss price gives zero margin. |

## 3. Production core code (`crates/unisono-core`)

Every theorem below targets the Aeneas-translated Rust functions in
`lean/UnisonoCore`.

### 3.1 Fixed-point arithmetic (`Fixed`)

| Theorem | What it says |
|---|---|
| `Fixed.saturate_spec`, `mul_shift_spec`, `div_floor_spec`, `div_floor_wide_spec`, `rem_euclid_wide_spec`, `root_spec` | Exact integer specifications for 64-bit saturation, rounded fixed-point product, floor division on 64-bit (`i64`) and 128-bit (`i128`) signed integers, Euclidean remainder (`none` modulo zero), and integer square root. |
| `Fixed.saturating_mul_i128_spec`, `saturating_mul_i64_spec`, `scale_div_pow2_spec` | Exact clamped specifications for saturating 128-bit and 64-bit multiplication and exact overflow-safe `(num * 2^min(shift, 64)) / den` floor division (returning `0` when `den ≤ 0`). |

### 3.2 Version 2 wire packets (`Packet`)

| Theorem | What it says |
|---|---|
| `Packet.read_spec`, `write_spec`, `kind_spec` | Little-endian multi-byte reads and writes (up to 8 bytes) and 6-byte magic/version-2/kind header inspection. |
| `Packet.payload_spec`, `validate_audio_spec`, `parse_audio_valid`, `write_audio_spec`, `audio_roundtrip`, `write_report_spec`, `report_roundtrip`, `write_echo_spec`, `echo_roundtrip`, `write_request_spec`, `request_roundtrip` | Exact serialized layouts, zero-padded reports, version 2 40-byte `Echo` (carrying both `arrival` and `departure`), semantic header validation, and exact write-then-parse round-trips for `Audio`, `Report`, `Echo`, and `Request`. |
| `Packet.write_peer_probe_spec`, `peer_probe_roundtrip`, `write_peer_echo_spec`, `peer_echo_roundtrip` | Exact serialized layouts and write-then-parse round-trips for 32-byte `PeerProbe` and 48-byte `PeerEcho`. |
| `Packet.parse_audio_kind`, `parse_report_kind`, `parse_echo_kind`, `parse_request_kind`, `parse_peer_probe_kind`, `parse_peer_echo_kind`, `parse_peer_relay_kind` | Every packet kind tag dispatches exclusively to its matching parser (no packet is accepted as two kinds). |
| `Packet.parse_audio_total`, `write_audio_total`, `parse_report_total`, `write_report_total`, `parse_echo_total`, `write_echo_total`, `parse_request_total`, `write_request_total`, `parse_needs_total`, `write_needs_total`, `parse_peer_probe_total`, `write_peer_probe_total`, `parse_peer_echo_total`, `write_peer_echo_total`, `parse_peer_relay_total`, `write_peer_relay_total` | All version 2 packet parsers and serializers (including `PeerProbe`, `PeerEcho`, `PeerRelay`, and report `Recent` needs) return for every input: no network bytes can crash or trap a parser. |

### 3.3 Legacy lower-hull clock estimator (`Relation`, `Estimate`)

Theorems in both `Unisono.Relation` and `Unisono.Estimate` live in the
`Unisono.Relation` namespace:

| Theorem | What it says |
|---|---|
| `Relation.fit_spec`, `mean_time_spec`, `anchor_near_mean`, `through_best`, `through_excess` | `fit` changes only the line, stores a slope-limited support line under all kept samples through two samples straddling the rounded mean time, and matches the excess-minimizing support line of Section 2.1 in real numbers. |
| `Relation.side_spec`, `is_under_spec`, `bridge_spec`, `slope_within_spec`, `limited_spec`, `eval_spec` | Exact specifications for point-line side test, lower-envelope test, support bridge, slope clamping, and clamped line evaluation. |
| `Relation.put_spec`, `drop_oldest_spec`, `forget_before_spec`, `new_spec`, `remember_spec`, `reset_window_spec`, `consider_spec`, `overtaken_spec`, `append_spec`, `keep_spec`, `end_window_spec`, `observe_spec`, `observe_later`, `observe_in_order`, `observe_total`, `end_window_total` | Window management, kept-count bound `len ≤ M` (window capacity `M`), rejection of overtaken packets, acceptance of all non-overtaken packets, and totality for all inputs. |

### 3.4 Audio device clock regressor (`Device`)

| Theorem | What it says |
|---|---|
| `Device.fit_spec`, `when_spec`, `when_cycle_spec`, `beyondZ_eq_floor_lineFit`, `beyondSlopeQ16Z_eq_floor_lineFit` | Exact non-wrapping regression sums, frame-time and cycle-duration evaluation, and exact agreement with the floor-rounded least-squares line of Section 2.1. |
| `Device.observe_spec`, `observe_after_aside`, `step_spec`, `push_spec`, `start_spec`, `shift_spec`, `observe_total`, `when_total` | Outlier setting-aside (at most one report aside in a row), window insertion/reset/shift invariants, and totality. |

### 3.5 Frame presence bitmap (`Presence`)

| Theorem | What it says |
|---|---|
| `Presence.mark_spec`, `mark_frame_spec`, `countOf_total`, `Arrived.comm`, `Arrived.again` | Exact frame-membership update, outcome counting, order-commutativity of arrivals, and idempotence of duplicate packets. |
| `Presence.advance_spec`, `run_spec`, `gap_spec`, `held_spec`, `new_spec`, `restart_spec`, `width_spec`, `covers_spec` | Playhead advancement, contiguous held/missing run lengths, capacity width, and timeline restart. |

### 3.6 Four-timestamp NTP exchanges and sliding minimum-RTT selection (`MinRtt`)

| Theorem | What it says |
|---|---|
| `MinRtt.ntp_exchange_spec` | Exact integer specification of a four-timestamp Network Time Protocol (NTP) exchange (`ntp_exchange`, given client transmit `T1`, responder receive `T2`, responder transmit `T3`, and client receive `T4`): rejects negative responder processing time `T3 - T2 < 0` or negative round-trip time (RTT) `(T4 - T1) - (T3 - T2) < 0`, and otherwise returns clamped nonnegative `rtt_ns`, exact `offset_ns = floor(((T2 - T1) + (T3 - T4)) / 2)`, and `midpoint_ns`. |
| `MinRtt.new_spec`, `reset_spec`, `observe_spec`, `path_ns_spec`, `variance_ns2_spec`, `uncalibrated_variance_spec` | Totality, ring-length invariant `len ≤ W` (sliding window capacity `W`), nonnegative `path_ns`, variance-floor enforcement on every emitted measurement, inflated variance `(rtt / 2)²` for uncalibrated single-sample windows (`len < 2`), and strict monotonic deduplication of emitted exchange identifiers. |

### 3.7 Two-state fixed-point Kalman filter (`Kalman`)

| Theorem | What it says |
|---|---|
| `Kalman.enforce_psd_spec`, `new_spec`, `anchor_spec`, `anchor_with_freq_spec`, `predict_psd`, `update_psd`, `to_line_spec` | Totality, 2×2 covariance positive semidefiniteness (diagonal entries `p00 ≥ 0`, `p11 ≥ 0`, off-diagonal `p01² ≤ p00 * p11`) preserved across initialization, zero- and preserved-frequency anchoring, prediction, and Joseph-form update (enforced by explicit clamping in `enforce_psd`), and valid `Line` export (`run = LINE_RUN > 0`). |
| `Kalman.predict_zero_fixed_point`, `update_zero_innovation_fixed_point`, `to_line_zero_fixed_point` | Zero-residual, zero-frequency anchored filter state `(base_offset_ns, 0, 0)` is an exact fixed point of `predict` and zero-innovation `update`, exporting the exact constant offset line. |

### 3.8 Fixed-point graph-Laplacian BLUE solver (`Blue`)

| Theorem | What it says |
|---|---|
| `Blue.solve_ldlt_total`, `solve_ldlt_zero_rhs` | The square-root-free lower-diagonal-transpose (`LDL^T`) triangular solver returns for every input and maps an all-zero right-hand side to an exact all-zero solution. |
| `Blue.solve_blue_spec` | `solve_blue` returns for every input, caps `active_count ≤ MAX_PEERS`, clamps positive output variances into `[1, MAX_OUT_VAR_NS2]`, and sets `self_diff_var_ns2 = 0` when `active_count = 1`. |
| `Blue.solve_blue_single_edge_star` | On a single-edge two-host graph `(0 → 1)` with measured offset `d` and variance `v`, `solve_blue` recovers the exact offset `-d`, `self_diff_offset_ns = 0`, and `common_var_ns2 = min(v, MAX_OUT_VAR_NS2)`. |

### 3.9 Playback regulator and timing (`Player`, `Gains`, `Due`)

`Unisono.Gains` defines `Player.gain_spec`, `Player.gains_spec`, and
`Player.regulate_spec` inside the `Unisono.Player` namespace:

| Theorem | What it says |
|---|---|
| `Player.cycle_spec`, `cycle_step_small`, `step_clamped_spec`, `gain_spec`, `gains_spec`, `regulate_spec` | Single-mode `Player` cycle totality, resampler pace-limit safety (`|offset| < 2^56`), exact cycle-gain calculation, and closeness of computed gains and planned cycle reads to Section 2.1's regulation law. |
| `Player.modal_cycle_spec`, `modal_cycle_step_small`, `modal_star_matches_player` | `ModalPlayer.cycle` totality, preservation of regulation settings, pace-limit safety (`|offset| ≤ reachOf limit < 2^56`), and exact Star equivalence: when `peer_active = false` and `was_peer = false`, `ModalPlayer.cycle` produces the identical `Plan` and playback state as single-mode `Player.cycle` at `star_gain`. |
| `Due.due_spec`, `Due.dueUnits_eq_floor`, `Player.sender_time_total`, `due_total`, `position_units_total`, `position_from_units_total`, `step_units_total`, `step_new_total`, `position_advance_total`, `step_from_parts_per_billion_total` | Exact formula and validity domain of `timing::due` (rounded down to `2⁻³²` frame), and totality of all time, position, and step conversions. |

### 3.10 Unified Peer/Star synchronization engine (`Sync`)

| Theorem | What it says |
|---|---|
| `Sync.new_total`, `add_peer_total`, `set_sender_clock_id_total`, `reset_sender_clock_total`, `on_sender_echo_total`, `next_peer_probe_total`, `on_peer_echo_total`, `build_relay_total`, `on_peer_relay_total`, `update_modal_filters_total`, `step_total` | Every public method of `Sync` (and its internal modal-filter transition helper) returns for every state and input. |
| `Sync.on_peer_probe_allowlist` | `Sync.on_peer_probe` replies with `some PeerEcho` only when stream and target match and `probe.prober` is a configured peer in the static peer table; unknown senders always get `none`. |
| `Sync.publish_star_spec`, `zero_peers_no_peer_traffic`, `step_zero_peers_star` | With `peer_count = 0`, `Sync` emits zero peer probes or relays, rejects incoming peer probes and relays, and `Sync.step` always publishes a Star snapshot (`peer_active = false`, `active_peers = 0`, `diff_var_ns2 = 0`, `fleet_line = ZERO_LINE`, `common_line = sender_filter.to_line`). |

### 3.11 Receiver state machine (`Receiver`)

| Theorem | What it says |
|---|---|
| `Receiver.packet_spec`, `follows_after_silence`, `late_run_is_short`, `restart_stores`, `adopt_spec`, `keep_newest_spec`, `new_spec` | Timeline adoption, silence-timeout recovery, late-packet restart, and clock-identifier reset handling (preserving path state on the same clock, clearing it on a new clock). |
| `Receiver.wrong_stream_packet_noop`, `wrong_stream_echo_noop`, `single_stray_timeline_noop` | Packets of another stream and a single stray packet of another timeline leave playback, schedule, clock estimate, path delay, answers, and departures unchanged. |
| `Receiver.take_spec`, `take_idle`, `skip_spec`, `cycle_spec`, `due_at_total`, `echo_spec`, `report_spec`, `reported_spec` | Monotonic playhead, contiguous held/missing frame runs, cycle-planning totality, and isolation of path-delay updates from timeline and frame storage. |

### 3.12 Sender state machine (`Sender`)

| Theorem | What it says |
|---|---|
| `Sender.packet_spec`, `current_level_spec`, `levelAt_eq_floor`, `packet_ramp_consistent`, `level_spec`, `restart_spec`, `departed_spec`, `answer_spec` | Contiguous packet numbering, exact non-accumulating ramp levels rounded down, timeline monotonicity on restart, and `Echo` generation (carrying arrival and departure) without mutating stream state. |

### 3.13 Needs, answers, and arrivals tables (`Needs`, `Answers`, `Arrivals`)

| Theorem | What it says |
|---|---|
| `Needs.new_total`, `clear_total`, `observe_total`, `newest_total`, `get_total`, `recent_total` | Stretch-need tracking returns for every input. |
| `Answers.new_total`, `observe_total`, `shortest_total`, `clear_spec` | Sliding shortest-RTT window table returns for every input, and `clear` empties every slot. |
| `Arrivals.find_spec`, `record_spec` | Departure/arrival lookup table preserves and retrieves the recorded timestamp of each sequence number. |

### 3.14 Loop round bounds (`Rounds`)

| Theorem | What it says |
|---|---|
| `Rounds.endsWithin_of_measure` | Any translated loop whose measure strictly decreases at each step terminates within that bound. |
| `Rounds.mark_rounds`, `run_rounds`, `gap_rounds`, `advance_rounds`, `clear_rounds`, `find_rounds`, `sums_rounds`, `shift_rounds` | Explicit upper bounds on loop iterations for the audio-thread presence, arrival, and device-regression loops. |

### 3.15 Production core event harness

[Solutions.Core](../lean/Unisono/Solutions/Core.lean) composes translated
functions into an event-driven `Solution`. `solution_append` and `memoryOf_append`
describe processing an additional event. `usesGraph_of_peers` and
`isStar_of_no_peers` restrict communication. `sync_zero_peers_inv` and
`star_no_peer_messages` describe the zero-peer case. `modal_cycle_full_spec`,
`receiver_cycle_plan_spec`, and `planPlays_succ_sub` concern playback plans.
The Rust runtime itself is exercised by integration tests.

## 4. Open work

- Bound the actual bounded-memory estimator's forecast error and the
  controller's remaining decision losses over the full prior.
- Tighten the positive comparator floor and the symbolic gap on the same
  networked deployment and objective. Demonstrate that the certified gap
  rules out silence. A simulation ratio alone cannot do this.
- Port the research controller to Rust and connect its implementation
  to the verified definitions, including numerical approximation errors.
