# unisono

Unisono streams uncompressed PCM audio over UDP from one sender to multiple
speakers. Each receiver has its own clock. The goal is to play the same sample
at the same time while keeping latency, speed changes, gaps, and breaks low.

The repository contains a **Rust audio system** and a **Lean research
controller**. The Rust system runs today with virtual devices and optional
Linux audio backends. The research controller runs in Lean. Porting it to
Rust and proving a tight end-to-end optimality gap are open work.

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

The prior is a **modeling assumption**. No network measurements were
used to fit it. Gaussian processes and random events describe variation
over time. A hyperprior sets their scales, timescales, and rates. We
choose the physical units, centers, and spreads of those distributions.
For example, between distinct hosts the model draws a round-trip
propagation floor of `1 ms × exp(1.4 × network + 0.49 × route + 0.35 × Z)`.
Here `network` is the larger of the two host scores, and `route` and `Z`
are independent standard normal draws for the pair. The **1 ms is a
chosen constant**. It gives the floor when all three inputs are zero.
A draw can be smaller or larger. Queueing and other delays add to it.
Shared scores correlate links without assigning network types.

At a random switch, the affected entity draws fresh parameters from the
hyperprior conditional on the persistent environment. A link can change
its jitter scale while keeping the same propagation floor. A target
switch changes the requested latency. Neither resets the clocks.

The [native evaluator](lean/UnifiedEval.lean) runs the adaptive coded
controller on a three-host, two-speaker example. The Lean specification
and controller accept arbitrary finite deployments. After setting up the
[build tools](#checking), run a short reproducible sweep with

```sh
tools/lean-build.sh unified-eval
lean/.lake/build/bin/unified-eval --self-test
lean/.lake/build/bin/unified-eval --seed 1 --runs 1 --warm 1 --seconds 1 --drain 1
```

The four profiles use the **same environment and algorithm**. They change
the weights on the six objective terms. Weights are symbolic in the proofs.

| Profile | Sync | Latency | Tracking | Roughness | Missed | Discontinuities |
|---|---:|---:|---:|---:|---:|---:|
| Unit | 1 | 1 | 1 | 1 | 1 | 1 |
| HiFi | 50,000,000 | 10 | 100 | 1 | 1 | 1 |
| Live | 10,000,000 | 2,000 | 100 | 1 | 1 | 1 |
| LipSync | 10,000,000 | 10 | 50,000 | 1 | 1 | 1 |

Use `--profile Live` to select a single row, `--windows` to inspect sender
decisions, and `--trace-levels` to see level changes. With `--warm 0`, the
evaluator also reports the sender decision count and the bound on the cost
that later decisions could still save on the scored prefix. The evaluator uses
finite histories, time grids, and `Float` arithmetic. A short run checks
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
an initial policy restriction, and the cost above a comparison cap. The
[forecast bound](lean/Unisono/Bellman/Forecast.lean) prices sender decisions
using the difference between two continuations. Its mean-square benchmark
is the conditional expectation given the sender's history. Bounding the actual
controller's errors tightly enough to certify a useful networked gap remains
open. The [proof guide](docs/theorems.md) explains the assumptions and
links to the [specification](docs/specification.pdf).

`just rust-integration` runs the shipped Rust network and playback engines
on scripted clocks and links. These fixtures cover wire behavior and audio
regressions. Use `unified-eval` for research measurements under the prior.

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
