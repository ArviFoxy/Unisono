# Agent Instructions

Read [PRINCIPLES.md](PRINCIPLES.md) and [CONTRIBUTING.md](CONTRIBUTING.md) before making changes.

## Dual Objective & Unified Model Invariants

This repository pursues a **dual objective** where realism and tractability are a negotiation:

1. **Realistic end-to-end world model (estimation and control):** one unified stochastic model
   encompassing all real-world disturbances (network jitter, FIFO pauses, clustered outages,
   shared-medium storms, packet loss, wandering clocks, device callback jitter, corrupted and
   outlying device timestamps, dynamic link delays/asymmetry, and regime switching).
2. **Optimal solution formally proved in Lean:** one unified adaptive algorithm whose error is
   quantified and proved optimal in Lean, ready to port to Rust in the next stage.

Follow these non-negotiable architectural invariants:

- **One and only one model of the world (`UnifiedWorld`):** Do **not** introduce multiple
  competing spec models, model variants, or hardcoded deployment scenarios. All legacy models
  (`Ideal`, `Bounded`, `Delays`, `SecondOrder`, standalone `GenerativeWorld`, `ProposedWorld`,
  standalone multi-member `StreamingWorld`, standalone spliced `RegimeSwitch`, and the six
  scenario deployments in `Regimes.lean`) are **DEPRECATED**: keep them compiling where
  primitives are reused, mark them clearly deprecated, and exclude them from headline spec
  theorems, audits, and documentation.
- **Hierarchical Bayesian structure with stochastic processes:** All physical components
  (clocks, links, disturbances, device noise, target latency) are continuous-time stochastic
  processes — **not** static constants. Their scales/energies and timescales are drawn from
  continuous hierarchical hyperpriors covering all real-world regimes continuously (every
  disturbance distribution is active almost surely). Regime switching is modeled in the same
  principled Bayesian way: independent per-entity switching processes (whose switch rates
  themselves come from hyperpriors) redraw entity disturbance hyperparameters from the
  hyperprior while topology and continuous clock/audio timelines persist.
- **Known deployment topology, zero environment leakage:** Arbitrary finite host/speaker
  topology and local hardware contract (`H`, `R`, sender, speaker hosts/devices, nominal rate,
  block sizes, request leads, capture buffer, bandwidth budget), together with objective
  weights, resampler lookahead, speed bound, and algorithm knobs (grid sizes, horizons, window
  lengths), are **known inputs** to both model and solution — **never** hardcode a fixed topology
  (such as 3 hosts / 2 speakers) into the model definition. Conversely, **zero** environment,
  link, clock, or disturbance hyperparameters (including `pairShape`) are ever leaked to a
  solution.
- **Zero hardcoded magic constants & fully symbolic parametric error bounds (BANNED: knob tuning
  or parameter specialization):**
  - **Only wide physical limits** (such as oscillator rate bounds derived from `maxClockLogRate`)
    may be constants. **Nothing else** is allowed to be hardcoded in the solution: no hardcoded
    grid sizes, breakpoints, latency horizons, window lengths, ring capacities, thresholds, or
    magic numbers. Every quantity must either be computed cleanly from parameters or be an
    explicit parameter propagated all the way up to the top-level solution and theorems.
  - **Knob tuning and parameter specialization are BANNED:** Headline error and optimality bounds
    must **never** specialize objective weights (`c : Weights`), speed bound (`u`), `lookahead`,
    or any algorithm parameter (`maxLat`, `latGrid`, `slopeGridHalf`, `adaptTime`, `ermWindow`,
    etc.) to a concrete tuned value.
  - **WHY (read carefully and uphold this in every theorem and algorithm edit):**
    1. **Full symbolic error formula:** We want to see the **full symbolic expression of the error
       bound as a function of all parameters and all 6 objective weights**, showing explicitly how
       every knob and weight drives every error term (`O(1 / slopeGridHalf)`, `O(maxLat / latGrid)`,
       `O(maxLat / adaptTime)`, `O(u)`, `O(c_sync / c_missed)`, etc.).
    2. **No hidden trade-offs or overfitting:** Hardcoded magic constants (`10 s`, `120` grid steps,
       `81` slope points, fixed breakpoints) or tuned knobs (`u`, `adaptTime`, `ermWindow`, fixed
       `c`) hide real trade-offs, prevent checking that discretization/window errors actually vanish
       as resolution improves, and let a single concrete number be overfitted to one point.
    3. **Real-world Rust portability:** A real implementation must be able to derive or choose
       parameters for any deployment and any user cost weights with a proved symbolic guarantee,
       never mystery magic numbers.
- **Modify existing code, do not rewrite from scratch:** Build `UnifiedWorld` and its proofs
  directly by extending and composing the existing generative (`StreamingWorld`,
  `GenerativeWorld`, `StationaryGaussian`), regime-switching (`RegimeSwitch`), and adaptive
  proof modules.
- **One Rust-portable adaptive algorithm:** Provide **one** unified, strictly computable,
  bounded-memory, real-time-implementable adaptive algorithm polymorphic over arbitrary finite
  topologies (no static wired-vs-Wi-Fi variants), proving a tight certified optimality gap
  against the Bayes oracle floor on `UnifiedWorld`.
- **Unconditional bounds only — no conditioned-model or side-by-side scenario side-quests:**
  Prove **unconditional** error and optimality bounds directly over the full `UnifiedWorld`
  prior (`unifiedMeasure`). Do **not** go on side-quests proving bounds on conditioned
  sub-models or prior slices, nor side-by-side (SxS) scenario or baseline-ablation suites.
  The **only** reason to split on parameters is as an internal case-by-case decomposition
  within a proof whose resulting theorem is an unconditional bound over the full prior.
- **Numbers first — one canonical Lean simulator & evaluator gating all new proofs:**
  Never duplicate the simulator or bound evaluator in ad-hoc scripts with placeholders or
  hand-copied tables. Maintain **one** version-controlled native Lean simulator & evaluator
  (`lean/UnifiedEval.lean`, built via `./tools/lean-build.sh unified-eval` and sharing
  `UnifiedWorldKernel` and `UnifiedBoundKernel` directly with formal proofs). Before writing
  new Lean proof modules or claiming progress, evaluate every term mechanically in physical
  units across a parametric sweep of weight profiles (keeping all 6 weights `c : Weights`
  100% parametric in all theorems — never hardcoding weights!): unit weights, realistic
  multi-room sync weights (e.g. 1 ms RMS sync ≈ 0.1% audio drop), low-latency live weights,
  and lip-sync tracking weights. Report per-objective `U / F`, `Sim_Blind / Sim_Oracle`,
  `2 * U / Silence`, and the explicit non-vacuous region of weight space. If any term is
  physically absurd or `upper ≥ silence`, explicitly label it a **coarse finiteness bound**
  (vacuous for optimality). Keep "excludes `Silence`" only as a minimum baseline check; the
  real target is a tight parametric `U / F` across realistic physical weight ranges with
  non-saturating tails up to `max xiNet ≈ 3`.
- **No vacuous optimality certificates (must exclude `Silence` and have a positive floor):**
  Never label a `UnifiedOptimalWithin` theorem "optimality" or pin it as a headline
  optimality result unless a Lean theorem proves the same unconditional gap excludes
  `CodedSolution.silence` and uses a strictly positive oracle floor.
- **No hypothesis-laundering (never count assumed-performance lemmas as results):**
  Lemmas taking unproved hypotheses on the solution's own closed-loop behavior (mute rate,
  sync error, `noEvict`, delivery rate, etc.) are internal scaffolding only — never count
  them as achieved results until every such hypothesis is unconditionally discharged from
  the algorithm and world definitions alone.
- **No local-only substitutes for networked streaming:**
  Theorems restricting all speakers to the sending host (`dep.host r = dep.sender`) are unit
  checks only, never end-to-end streaming results. Headline bounds must cover multi-host
  networked deployments (`∃ r, dep.host r ≠ dep.sender` and cross-host speaker sync).
- **Bottleneck-first filter — justify every new file by its direct effect on the gap:**
  Before creating a new Lean file or proof campaign, state in one sentence which numerical
  term in `(unconditionalUpperBound - bayesOracleFloor)` it directly shrinks (or which
  verified realism bug in `UnifiedWorld` it fixes). Do not write side-proofs or polish
  docs/audits around coarse or vacuous bounds while the core unconditional gap is open.
- **Honest naming and status reporting — zero hype:**
  Name theorems and report progress strictly by what is literally proved (no "tight",
  "sharp", "optimal", or "headline" without the networked numerical ratio to back it).
  Every status update must separate unconditionally proved networked numbers, internal
  scaffolding with open hypotheses, and the remaining gap.
- **Commit and push as you go:** Commit and push clean milestones to the working branch as
  work progresses. Never merge PRs.

## Parallel Lean Workflow (Single Checkout, Shared Cache)

Lake does not acquire a workspace build lock, so running multiple raw `lake build`
processes in the same checkout can corrupt `lean/.lake/build`. Always use the
repo's wrappers instead of invoking `lake build`, `lake exe`, or `lake update`
directly:

- **Read-only parallel typechecking (`tools/lean-check.sh`):**
  ```bash
  tools/lean-check.sh lean/Unisono/Spec/SomeFile.lean
  ```
  Runs `lake env lean` with the library's `lakefile.toml` options
  (`-DautoImplicit=false -DwarningAsError=true` for `Unisono/`) without writing
  any build artifacts. It acquires a shared (`flock -s`) lock on
  `lean/.lake/build.lock`, so any number of subagents can check different Lean
  files concurrently while staying safe against concurrent builds.

- **Mutating Lake builds & artifact publication (`tools/lean-build.sh`):**
  ```bash
  tools/lean-build.sh Unisono.Spec.SomeModule
  tools/lean-build.sh --lake exe cache get
  ```
  Acquires an exclusive (`flock -x`) lock on `lean/.lake/build.lock` and enables
  the shared per-project Lake artifact cache (`LAKE_ARTIFACT_CACHE=true`,
  `LAKE_RESTORE_ARTIFACTS=true`, `LAKE_CACHE_DIR="${XDG_CACHE_HOME:-$HOME/.cache}/lake-unisono"`).
  Because `LAKE_RESTORE_ARTIFACTS=true` hard-links cached `.olean` files into
  `lean/.lake/build/lib/lean/`, subsequent parallel `tools/lean-check.sh` calls
  immediately see newly built upstream modules.

### Recommended Multi-Agent Pattern

1. Pre-build shared upstream modules once with `tools/lean-build.sh <UpstreamTargets>`.
2. Fan out subagents on disjoint leaf `.lean` files in the same checkout; each
   subagent iterates using `tools/lean-check.sh <file.lean>` in parallel.
3. Once a file passes `tools/lean-check.sh`, publish its `.olean` with
   `tools/lean-build.sh <ModuleName>` (the lock serializes publication safely).

### CPU Parallelism

Do **not** throttle per-agent threads (do not set `LEAN_NUM_THREADS` or pass
small `-j` caps to `lake build`). Let Lean and Lake use full CPU parallelism
to maximize utilization.

## Lean Proof Performance & Modularity

Keep Lean modules and proof contexts small so elaboration stays fast, Lake
parallelizes cleanly across files, and `tools/lean-check.sh` turnarounds stay
in seconds rather than minutes:

- **Module size guideline (soft):** As a rule of thumb, aim for **≤ 2,000 lines**
  per `.lean` file and consider modularizing along clean phase or abstraction
  boundaries once a file approaches **3,000 lines** (well below the repository's
  1 MB hard file-size cap). Edge cases where keeping a cohesive proof together
  is cleaner are fine; just avoid growing a single file into a huge monolith
  when it splits cleanly into `.olean`-cached layers.
- **Proof/lemma size & local context (soft):** As a rule of thumb, keep
  individual theorems/lemmas around **≤ 80 lines** where practical. When a proof
  accumulates ~20+ local hypotheses or slows down, extract focused
  `private theorem` helpers taking only the hypotheses they need, drop dead
  hypotheses with `clear`, and scope arithmetic solvers with
  `linarith only [...]` / `nlinarith only [...]`.
- **Fast, deterministic tactics:** Prefer `simp only [...]`, `rw [...]`,
  `exact`, and `refine` over bare `simp` or `aesop`. Avoid repeating expensive
  `simp`/`ring`/`positivity` calls over huge unfolded terms; name repeated
  subexpressions with short helper definitions.
- **Proof-term hygiene:** Prefer `have` (opaque proof term) over `let` for
  proofs that do not need definitional unfolding, and keep `section` `variable`
  blocks narrow so helper lemmas do not carry unused typeclasses or parameters.
- **Minimal imports:** Import only the narrowest upstream modules required;
  never `import Mathlib`. Keep heavy measure-theory or analysis imports out of
  pure algebraic or computable kernel files.
