# Agent Instructions

Read [PRINCIPLES.md](PRINCIPLES.md) and [CONTRIBUTING.md](CONTRIBUTING.md) before making changes.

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
