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
