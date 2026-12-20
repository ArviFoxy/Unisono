# Contributing

## Checking a change

`just check` runs the full CI verification suite; see [README.md](README.md)
for what it checks and which tools it requires. Make sure it passes before
considering a change ready.

Whenever you modify `crates/unisono-core`, `just prove` automatically
regenerates the gitignored Lean translation in `lean/UnisonoCore/` via
`tools/extract.sh` before checking the proofs in `lean/Unisono`.

For Lean development, use `tools/lean-check.sh <file.lean>` for concurrent
read-only checking and `tools/lean-build.sh [Target ...]` for locked `lake build`
invocations backed by the shared per-project artifact cache; see
[AGENTS.md](AGENTS.md).

CI also checks dependencies against `deny.toml` for known security advisories,
allowed licences, and approved sources. If `cargo-deny` is installed locally,
run `just dependencies` to execute the same check.

## Requirements

- **Keep `unisono-core` translatable and panic-free.** Follow the Rust subset
  and rules documented in `docs/core-rust.md`.
- **Write falsifiable tests.** Name each test after the failure it catches, and
  derive expected values from the specification or an independent calculation
  rather than copying program output. When a test asserts a quantitative bound,
  pair it with a fault-injection test demonstrating that the bound can fail.
- **Back behavioural claims with proofs or tests.** Keep `docs/model.md`
  explicit about which claims are proved in Lean and which are not.
- **Keep real-time paths lock-free and allocation-free.** Code running on
  real-time threads must not allocate, lock, or enter the kernel; see
  `docs/realtime.md`.
- **Keep documentation in sync with code.** Update `docs/protocol.md` in the
  same commit as any wire-format change.

## Commits

Write commit messages in full sentences explaining what changed and why. Keep
each commit passing `just check` on its own so changes are straightforward to
review and revert.

## Licence

Contributions are licensed under the [GNU Affero General Public License,
version 3 only](LICENSE). Start each source file with
`SPDX-License-Identifier: AGPL-3.0-only` in a comment. In executable scripts,
place the comment immediately after the shebang.
