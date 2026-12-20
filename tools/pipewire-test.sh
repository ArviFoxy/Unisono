#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only

# Runs the ignored tests of crates/unisono-pipewire against a private PipeWire
# instance (started by tools/with-pipewire.sh).
set -euo pipefail

script="$(cd "$(dirname "$0")" && pwd)/$(basename "$0")"
root="$(cd "$(dirname "$script")/.." && pwd)"
cd "$root"

run_tests() {
    cargo build --package unisono --features pipewire
    UNISONO_PROGRAM="$(cargo metadata --format-version 1 --no-deps \
        | sed 's/.*"target_directory":"\([^"]*\)".*/\1/')/debug/unisono"
    export UNISONO_PROGRAM
    cargo test -p unisono-pipewire -- --ignored --nocapture --test-threads 1 "$@"
}

if [[ "${1:-}" == "--inside-pipewire" ]]; then
    shift
    run_tests "$@"
else
    exec "$root/tools/with-pipewire.sh" "$script" --inside-pipewire "$@"
fi
