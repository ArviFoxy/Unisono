#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only

# Runs the ignored tests of crates/unisono-alsa against PipeWire's ALSA device
# inside a private PipeWire instance (started by tools/with-pipewire.sh).
set -euo pipefail

script="$(cd "$(dirname "$0")" && pwd)/$(basename "$0")"
root="$(cd "$(dirname "$script")/.." && pwd)"
cd "$root"

if [[ "${1:-}" == "--inside-pipewire" ]]; then
    shift
    # A capture of the device named after the sink records what the sink plays.
    export PIPEWIRE_ALSA='{ stream.capture.sink = true }'
    cargo test -p unisono-alsa -- --ignored --nocapture --test-threads 1 "$@"
else
    exec "$root/tools/with-pipewire.sh" "$script" --inside-pipewire "$@"
fi
