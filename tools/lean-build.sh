#!/usr/bin/env bash
# This Source Code Form is subject to the terms of the Mozilla Public
# License, v. 2.0. If a copy of the MPL was not distributed with this
# file, You can obtain one at https://mozilla.org/MPL/2.0/.

# Serialized Lake build wrapper with the shared per-project artifact cache.
#
# Lake has no workspace build lock, so concurrent `lake build` invocations in
# the same checkout can corrupt `lean/.lake/build`. This wrapper holds an
# exclusive flock on `lean/.lake/build.lock` so mutating Lake commands run one
# at a time while sharing the content-addressed cache in `$LAKE_CACHE_DIR`.
#
# Usage:
#   tools/lean-build.sh [Target ...]          # runs `lake build [Target ...]`
#   tools/lean-build.sh --lake <subcmd ...>   # runs `lake <subcmd ...>`
set -euo pipefail

if [ -d "$HOME/.elan/bin" ]; then
    export PATH="$HOME/.elan/bin:$PATH"
fi

root="$(cd "$(dirname "$0")/.." && pwd)"
lean_dir="$root/lean"
lock_file="$lean_dir/.lake/build.lock"

export LAKE_ARTIFACT_CACHE="${LAKE_ARTIFACT_CACHE:-true}"
export LAKE_RESTORE_ARTIFACTS="${LAKE_RESTORE_ARTIFACTS:-true}"
export LAKE_CACHE_DIR="${LAKE_CACHE_DIR:-${XDG_CACHE_HOME:-$HOME/.cache}/lake-unisono}"

mkdir -p "$lean_dir/.lake" "$LAKE_CACHE_DIR"

if command -v flock >/dev/null 2>&1; then
    exec 9>>"$lock_file"
    flock -x 9
fi

cd "$lean_dir"
if [ "${1:-}" = "--lake" ]; then
    shift
    lake "$@"
else
    lake build "$@"
fi
