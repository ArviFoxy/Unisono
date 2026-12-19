#!/usr/bin/env bash
# This Source Code Form is subject to the terms of the Mozilla Public
# License, v. 2.0. If a copy of the MPL was not distributed with this
# file, You can obtain one at https://mozilla.org/MPL/2.0/.

# Parallel read-only Lean file checker and runner.
#
# Runs `lake env lean` without emitting `.olean`/`.ilean`/`.c` outputs so
# multiple agents can typecheck different Lean files concurrently in the same
# checkout. Holds a shared flock on `lean/.lake/build.lock` so readers run in
# parallel with each other while waiting cleanly if `tools/lean-build.sh` is
# updating `.lake/build`.
#
# Usage:
#   tools/lean-check.sh <file.lean> [lean-flags ...]
#   tools/lean-check.sh --run <file.lean> [program-args ...]
set -euo pipefail

if [ "$#" -lt 1 ]; then
    echo "usage: $0 [--run] <file.lean> [args ...]" >&2
    exit 2
fi

if [ -d "$HOME/.elan/bin" ]; then
    export PATH="$HOME/.elan/bin:$PATH"
fi

root="$(cd "$(dirname "$0")/.." && pwd)"
lean_dir="$root/lean"
lock_file="$lean_dir/.lake/build.lock"

export LAKE_ARTIFACT_CACHE="${LAKE_ARTIFACT_CACHE:-true}"
export LAKE_RESTORE_ARTIFACTS="${LAKE_RESTORE_ARTIFACTS:-true}"
export LAKE_CACHE_DIR="${LAKE_CACHE_DIR:-${XDG_CACHE_HOME:-$HOME/.cache}/lake-unisono}"

run_mode=false
if [ "$1" = "--run" ]; then
    run_mode=true
    shift
    if [ "$#" -lt 1 ]; then
        echo "usage: $0 --run <file.lean> [program-args ...]" >&2
        exit 2
    fi
fi

target="$1"
shift

if [ "$run_mode" = false ]; then
    # Reject flags that would write build artifacts during a read-only check.
    for arg in "$@"; do
        case "$arg" in
            -o|-i|-c|-b|--olean=*|--ilean=*|--c=*|--bc=*|--o=*|--i=*)
                echo "tools/lean-check.sh is read-only; use tools/lean-build.sh to emit artifacts ($arg)" >&2
                exit 2
                ;;
        esac
    done
fi

# Resolve the target file relative to `lean/`.
if [ -f "$target" ]; then
    abs_target="$(realpath "$target")"
    rel_target="$(realpath --relative-to="$lean_dir" "$abs_target")"
elif [ -f "$lean_dir/$target" ]; then
    rel_target="$target"
elif [ -f "$root/$target" ]; then
    rel_target="$(realpath --relative-to="$lean_dir" "$root/$target")"
else
    echo "tools/lean-check.sh: file not found: $target" >&2
    exit 2
fi

# Match `lean/lakefile.toml` library options.
lib_opts=()
case "$rel_target" in
    Unisono/*|Unisono.lean)
        lib_opts=(-DautoImplicit=false -DwarningAsError=true)
        ;;
    UnisonoCore/*|UnisonoCore.lean)
        lib_opts=(-DautoImplicit=false)
        ;;
esac

mkdir -p "$lean_dir/.lake" "$LAKE_CACHE_DIR"

if command -v flock >/dev/null 2>&1; then
    exec 9>>"$lock_file"
    flock -s 9
fi

cd "$lean_dir"
if [ "$run_mode" = true ]; then
    lake env lean "${lib_opts[@]}" --run "$rel_target" "$@"
else
    lake env lean "${lib_opts[@]}" "$@" "$rel_target"
fi
