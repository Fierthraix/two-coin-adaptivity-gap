#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root=${POOL_ROOT:?Set POOL_ROOT to the prepared Lean Pool dependency root}
test "$(git -C "$root/pool" rev-parse HEAD)" = fe4ae180880786344abaeff253be34ce33a7915b
export ELAN_HOME="$root/elan"
export LC_ALL=C.UTF-8
export LEAN_NUM_THREADS=2
build=${SHARP_BUILD:-$PWD/build}
export LEAN_PATH="$build:$(cat "$root/leanpath")"
mkdir -p "$build"
exec timeout 150s "$root/elan/toolchains/leanprover--lean4---v4.36.0/bin/lean" -j2 -DwarningAsError=true "$@"
