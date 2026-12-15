#!/usr/bin/env bash
# Fetch only the Mathlib cache needed by this project and its dependencies.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
imports=$(awk '/^import Mathlib\./ {print $2}' Levi/*.lean | LC_ALL=C sort -u)
test -n "$imports"
# One Lean module name per word.
lake exe cache get $imports
bash verify.sh
