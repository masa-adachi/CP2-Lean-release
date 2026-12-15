#!/usr/bin/env bash
# Standard checks require Lean and Lake. Optional --api also needs Python 3.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
lake_args=()
if [[ -n "${LEAN_PACKAGE_OVERRIDES:-}" ]]; then
  lake_args+=("--packages=$LEAN_PACKAGE_OVERRIDES")
fi
run_lean() { lake "${lake_args[@]}" env lean "$@"; }

check_api=false
replay=false
for flag in "$@"; do
  case "$flag" in
    --api) check_api=true ;;
    --replay) replay=true ;;
    *) echo "Usage: bash verify.sh [--api] [--replay]" >&2; exit 2 ;;
  esac
done

# Write a report only after the corresponding check has succeeded.
mkdir -p reports
work=$(mktemp -d reports/check.XXXXXXXX)
trap 'rm -rf "$work"' EXIT
report() {
  local name=$1
  shift
  "$@" >"$work/$name.txt" 2>&1 || { cat "$work/$name.txt" >&2; return 1; }
  mv "$work/$name.txt" "reports/$name.txt"
}
api_snapshot() {
  # Keep diagnostics if Lean fails. The full snapshot is large and temporary.
  LEAN_API_PRETTY=0 run_lean ApiSnapshot.lean >"$work/api.tsv" ||
    { tail -c 2000 "$work/api.tsv" >&2; return 1; }
  python3 scripts/check_api.py <"$work/api.tsv"
}

lean --version
# Audit.lean checks the transitive source coverage of the root import.
forbidden='(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide|unsafe|sorryAx|ofReduceBool)([^[:alnum:]_]|$)'
if grep -nE "$forbidden" Levi.lean CP2Examples.lean RealPlaqueExample.lean ||
   grep -rnE --include='*.lean' "$forbidden" Levi; then
  echo "Review the highlighted declarations before releasing." >&2
  exit 1
fi
lake "${lake_args[@]}" build
run_lean Audit.lean
report Signatures run_lean Inspect.lean
report Examples run_lean CP2Examples.lean
report RealPlaqueExample run_lean RealPlaqueExample.lean
report ProofRoute run_lean ProofRoute.lean
echo "OK: build, theorem dependencies, signature inspection, examples, proof routes"
if "$check_api"; then
  report API api_snapshot
  head -n 2 reports/API.txt
fi
if "$replay"; then
  report Replay run_lean --run Replay.lean
  tail -n 3 reports/Replay.txt
fi
