#!/usr/bin/env bash
# Run from the isolated Mregs checkout, with the pinned prebuilt packages.
set -euo pipefail
cd "$(dirname "$0")/.."
source scripts/env.sh
test ! -e .lake/build || { echo "Clean check requires a fresh project build directory"; exit 1; }
test -d .lake/packages/mathlib/.lake/build
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
test "$LEAN_NUM_THREADS" = 1
test -x .lake/bin/bwrap
out=.lake/accept
mkdir -p "$out"
export GATE_LOG="$PWD/$out/memory.log"
: > "$GATE_LOG"
: > "$out/stages.log"
stamp() {
  printf '%s  %s\n' "$(date -Is)" "$*" | tee -a "$out/stages.log"
}
stage() {
  local label=$1 t=$SECONDS
  shift
  stamp "BEGIN $label"
  "$@" > "$out/$label.log" 2>&1 || {
    stamp "FAIL $label"
    tail -c 2000 "$out/$label.log"
    return 1
  }
  stamp "PASS $label $((SECONDS-t))s"
}
stamp "Project build directory absent. Prebuilt dependencies read-only during builds."
{
  lean --version
  lake --version
  git -C .lake/packages/mathlib rev-parse HEAD
  printf 'LEAN_NUM_THREADS=%s\n' "$LEAN_NUM_THREADS"
  grep moreLeanArgs lakefile.lean
  sha256sum "$(command -v bwrap)" "$(command -v lake)" "$(command -v lean)" \
    "$(command -v leanexport)" "$(command -v leanchecker)" "$(command -v nanoda_bin)"
} > "$out/toolchain.log"
stage reference sha256sum -c scripts/reference.sha256
stage generate python -I -B scripts/gen_challenge.py --check
if grep -Enw 'sorry|sorryAx|admit|axiom|native_decide|ofReduceBool|unsafe' *.lean Mregs/*.lean; then
  exit 1
fi
stamp "Lean source scan passed"
stage build guard lake build
stage challenge guard lake build Challenge
stage comparator judge
grep -q 'Your solution is okay!' "$out/comparator.log"
stage audit isolated bash scripts/audit.sh
grep -q '^AUDIT PASS$' "$out/audit.log"
cp .lake/audit/{axioms.log,leanchecker.log,nanoda.json,nanoda.log} "$out/"
stage unchanged sha256sum -c scripts/reference.sha256
stamp "ACCEPTED"
