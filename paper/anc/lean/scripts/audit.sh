#!/usr/bin/env bash
# Compare statements and replay the same solution export with two independent kernels.
set -euo pipefail
cd "$(dirname "$0")/.."
source scripts/env.sh
export AUDIT_BWRAP=$(command -v bwrap)
ROOT=$(pwd -P)
OUT=.lake/audit
mkdir -p "$OUT"
export LEAN_NUM_THREADS=1
TC=$(lean --print-prefix)
LP=$(lake env printenv LEAN_PATH)
readarray -t targets < scripts/targets.txt
builtins=(Quot Quot.mk Quot.lift Quot.ind propext Quot.sound Classical.choice Nat.add Nat.sub Nat.mul
  Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight
  String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam)

python -I -B scripts/gen_challenge.py --check
guard lake env lean -j1 -M6144 Audit.lean > "$OUT/axioms.log"
python -I -B scripts/check_axioms.py scripts/targets.txt "$OUT/axioms.log"
printf '%s\n' 'AXIOMS PASS'
guard lake build Challenge > "$OUT/challenge-build.log" 2>&1
tail -n 1 "$OUT/challenge-build.log"

export_module() {
  local module=$1 output=$2
  if [ -n "${AUDIT_BWRAP:-}" ]; then
    "$AUDIT_BWRAP" --ro-bind / / --tmpfs /root --tmpfs /tmp --dir /tmp/home \
      --dev /dev --proc /proc --clearenv --tmpfs /run --tmpfs /var \
      --setenv PATH "$TC/bin:/usr/bin:/bin" --setenv LEAN_ABORT_ON_PANIC 1 --setenv LEAN_PATH "$LP" \
      --setenv HOME /tmp/home --setenv LEAN_NUM_THREADS 1 --unshare-all --die-with-parent --new-session \
      --chdir "$ROOT" -- "$TC/bin/leanexport" "$module" -- "${targets[@]}" "${builtins[@]}" \
      > "$output" 2> "$output.err"
  else
    LEAN_PATH="$LP" "$TC/bin/leanexport" "$module" -- "${targets[@]}" "${builtins[@]}" \
      > "$output" 2> "$output.err"
  fi
  test -s "$output"
  sha256sum "$output"
}
gate challenge-export
export_module Challenge "$OUT/Challenge.ndjson"
gate solution-export
export_module Solution "$OUT/Solution.ndjson"
python -I -B scripts/compare_exports.py "$OUT/Challenge.ndjson" "$OUT/Solution.ndjson" scripts/targets.txt

gate leanchecker
"$TC/bin/leanchecker" --from-export "$OUT/Solution.ndjson" > "$OUT/leanchecker.log" 2>&1
cat "$OUT/leanchecker.log"
printf "%s\n" "leanchecker exit 0"
cat > "$OUT/nanoda.json" <<EOF
{
  "use_stdin": false,
  "export_file_path": "$ROOT/$OUT/Solution.ndjson",
  "num_threads": 1,
  "nat_extension": true,
  "string_extension": true,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true
}
EOF
gate nanoda
"$TC/bin/nanoda_bin" "$OUT/nanoda.json" > "$OUT/nanoda.log" 2>&1
cat "$OUT/nanoda.log"
printf "%s\n" "nanoda_bin exit 0"
printf '%s\n' 'AUDIT PASS'

