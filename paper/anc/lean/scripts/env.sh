set -eu
TC_DIR="${ELAN_HOME:-$HOME/.elan}/toolchains/leanprover--lean4---v4.35.0"
if [[ -x "$PWD/.lake/sdk/bin/lean" ]]; then TC_DIR="$PWD/.lake/sdk"; fi
export PATH="$PWD/.lake/bin:$TC_DIR/bin:/usr/local/bin:/usr/bin:/bin"
export HOME="$PWD/.lake/home" TMPDIR="$PWD/.lake/tmp" LEAN_NUM_THREADS=1
export GIT_OPTIONAL_LOCKS=0
gate() {
  local mem
  while :; do
    mem=$(free -g)
    printf '%s %s\n%s\n' "$(date -Is)" "$1" "$mem" >> "${GATE_LOG:-.lake/memory.log}"
    if awk '/^Mem:/ {ok=($7 >= 8)} END{exit !ok}' <<<"$mem" && ! pgrep -x "lake|lean|leanchecker|leanexport|nanoda_bin|comparator" >/dev/null; then break; fi
    sleep 5
  done
}
guard() {
  gate "$*"
  bwrap --ro-bind / / --bind "$PWD" "$PWD" --ro-bind "$PWD/.lake/packages" "$PWD/.lake/packages" --dev /dev --proc /proc -- "$@"
}
judge() {
  gate comparator
  bwrap --ro-bind / / --bind "$PWD" "$PWD" --ro-bind "$PWD/.lake/packages" "$PWD/.lake/packages" \
    --ro-bind "$(lean --print-prefix)" "$PWD/.lake/sdk" --dev /dev --proc /proc --tmpfs /tmp \
    --setenv PATH "$PWD/.lake/bin:$PWD/.lake/sdk/bin:/usr/bin:/bin" \
    -- lake comparator --config comparator.json
}
isolated() {
  gate "$*"
  bwrap --ro-bind / / --bind "$PWD" "$PWD" --ro-bind "$PWD/.lake/packages" "$PWD/.lake/packages" \
    --ro-bind "$(lean --print-prefix)" "$PWD/.lake/sdk" --dev /dev --proc /proc --tmpfs /tmp \
    --setenv PATH "$PWD/.lake/bin:$PWD/.lake/sdk/bin:/usr/bin:/bin" -- "$@"
}
