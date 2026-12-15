#!/usr/bin/env bash
set -euo pipefail
source scripts/env.sh
f="$1"
shift
guard lake env lean -j1 -M6144 "$@" "$f"
