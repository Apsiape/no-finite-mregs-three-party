#!/usr/bin/env bash
set -euo pipefail
source scripts/env.sh
python -I -B scripts/gen_challenge.py
sha256sum *.lean lean-toolchain lake-manifest.json comparator.json Mregs/*.lean scripts/*.{py,sh,txt} > scripts/reference.sha256
