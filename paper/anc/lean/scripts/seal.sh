#!/usr/bin/env bash
set -euo pipefail
find . -path ./.lake -prune -o -type f ! -name SHA256SUMS -print0 | LC_ALL=C sort -z | xargs -0 sha256sum > SHA256SUMS
sha256sum -c SHA256SUMS --quiet
