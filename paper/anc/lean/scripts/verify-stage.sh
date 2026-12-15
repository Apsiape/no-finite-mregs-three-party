#!/usr/bin/env bash
# Archive only this project's own artifacts. Never mutate .lake/packages.
set -euo pipefail
cd "$(dirname "$0")/.."
name=${1:?stage}
[[ "$name" =~ ^[a-zA-Z0-9_-]+$ ]]
bash scripts/freeze.sh
mkdir -p .lake/old
for item in build audit accept; do
  if [[ -d .lake/$item ]]; then
    mv ".lake/$item" ".lake/old/$(date +%s)-$item"
  fi
done
bash scripts/accept.sh
mkdir -p "evidence/$name"
cp .lake/accept/* "evidence/$name/"
cp scripts/{targets.txt,reference.sha256} "evidence/$name/"
du -sh --exclude=packages .lake
