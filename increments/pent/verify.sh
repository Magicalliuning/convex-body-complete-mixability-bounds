#!/usr/bin/env bash
# Run inside the Lean and Mathlib environment described in README.md.
set -euo pipefail
cd "$(dirname "$0")"
out=$(mktemp -d "$PWD/replay.XXXXXXXX")
export LEAN_PATH="$out:${LEAN_PATH:?run through lake env}"
lean --version
list="${1:-modules}"
while read -r mod; do
  file="$mod.lean"
  if [ -f "lib/$file" ]; then file="lib/$file"; fi
  echo "$file"
  lean -j1 -t0 -M8192 -o "$out/$mod.olean" "$file"
done < "$list"
