#!/bin/bash
set -eu
cd "$(dirname "$0")"
: "${LEAN_PATH:?Set LEAN_PATH to the pinned Mathlib and dependency build directories}"
root="$(cd .. && pwd)"
export LEAN_PATH="$PWD:$root:$root/all-diagrams:$root/fast-antichains:$root/transpose:$LEAN_PATH"
while IFS= read -r source; do
  (
    cd "$(dirname "$source")"
    file="$(basename "$source")"
    lean --trust=0 -DwarningAsError=true -o "${file%.lean}.olean" "$file"
  )
  printf 'strict %s OK\n' "$source"
done < dependency-order.txt
for module in CompactRows Compact15 Compact16 ThroughSixteen; do
  leanchecker "$module"
  printf 'checked %s OK\n' "$module"
done
