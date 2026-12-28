#!/bin/bash
set -eu
cd "$(dirname "$0")"
: "${LEAN_PATH:?Set LEAN_PATH to the compiled paths from the pinned Mathlib workspace}"
root="$(cd .. && pwd)"
export LEAN_PATH="$PWD:$root:$root/all-diagrams:$root/fast-antichains:$root/transpose:$root/compact-sixteen:$root/compact-eighteen:$root/compact-nineteen:$root/compact-numeric-twenty:$root/compact-twenty-one:$root/compact-twenty-two:$root/compact-twenty-three:$root/compact-twenty-four:$root/compact-twenty-five:$root/compact-twenty-six:$LEAN_PATH"
while IFS= read -r source; do
  (
    cd "$(dirname "$source")"
    file="$(basename "$source")"
    lean -j1 --trust=0 -DwarningAsError=true -o "${file%.lean}.olean" "$file"
  )
  printf 'strict %s OK\n' "$source"
done < dependency-order.txt
for module in PeriodComparison Numeric27Chunk00 Numeric27Chunk01 Numeric27Chunk02 Numeric27Chunk03 Numeric27Chunk04 Numeric27Chunk05 Numeric27Chunk06 Numeric27Chunk07 Numeric27Chunk08 Numeric27Chunk09 Numeric27Chunk10 Numeric27Chunk11 Numeric27Chunk12 Numeric27Chunk13 Numeric27Chunk14 Numeric27Chunk15 Numeric27Chunk16 Numeric27Chunk17 Numeric27Chunk18 Numeric27Chunk19 Numeric27Chunk20 Numeric27Chunk21 Numeric27Chunk22 Numeric27Chunk23 Coverage27Table Coverage27Width01 Coverage27Width02 Coverage27Width03 Coverage27Width04 Coverage27Width05 Coverage27Width06 Coverage27Width07 Coverage27Width08 Coverage27Width09 Coverage27Width10 Coverage27Width11 Coverage27Width12 Coverage27Width13 NumericCompact27HeadCoverage NumericThroughTwentySevenHead; do
  leanchecker "$module"
  printf 'checked %s OK\n' "$module"
done
