#!/bin/bash
set -eu
cd "$(dirname "$0")"
: "${LEAN_PATH:?Set LEAN_PATH to the compiled paths from the pinned Mathlib workspace}"
root="$(cd .. && pwd)"
export LEAN_PATH="$PWD:$root:$root/all-diagrams:$root/fast-antichains:$root/transpose:$root/compact-sixteen:$root/compact-eighteen:$root/compact-nineteen:$root/compact-numeric-twenty:$root/compact-twenty-one:$root/compact-twenty-two:$root/compact-twenty-three:$root/compact-twenty-four:$root/compact-twenty-five:$root/compact-twenty-six:$root/compact-twenty-seven:$LEAN_PATH"
while IFS= read -r source; do
  (
    cd "$(dirname "$source")"
    file="$(basename "$source")"
    lean -j1 --trust=0 -DwarningAsError=true -o "${file%.lean}.olean" "$file"
  )
  printf 'strict %s OK\n' "$source"
done < dependency-order.txt
for module in PeriodPrefix Numeric28Chunk00 Numeric28Chunk01 Numeric28Chunk02 Numeric28Chunk03 Numeric28Chunk04 Numeric28Chunk05 Numeric28Chunk06 Numeric28Chunk07 Numeric28Chunk08 Numeric28Chunk09 Numeric28Chunk10 Numeric28Chunk11 Numeric28Chunk12 Numeric28Chunk13 Numeric28Chunk14 Numeric28Chunk15 Numeric28Chunk16 Numeric28Chunk17 Numeric28Chunk18 Numeric28Chunk19 Numeric28Chunk20 Numeric28Chunk21 Numeric28Chunk22 Numeric28Chunk23 Numeric28Chunk24 Numeric28Chunk25 Numeric28Chunk26 Numeric28Chunk27 Numeric28Chunk28 Coverage28Table Coverage28Width01 Coverage28Width02 Coverage28Width03 Coverage28Width04 Coverage28Width05 Coverage28Width06 Coverage28Width07 Coverage28Width08 Coverage28Width09 Coverage28Width10 Coverage28Width11 Coverage28Width12 Coverage28Width13 Coverage28Width14 NumericCompact28HeadCoverage NumericThroughTwentyEightHead; do
  leanchecker "$module"
  printf 'checked %s OK\n' "$module"
done
