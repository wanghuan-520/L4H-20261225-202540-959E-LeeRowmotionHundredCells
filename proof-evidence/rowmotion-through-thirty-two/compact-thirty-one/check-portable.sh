#!/bin/bash
set -eu
cd "$(dirname "$0")"
: "${LEAN_PATH:?Set LEAN_PATH to the compiled paths from the pinned Mathlib workspace}"
root="$(cd .. && pwd)"
export LEAN_PATH="$PWD:$root:$root/all-diagrams:$root/fast-antichains:$root/transpose:$root/compact-sixteen:$root/compact-eighteen:$root/compact-nineteen:$root/compact-numeric-twenty:$root/compact-twenty-one:$root/compact-twenty-two:$root/compact-twenty-three:$root/compact-twenty-four:$root/compact-twenty-five:$root/compact-twenty-six:$root/compact-twenty-seven:$root/compact-twenty-eight:$root/compact-twenty-nine:$root/compact-thirty:$LEAN_PATH"
while IFS= read -r source; do
  (
    cd "$(dirname "$source")"
    file="$(basename "$source")"
    lean -j1 --trust=0 -DwarningAsError=true -o "${file%.lean}.olean" "$file"
  )
  printf 'strict %s OK\n' "$source"
done < dependency-order.txt
for module in KernelMerge Numeric31Chunk00 Numeric31Chunk01 Numeric31Chunk02 Numeric31Chunk03 Numeric31Chunk04 Numeric31Chunk05 Numeric31Chunk06 Numeric31Chunk07 Numeric31Chunk08 Numeric31Chunk09 Numeric31Chunk10 Numeric31Chunk11 Numeric31Chunk12 Numeric31Chunk13 Numeric31Chunk14 Numeric31Chunk15 Numeric31Chunk16 Numeric31Chunk17 Numeric31Chunk18 Numeric31Chunk19 Numeric31Chunk20 Numeric31Chunk21 Numeric31Chunk22 Numeric31Chunk23 Numeric31Chunk24 Numeric31Chunk25 Numeric31Chunk26 Coverage31Table Coverage31Width01 Coverage31Width02 Coverage31Width03 Coverage31Width04 Coverage31Width05 Coverage31Width06 Coverage31Width07 Coverage31Width08 Coverage31Width09 Coverage31Width10 Coverage31Width11 Coverage31Width12 Coverage31Width13 Coverage31Width14 Coverage31Width15 Coverage31Width16 NumericCompact31HeadCoverage NumericThroughThirtyOneHead; do
  leanchecker "$module"
  printf 'checked %s OK\n' "$module"
done
