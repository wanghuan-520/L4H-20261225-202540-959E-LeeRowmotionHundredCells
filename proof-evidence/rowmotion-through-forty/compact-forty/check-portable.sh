#!/bin/bash
set -eu
cd "$(dirname "$0")"
: "${LEAN_PATH:?Set LEAN_PATH to the compiled paths from the pinned Mathlib workspace}"
root="$(cd .. && pwd)"
export LEAN_PATH="$PWD:$root:$root/all-diagrams:$root/fast-antichains:$root/transpose:$root/compact-sixteen:$root/compact-eighteen:$root/compact-nineteen:$root/compact-numeric-twenty:$root/compact-twenty-one:$root/compact-twenty-two:$root/compact-twenty-three:$root/compact-twenty-four:$root/compact-twenty-five:$root/compact-twenty-six:$root/compact-twenty-seven:$root/compact-twenty-eight:$root/compact-twenty-nine:$root/compact-thirty:$root/compact-thirty-one:$root/compact-thirty-two:$root/compact-thirty-three:$root/compact-thirty-four:$root/compact-thirty-five:$root/compact-thirty-six:$root/compact-thirty-seven:$root/compact-thirty-eight:$root/compact-thirty-nine:$LEAN_PATH"
while IFS= read -r source; do
  (
    cd "$(dirname "$source")"
    file="$(basename "$source")"
    lean -j1 --trust=0 -DwarningAsError=true -o "${file%.lean}.olean" "$file"
  )
  printf 'strict %s OK\n' "$source"
done < dependency-order.txt
for module in SweepMemoKey OrbitSegmentCoverage Area40Witness353Left Area40Witness353Right Area40Witness7895Left Area40Witness7895Right Area40Witness9640Left Area40Witness9640Right Numeric40Chunk00 Numeric40Chunk01 Numeric40Chunk02 Numeric40Chunk03 Numeric40Chunk04 Numeric40Chunk05 Numeric40Chunk06 Numeric40Chunk07 Numeric40Chunk08 Numeric40Chunk09 Numeric40Chunk10 Numeric40Chunk11 Numeric40Chunk12 Numeric40Chunk13 Numeric40Chunk14 Numeric40Chunk15 Numeric40Chunk16 Numeric40Chunk17 Numeric40Chunk18 Numeric40Chunk19 Numeric40Chunk20 Numeric40Chunk21 Numeric40Chunk22 Numeric40Chunk23 Numeric40Chunk24 Numeric40Chunk25 Numeric40Chunk26 Numeric40Chunk27 Numeric40Chunk28 Numeric40Chunk29 Numeric40Chunk30 Numeric40Chunk31 Numeric40Chunk32 Numeric40Chunk33 Numeric40Chunk34 Numeric40Chunk35 Numeric40Chunk36 Numeric40Chunk37 Numeric40Chunk38 Numeric40Chunk39 Numeric40Chunk40 Numeric40Chunk41 Numeric40Chunk42 Numeric40Chunk43 Numeric40Chunk44 Numeric40Chunk45 Numeric40Chunk46 Numeric40Chunk47 Numeric40Chunk48 Coverage40Table Coverage40DomainCount Coverage40CountGroup00 Coverage40CountGroup01 Coverage40CountGroup02 Coverage40CountGroup03 Coverage40CountGroup04 Coverage40CountGroup05 Coverage40CountGroup06 Coverage40CountGroup07 Coverage40CountGroup08 NumericCompact40CountCoverage NumericThroughFortyCount; do
  leanchecker "$module"
  printf 'checked %s OK\n' "$module"
done
