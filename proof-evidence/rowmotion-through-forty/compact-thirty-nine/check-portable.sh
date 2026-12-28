#!/bin/bash
set -eu
cd "$(dirname "$0")"
: "${LEAN_PATH:?Set LEAN_PATH to the compiled paths from the pinned Mathlib workspace}"
root="$(cd .. && pwd)"
export LEAN_PATH="$PWD:$root:$root/all-diagrams:$root/fast-antichains:$root/transpose:$root/compact-sixteen:$root/compact-eighteen:$root/compact-nineteen:$root/compact-numeric-twenty:$root/compact-twenty-one:$root/compact-twenty-two:$root/compact-twenty-three:$root/compact-twenty-four:$root/compact-twenty-five:$root/compact-twenty-six:$root/compact-twenty-seven:$root/compact-twenty-eight:$root/compact-twenty-nine:$root/compact-thirty:$root/compact-thirty-one:$root/compact-thirty-two:$root/compact-thirty-three:$root/compact-thirty-four:$root/compact-thirty-five:$root/compact-thirty-six:$root/compact-thirty-seven:$root/compact-thirty-eight:$LEAN_PATH"
while IFS= read -r source; do
  (
    cd "$(dirname "$source")"
    file="$(basename "$source")"
    lean -j1 --trust=0 -DwarningAsError=true -o "${file%.lean}.olean" "$file"
  )
  printf 'strict %s OK\n' "$source"
done < dependency-order.txt
for module in Numeric39Chunk00 Numeric39Chunk01 Numeric39Chunk02 Numeric39Chunk03 Numeric39Chunk04 Numeric39Chunk05 Numeric39Chunk06 Numeric39Chunk07 Numeric39Chunk08 Numeric39Chunk09 Numeric39Chunk10 Numeric39Chunk11 Numeric39Chunk12 Numeric39Chunk13 Numeric39Chunk14 Numeric39Chunk15 Numeric39Chunk16 Numeric39Chunk17 Numeric39Chunk18 Numeric39Chunk19 Numeric39Chunk20 Numeric39Chunk21 Numeric39Chunk22 Numeric39Chunk23 Numeric39Chunk24 Numeric39Chunk25 Area39OrbitCounts Area39Chunk26OrbitWitness Numeric39Chunk26 Numeric39Chunk27 Numeric39Chunk28 Numeric39Chunk29 Numeric39Chunk30 Numeric39Chunk31 Numeric39Chunk32 Numeric39Chunk33 Numeric39Chunk34 Numeric39Chunk35 Numeric39Chunk36 Numeric39Chunk37 Numeric39Chunk38 Numeric39Chunk39 Numeric39Chunk40 Coverage39Table Coverage39DomainCount Coverage39CountGroup00 Coverage39CountGroup01 Coverage39CountGroup02 Coverage39CountGroup03 Coverage39CountGroup04 Coverage39CountGroup05 Coverage39CountGroup06 NumericCompact39CountCoverage NumericThroughThirtyNineCount; do
  leanchecker "$module"
  printf 'checked %s OK\n' "$module"
done
