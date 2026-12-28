#!/bin/bash
set -eu
cd "$(dirname "$0")"
: "${LEAN_PATH:?Set LEAN_PATH to the compiled paths from the pinned Mathlib workspace}"
root="$(cd .. && pwd)"
export LEAN_PATH="$PWD:$root:$root/all-diagrams:$root/fast-antichains:$root/transpose:$root/compact-sixteen:$root/compact-eighteen:$root/compact-nineteen:$root/compact-numeric-twenty:$root/compact-twenty-one:$root/compact-twenty-two:$root/compact-twenty-three:$root/compact-twenty-four:$root/compact-twenty-five:$root/compact-twenty-six:$root/compact-twenty-seven:$root/compact-twenty-eight:$root/compact-twenty-nine:$root/compact-thirty:$root/compact-thirty-one:$root/compact-thirty-two:$LEAN_PATH"
while IFS= read -r source; do
  (
    cd "$(dirname "$source")"
    file="$(basename "$source")"
    lean -j1 --trust=0 -DwarningAsError=true -o "${file%.lean}.olean" "$file"
  )
  printf 'strict %s OK\n' "$source"
done < dependency-order.txt
for module in Numeric33Chunk00 Numeric33Chunk01 Numeric33Chunk02 Numeric33Chunk03 Numeric33Chunk04 Numeric33Chunk05 Numeric33Chunk06 Numeric33Chunk07 Numeric33Chunk08 Numeric33Chunk09 Numeric33Chunk10 Numeric33Chunk11 Numeric33Chunk12 Numeric33Chunk13 Numeric33Chunk14 Numeric33Chunk15 Numeric33Chunk16 Numeric33Chunk17 Numeric33Chunk18 Numeric33Chunk19 Numeric33Chunk20 Numeric33Chunk21 Numeric33Chunk22 Numeric33Chunk23 Numeric33Chunk24 Numeric33Chunk25 Numeric33Chunk26 Numeric33Chunk27 Numeric33Chunk28 Numeric33Chunk29 Numeric33Chunk30 Numeric33Chunk31 Numeric33Chunk32 Numeric33Chunk33 Numeric33Chunk34 Numeric33Chunk35 Numeric33Chunk36 Numeric33Chunk37 Numeric33Chunk38 Numeric33Chunk39 Coverage33Table Coverage33Group00 Coverage33Group01 Coverage33FastKey Coverage33Group02 Coverage33Group03 Coverage33Group04 Coverage33Group05 Coverage33Group06 Coverage33Group07 Coverage33Group08 NumericCompact33HeadCoverage NumericThroughThirtyThreeHead; do
  leanchecker "$module"
  printf 'checked %s OK\n' "$module"
done
