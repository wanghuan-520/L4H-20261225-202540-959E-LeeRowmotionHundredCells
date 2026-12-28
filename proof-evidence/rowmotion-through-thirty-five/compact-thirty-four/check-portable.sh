#!/bin/bash
set -eu
cd "$(dirname "$0")"
: "${LEAN_PATH:?Set LEAN_PATH to the compiled paths from the pinned Mathlib workspace}"
root="$(cd .. && pwd)"
export LEAN_PATH="$PWD:$root:$root/all-diagrams:$root/fast-antichains:$root/transpose:$root/compact-sixteen:$root/compact-eighteen:$root/compact-nineteen:$root/compact-numeric-twenty:$root/compact-twenty-one:$root/compact-twenty-two:$root/compact-twenty-three:$root/compact-twenty-four:$root/compact-twenty-five:$root/compact-twenty-six:$root/compact-twenty-seven:$root/compact-twenty-eight:$root/compact-twenty-nine:$root/compact-thirty:$root/compact-thirty-one:$root/compact-thirty-two:$root/compact-thirty-three:$LEAN_PATH"
while IFS= read -r source; do
  (
    cd "$(dirname "$source")"
    file="$(basename "$source")"
    lean -j1 --trust=0 -DwarningAsError=true -o "${file%.lean}.olean" "$file"
  )
  printf 'strict %s OK\n' "$source"
done < dependency-order.txt
for module in Numeric34Chunk00 Numeric34Chunk01 Numeric34Chunk02 Numeric34Chunk03 Numeric34Chunk04 Numeric34Chunk05 Numeric34Chunk06 Numeric34Chunk07 Numeric34Chunk08 Numeric34Chunk09 Numeric34Chunk10 Numeric34Chunk11 Numeric34Chunk12 Numeric34Chunk13 Numeric34Chunk14 Numeric34Chunk15 Numeric34Chunk16 Numeric34Chunk17 Numeric34Chunk18 Numeric34Chunk19 Numeric34Chunk20 Numeric34Chunk21 Numeric34Chunk22 Numeric34Chunk23 Numeric34Chunk24 Numeric34Chunk25 Numeric34Chunk26 Numeric34Chunk27 Numeric34Chunk28 Numeric34Chunk29 Numeric34Chunk30 Numeric34Chunk31 Numeric34Chunk32 Numeric34Chunk33 Numeric34Chunk34 Numeric34Chunk35 Numeric34Chunk36 Numeric34Chunk37 Numeric34Chunk38 Numeric34Chunk39 Numeric34Chunk40 Numeric34Chunk41 Numeric34Chunk42 Numeric34Chunk43 Numeric34Chunk44 Numeric34Chunk45 Numeric34Chunk46 Numeric34Chunk47 Numeric34Chunk48 Coverage34Table Coverage34Group00 Coverage34Group01 FastHeadRows Coverage34Heads Coverage34Group02 Coverage34Group03 Coverage34Group04 Coverage34Group05 Coverage34Group06 Coverage34Group07 Coverage34Group08 Coverage34Group09 Coverage34Group10 NumericCompact34HeadCoverage NumericThroughThirtyFourHead; do
  leanchecker "$module"
  printf 'checked %s OK\n' "$module"
done
