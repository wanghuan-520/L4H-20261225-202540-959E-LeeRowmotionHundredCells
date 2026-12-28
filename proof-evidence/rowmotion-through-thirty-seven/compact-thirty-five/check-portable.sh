#!/bin/bash
set -eu
cd "$(dirname "$0")"
: "${LEAN_PATH:?Set LEAN_PATH to the compiled paths from the pinned Mathlib workspace}"
root="$(cd .. && pwd)"
export LEAN_PATH="$PWD:$root:$root/all-diagrams:$root/fast-antichains:$root/transpose:$root/compact-sixteen:$root/compact-eighteen:$root/compact-nineteen:$root/compact-numeric-twenty:$root/compact-twenty-one:$root/compact-twenty-two:$root/compact-twenty-three:$root/compact-twenty-four:$root/compact-twenty-five:$root/compact-twenty-six:$root/compact-twenty-seven:$root/compact-twenty-eight:$root/compact-twenty-nine:$root/compact-thirty:$root/compact-thirty-one:$root/compact-thirty-two:$root/compact-thirty-three:$root/compact-thirty-four:$LEAN_PATH"
while IFS= read -r source; do
  (
    cd "$(dirname "$source")"
    file="$(basename "$source")"
    lean -j1 --trust=0 -DwarningAsError=true -o "${file%.lean}.olean" "$file"
  )
  printf 'strict %s OK\n' "$source"
done < dependency-order.txt
for module in ReturnFeature MemoKey Numeric35Chunk00 Numeric35Chunk01 Numeric35Chunk02 Numeric35Chunk03 Numeric35Chunk04 Numeric35Chunk05 Numeric35Chunk06 Numeric35Chunk07 Numeric35Chunk08 Numeric35Chunk09 Numeric35Chunk10 Numeric35Chunk11 Numeric35Chunk12 Numeric35Chunk13 Numeric35Chunk14 Numeric35Chunk15 Numeric35Chunk16 Numeric35Chunk17 Numeric35Chunk18 Numeric35Chunk19 Numeric35Chunk20 Numeric35Chunk21 Numeric35Chunk22 Numeric35Chunk23 Numeric35Chunk24 Numeric35Chunk25 Numeric35Chunk26 Numeric35Chunk27 Numeric35Chunk28 Numeric35Chunk29 Numeric35Chunk30 Numeric35Chunk31 Numeric35Chunk32 Numeric35Chunk33 Numeric35Chunk34 Numeric35Chunk35 Numeric35Chunk36 Numeric35Chunk37 Numeric35Chunk38 Numeric35Chunk39 Numeric35Chunk40 Numeric35Chunk41 Numeric35Chunk42 Numeric35Chunk43 Numeric35Chunk44 Numeric35Chunk45 Numeric35Chunk46 Numeric35Chunk47 Numeric35Chunk48 Numeric35Chunk49 Numeric35Chunk50 Numeric35Chunk51 Numeric35Chunk52 Numeric35Chunk53 Numeric35Chunk54 Numeric35Chunk55 Numeric35Chunk56 Numeric35Chunk57 Numeric35Chunk58 Coverage35Table HeadBounds Coverage35Heads Coverage35Group00 Coverage35Group01 Coverage35Group02 Coverage35Group03 Coverage35Group04 Coverage35Group05 Coverage35Group06 Coverage35Group07 Coverage35Group08 Coverage35Group09 Coverage35Group10 Coverage35Group11 Coverage35Group12 Coverage35Group13 NumericCompact35HeadCoverage NumericThroughThirtyFiveHead; do
  leanchecker "$module"
  printf 'checked %s OK\n' "$module"
done
