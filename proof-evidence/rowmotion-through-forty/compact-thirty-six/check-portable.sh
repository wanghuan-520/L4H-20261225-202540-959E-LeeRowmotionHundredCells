#!/bin/bash
set -eu
cd "$(dirname "$0")"
: "${LEAN_PATH:?Set LEAN_PATH to the compiled paths from the pinned Mathlib workspace}"
root="$(cd .. && pwd)"
export LEAN_PATH="$PWD:$root:$root/all-diagrams:$root/fast-antichains:$root/transpose:$root/compact-sixteen:$root/compact-eighteen:$root/compact-nineteen:$root/compact-numeric-twenty:$root/compact-twenty-one:$root/compact-twenty-two:$root/compact-twenty-three:$root/compact-twenty-four:$root/compact-twenty-five:$root/compact-twenty-six:$root/compact-twenty-seven:$root/compact-twenty-eight:$root/compact-twenty-nine:$root/compact-thirty:$root/compact-thirty-one:$root/compact-thirty-two:$root/compact-thirty-three:$root/compact-thirty-four:$root/compact-thirty-five:$LEAN_PATH"
while IFS= read -r source; do
  (
    cd "$(dirname "$source")"
    file="$(basename "$source")"
    lean -j1 --trust=0 -DwarningAsError=true -o "${file%.lean}.olean" "$file"
  )
  printf 'strict %s OK\n' "$source"
done < dependency-order.txt
for module in SingletonReturnCount QuickStep RowCornerStep CornerPeriodComparison ListCornerStep ListCornerPeriodComparison Numeric36Chunk00 Numeric36Chunk01 Numeric36Chunk02 Numeric36Chunk03 Numeric36Chunk04 Numeric36Chunk05 Numeric36Chunk06 Numeric36Chunk07 Numeric36Chunk08 Numeric36Chunk09 Numeric36Chunk10 Numeric36Chunk11 Numeric36Chunk12 Numeric36Chunk13 Numeric36Chunk14 Numeric36Chunk15 Numeric36Chunk16 Numeric36Chunk17 Numeric36Chunk18 Numeric36Chunk19 Numeric36Chunk20 Numeric36Chunk21 Numeric36Chunk22 Numeric36Chunk23 Numeric36Chunk24 Numeric36Chunk25 Numeric36Chunk26 Numeric36Chunk27 Numeric36Chunk28 Numeric36Chunk29 Numeric36Chunk30 Numeric36Chunk31 Numeric36Chunk32 Numeric36Chunk33 Numeric36Chunk34 Numeric36Chunk35 Numeric36Chunk36 Numeric36Chunk37 Numeric36Chunk38 Numeric36Chunk39 Numeric36Chunk40 Numeric36Chunk41 Numeric36Chunk42 Numeric36Chunk43 Numeric36Chunk44 Numeric36Chunk45 Numeric36Chunk46 Numeric36Chunk47 Numeric36Chunk48 Numeric36Chunk49 Numeric36Chunk50 Numeric36Chunk51 Numeric36Chunk52 Numeric36Chunk53 Numeric36Chunk54 Numeric36Chunk55 Numeric36Chunk56 Numeric36Chunk57 Numeric36Chunk58 Numeric36Chunk59 Numeric36Chunk60 Numeric36Chunk61 Numeric36Chunk62 Numeric36Chunk63 Numeric36Chunk64 Numeric36Chunk65 Numeric36Chunk66 Numeric36Chunk67 Numeric36Chunk68 Numeric36Chunk69 Numeric36Chunk70 Coverage36Table Coverage36Heads Coverage36Group00 Coverage36Group01 Coverage36Group02 Coverage36Group03 Coverage36Group04 Coverage36Group05 Coverage36Group06 Coverage36Group07 Coverage36Group08 Coverage36Group09 Coverage36Group10 Coverage36Group11 Coverage36Group12 Coverage36Group13 Coverage36Group14 Coverage36Group15 Coverage36Group16 NumericCompact36HeadCoverage NumericThroughThirtySixHead; do
  leanchecker "$module"
  printf 'checked %s OK\n' "$module"
done
