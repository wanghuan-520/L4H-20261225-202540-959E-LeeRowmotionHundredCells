#!/bin/bash
set -eu
cd "$(dirname "$0")"
: "${LEAN_PATH:?Set LEAN_PATH to the compiled paths from the pinned Mathlib workspace}"
root="$(cd .. && pwd)"
export LEAN_PATH="$PWD:$root:$root/all-diagrams:$root/fast-antichains:$root/transpose:$root/compact-sixteen:$root/compact-eighteen:$root/compact-nineteen:$root/compact-numeric-twenty:$root/compact-twenty-one:$root/compact-twenty-two:$root/compact-twenty-three:$root/compact-twenty-four:$root/compact-twenty-five:$root/compact-twenty-six:$root/compact-twenty-seven:$root/compact-twenty-eight:$root/compact-twenty-nine:$root/compact-thirty:$root/compact-thirty-one:$root/compact-thirty-two:$root/compact-thirty-three:$root/compact-thirty-four:$root/compact-thirty-five:$root/compact-thirty-six:$LEAN_PATH"
while IFS= read -r source; do
  (
    cd "$(dirname "$source")"
    file="$(basename "$source")"
    lean -j1 --trust=0 -DwarningAsError=true -o "${file%.lean}.olean" "$file"
  )
  printf 'strict %s OK\n' "$source"
done < dependency-order.txt
for module in Numeric37Chunk00 Numeric37Chunk01 Numeric37Chunk02 Numeric37Chunk03 Numeric37Chunk04 Numeric37Chunk05 Numeric37Chunk06 Numeric37Chunk07 Numeric37Chunk08 Numeric37Chunk09 Numeric37Chunk10 Numeric37Chunk11 Numeric37Chunk12 Numeric37Chunk13 Numeric37Chunk14 Numeric37Chunk15 Numeric37Chunk16 Numeric37Chunk17 Numeric37Chunk18 Numeric37Chunk19 Numeric37Chunk20 Numeric37Chunk21 Numeric37Chunk22 Numeric37Chunk23 Numeric37Chunk24 Numeric37Chunk25 Numeric37Chunk26 Numeric37Chunk27 Numeric37Chunk28 Numeric37Chunk29 Numeric37Chunk30 Numeric37Chunk31 Numeric37Chunk32 Numeric37Chunk33 Numeric37Chunk34 Numeric37Chunk35 Numeric37Chunk36 Numeric37Chunk37 Numeric37Chunk38 Numeric37Chunk39 Numeric37Chunk40 Numeric37Chunk41 Numeric37Chunk42 Numeric37Chunk43 Numeric37Chunk44 Numeric37Chunk45 Numeric37Chunk46 Numeric37Chunk47 Numeric37Chunk48 Numeric37Chunk49 Numeric37Chunk50 Numeric37Chunk51 Numeric37Chunk52 Numeric37Chunk53 Numeric37Chunk54 Numeric37Chunk55 Numeric37Chunk56 Numeric37Chunk57 Numeric37Chunk58 Numeric37Chunk59 Numeric37Chunk60 Numeric37Chunk61 Numeric37Chunk62 Numeric37Chunk63 Numeric37Chunk64 Numeric37Chunk65 Numeric37Chunk66 Numeric37Chunk67 Numeric37Chunk68 Numeric37Chunk69 Numeric37Chunk70 Numeric37Chunk71 Numeric37Chunk72 Numeric37Chunk73 Numeric37Chunk74 Numeric37Chunk75 Numeric37Chunk76 Numeric37Chunk77 Numeric37Chunk78 Numeric37Chunk79 Numeric37Chunk80 Numeric37Chunk81 Numeric37Chunk82 Numeric37Chunk83 Numeric37Chunk84 Coverage37Table CountCoverage NarrowCount CountCoverage37Probe Coverage37CountGroup00 Coverage37CountGroup01 Coverage37CountGroup02 Coverage37CountGroup03 Coverage37CountGroup04 NumericCompact37CountCoverage NumericThroughThirtySevenCount; do
  leanchecker "$module"
  printf 'checked %s OK\n' "$module"
done
