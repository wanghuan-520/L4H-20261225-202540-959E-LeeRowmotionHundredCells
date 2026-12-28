#!/bin/bash
set -eu
cd "$(dirname "$0")"
: "${LEAN_PATH:?Set LEAN_PATH to the compiled paths from the pinned Mathlib workspace}"
root="$(cd .. && pwd)"
export LEAN_PATH="$PWD:$root:$root/all-diagrams:$root/fast-antichains:$root/transpose:$root/compact-sixteen:$root/compact-eighteen:$root/compact-nineteen:$root/compact-numeric-twenty:$root/compact-twenty-one:$root/compact-twenty-two:$root/compact-twenty-three:$root/compact-twenty-four:$root/compact-twenty-five:$root/compact-twenty-six:$root/compact-twenty-seven:$root/compact-twenty-eight:$root/compact-twenty-nine:$root/compact-thirty:$root/compact-thirty-one:$root/compact-thirty-two:$root/compact-thirty-three:$root/compact-thirty-four:$root/compact-thirty-five:$root/compact-thirty-six:$root/compact-thirty-seven:$LEAN_PATH"
while IFS= read -r source; do
  (
    cd "$(dirname "$source")"
    file="$(basename "$source")"
    lean -j1 --trust=0 -DwarningAsError=true -o "${file%.lean}.olean" "$file"
  )
  printf 'strict %s OK\n' "$source"
done < dependency-order.txt
for module in ReturnPrefix ListCornerEmptyFeature ListCornerSingleton Area38Feature Numeric38Chunk00 Numeric38Chunk01 Numeric38Chunk02 Numeric38Chunk03 Numeric38Chunk04 Numeric38Chunk05 Numeric38Chunk06 Numeric38Chunk07 Numeric38Chunk08 Numeric38Chunk09 Numeric38Chunk10 Numeric38Chunk11 Numeric38Chunk12 Numeric38Chunk13 Numeric38Chunk14 Numeric38Chunk15 Numeric38Chunk16 Numeric38Chunk17 Numeric38Chunk18 Numeric38Chunk19 Numeric38Chunk20 Numeric38Chunk21 Numeric38Chunk22 Numeric38Chunk23 Numeric38Chunk24 Numeric38Chunk25 Numeric38Chunk26 Numeric38Chunk27 Numeric38Chunk28 Numeric38Chunk29 Numeric38Chunk30 Numeric38Chunk31 Numeric38Chunk32 Numeric38Chunk33 Numeric38Chunk34 Numeric38Chunk35 Numeric38Chunk36 Numeric38Chunk37 Numeric38Chunk38 Numeric38Chunk39 Numeric38Chunk40 Numeric38Chunk41 Numeric38Chunk42 Numeric38Chunk43 Numeric38Chunk44 Numeric38Chunk45 Numeric38Chunk46 Numeric38Chunk47 Numeric38Chunk48 Numeric38Chunk49 Numeric38Chunk50 Numeric38Chunk51 Numeric38Chunk52 Numeric38Chunk53 Numeric38Chunk54 Numeric38Chunk55 Numeric38Chunk56 Numeric38Chunk57 Numeric38Chunk58 Numeric38Chunk59 Numeric38Chunk60 Numeric38Chunk61 Numeric38Chunk62 Numeric38Chunk63 Numeric38Chunk64 Numeric38Chunk65 Numeric38Chunk66 Numeric38Chunk67 Numeric38Chunk68 Numeric38Chunk69 Numeric38Chunk70 Numeric38Chunk71 Numeric38Chunk72 Numeric38Chunk73 Numeric38Chunk74 Numeric38Chunk75 Numeric38Chunk76 Numeric38Chunk77 Numeric38Chunk78 Numeric38Chunk79 Numeric38Chunk80 Numeric38Chunk81 Numeric38Chunk82 Numeric38Chunk83 Numeric38Chunk84 Numeric38Chunk85 Numeric38Chunk86 Numeric38Chunk87 Numeric38Chunk88 Numeric38Chunk89 Numeric38Chunk90 Numeric38Chunk91 Numeric38Chunk92 Numeric38Chunk93 Numeric38Chunk94 Numeric38Chunk95 Numeric38Chunk96 Numeric38Chunk97 Numeric38Chunk98 Numeric38Chunk99 Numeric38Chunk100 Numeric38Chunk101 Coverage38Table Coverage38DomainCount Coverage38CountGroup00 Coverage38CountGroup01 Coverage38CountGroup02 Coverage38CountGroup03 Coverage38CountGroup04 Coverage38CountGroup05 NumericCompact38CountCoverage NumericThroughThirtyEightCount; do
  leanchecker "$module"
  printf 'checked %s OK\n' "$module"
done
