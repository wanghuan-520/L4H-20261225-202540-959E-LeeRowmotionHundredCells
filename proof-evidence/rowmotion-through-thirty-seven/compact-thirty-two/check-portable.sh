#!/bin/bash
set -eu
cd "$(dirname "$0")"
: "${LEAN_PATH:?Set LEAN_PATH to the compiled paths from the pinned Mathlib workspace}"
root="$(cd .. && pwd)"
export LEAN_PATH="$PWD:$root:$root/all-diagrams:$root/fast-antichains:$root/transpose:$root/compact-sixteen:$root/compact-eighteen:$root/compact-nineteen:$root/compact-numeric-twenty:$root/compact-twenty-one:$root/compact-twenty-two:$root/compact-twenty-three:$root/compact-twenty-four:$root/compact-twenty-five:$root/compact-twenty-six:$root/compact-twenty-seven:$root/compact-twenty-eight:$root/compact-twenty-nine:$root/compact-thirty:$root/compact-thirty-one:$LEAN_PATH"
while IFS= read -r source; do
  (
    cd "$(dirname "$source")"
    file="$(basename "$source")"
    lean -j1 --trust=0 -DwarningAsError=true -o "${file%.lean}.olean" "$file"
  )
  printf 'strict %s OK\n' "$source"
done < dependency-order.txt
for module in Numeric32Chunk00 Numeric32Chunk01 Numeric32Chunk02 Numeric32Chunk03 Numeric32Chunk04 Numeric32Chunk05 Numeric32Chunk06 Numeric32Chunk07 Numeric32Chunk08 Numeric32Chunk09 Numeric32Chunk10 Numeric32Chunk11 Numeric32Chunk12 Numeric32Chunk13 Numeric32Chunk14 Numeric32Chunk15 Numeric32Chunk16 Numeric32Chunk17 Numeric32Chunk18 Numeric32Chunk19 Numeric32Chunk20 Numeric32Chunk21 Numeric32Chunk22 Numeric32Chunk23 Numeric32Chunk24 Numeric32Chunk25 Numeric32Chunk26 Numeric32Chunk27 Numeric32Chunk28 Numeric32Chunk29 Numeric32Chunk30 Numeric32Chunk31 Numeric32Chunk32 Coverage32Table Coverage32Width01 Coverage32Width02 Coverage32Width03 Coverage32Width04 Coverage32Width05 Coverage32Width06 Coverage32Width07 Coverage32Width08 Coverage32Width09 Coverage32Width10 Coverage32Width11 Coverage32Width12 Coverage32Width13 Coverage32Width14 Coverage32Width15 Coverage32Width16 NumericCompact32HeadCoverage NumericThroughThirtyTwoHead; do
  leanchecker "$module"
  printf 'checked %s OK\n' "$module"
done
