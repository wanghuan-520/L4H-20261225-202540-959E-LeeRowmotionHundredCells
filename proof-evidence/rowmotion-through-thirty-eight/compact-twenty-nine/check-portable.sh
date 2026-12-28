#!/bin/bash
set -eu
cd "$(dirname "$0")"
: "${LEAN_PATH:?Set LEAN_PATH to the compiled paths from the pinned Mathlib workspace}"
root="$(cd .. && pwd)"
export LEAN_PATH="$PWD:$root:$root/all-diagrams:$root/fast-antichains:$root/transpose:$root/compact-sixteen:$root/compact-eighteen:$root/compact-nineteen:$root/compact-numeric-twenty:$root/compact-twenty-one:$root/compact-twenty-two:$root/compact-twenty-three:$root/compact-twenty-four:$root/compact-twenty-five:$root/compact-twenty-six:$root/compact-twenty-seven:$root/compact-twenty-eight:$LEAN_PATH"
while IFS= read -r source; do
  (
    cd "$(dirname "$source")"
    file="$(basename "$source")"
    lean -j1 --trust=0 -DwarningAsError=true -o "${file%.lean}.olean" "$file"
  )
  printf 'strict %s OK\n' "$source"
done < dependency-order.txt
for module in SingletonReturn CoverageKeySplit Numeric29Chunk00 Numeric29Chunk01 Numeric29Chunk02 Numeric29Chunk03 Numeric29Chunk04 Numeric29Chunk05 Numeric29Chunk06 Numeric29Chunk07 Numeric29Chunk08 Numeric29Chunk09 Numeric29Chunk10 Numeric29Chunk11 Numeric29Chunk12 Numeric29Chunk13 Numeric29Chunk14 Numeric29Chunk15 Numeric29Chunk16 Numeric29Chunk17 Numeric29Chunk18 Numeric29Chunk19 Numeric29Chunk20 Numeric29Chunk21 Numeric29Chunk22 Numeric29Chunk23 Numeric29Chunk24 Numeric29Chunk25 Numeric29Chunk26 Numeric29Chunk27 Numeric29Chunk28 Numeric29Chunk29 Numeric29Chunk30 Numeric29Chunk31 Numeric29Chunk32 Numeric29Chunk33 Numeric29Chunk34 Numeric29Chunk35 Coverage29Table Coverage29Key01Group00 Coverage29Key02Group00 Coverage29Key03Group00 Coverage29Key04Group00 Coverage29Key05Group00 Coverage29Key06Group00 Coverage29Key06Group01 Coverage29Key06Group02 Coverage29Key07Group00 Coverage29Key07Group01 Coverage29Key07Group02 Coverage29Key07Group03 Coverage29Key08Group00 Coverage29Key09Group00 Coverage29Key10Group00 Coverage29Key11Group00 Coverage29Key12Group00 Coverage29Key13Group00 Coverage29Key14Group00 Coverage29Key15Group00 NumericCompact29HeadCoverage NumericThroughTwentyNineHead; do
  leanchecker "$module"
  printf 'checked %s OK\n' "$module"
done
