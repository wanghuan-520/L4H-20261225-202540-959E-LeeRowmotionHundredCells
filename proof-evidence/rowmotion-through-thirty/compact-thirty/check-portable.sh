#!/bin/bash
set -eu
cd "$(dirname "$0")"
: "${LEAN_PATH:?Set LEAN_PATH to the compiled paths from the pinned Mathlib workspace}"
root="$(cd .. && pwd)"
export LEAN_PATH="$PWD:$root:$root/all-diagrams:$root/fast-antichains:$root/transpose:$root/compact-sixteen:$root/compact-eighteen:$root/compact-nineteen:$root/compact-numeric-twenty:$root/compact-twenty-one:$root/compact-twenty-two:$root/compact-twenty-three:$root/compact-twenty-four:$root/compact-twenty-five:$root/compact-twenty-six:$root/compact-twenty-seven:$root/compact-twenty-eight:$root/compact-twenty-nine:$LEAN_PATH"
while IFS= read -r source; do
  (
    cd "$(dirname "$source")"
    file="$(basename "$source")"
    lean -j1 --trust=0 -DwarningAsError=true -o "${file%.lean}.olean" "$file"
  )
  printf 'strict %s OK\n' "$source"
done < dependency-order.txt
for module in Numeric30Chunk00 Numeric30Chunk01 Numeric30Chunk02 Numeric30Chunk03 Numeric30Chunk04 Numeric30Chunk05 Numeric30Chunk06 Numeric30Chunk07 Numeric30Chunk08 Numeric30Chunk09 Numeric30Chunk10 Numeric30Chunk11 Numeric30Chunk12 Numeric30Chunk13 Numeric30Chunk14 Numeric30Chunk15 Numeric30Chunk16 Numeric30Chunk17 Numeric30Chunk18 Numeric30Chunk19 Numeric30Chunk20 Numeric30Chunk21 Numeric30Chunk22 Numeric30Chunk23 Numeric30Chunk24 Numeric30Chunk25 Numeric30Chunk26 Numeric30Chunk27 Numeric30Chunk28 Numeric30Chunk29 Numeric30Chunk30 Numeric30Chunk31 Numeric30Chunk32 Numeric30Chunk33 Numeric30Chunk34 Numeric30Chunk35 Numeric30Chunk36 Numeric30Chunk37 Numeric30Chunk38 Numeric30Chunk39 Numeric30Chunk40 Numeric30Chunk41 Numeric30Chunk42 Numeric30Chunk43 Coverage30Table Coverage30Key01Group00 Coverage30Key02Group00 Coverage30Key03Group00 Coverage30Key04Group00 Coverage30Key05Group00 Coverage30Key06Group00 Coverage30Key06Group01 Coverage30Key06Group02 Coverage30Key07Group00 Coverage30Key07Group01 Coverage30Key07Group02 Coverage30Key07Group03 Coverage30Key08Group00 Coverage30Key08Group01 Coverage30Key08Group02 Coverage30Key08Group03 Coverage30Key09Group00 Coverage30Key10Group00 Coverage30Key11Group00 Coverage30Key12Group00 Coverage30Key13Group00 Coverage30Key14Group00 Coverage30Key15Group00 NumericCompact30HeadCoverage NumericThroughThirtyHead; do
  leanchecker "$module"
  printf 'checked %s OK\n' "$module"
done
