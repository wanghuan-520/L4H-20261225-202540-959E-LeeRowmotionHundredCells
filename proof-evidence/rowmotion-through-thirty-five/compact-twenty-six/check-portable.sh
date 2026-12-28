#!/bin/bash
set -eu
cd "$(dirname "$0")"
: "${LEAN_PATH:?Set LEAN_PATH to the compiled paths from the pinned Mathlib workspace}"
root="$(cd .. && pwd)"
export LEAN_PATH="$PWD:$root:$root/all-diagrams:$root/fast-antichains:$root/transpose:$root/compact-sixteen:$root/compact-eighteen:$root/compact-nineteen:$root/compact-numeric-twenty:$root/compact-twenty-one:$root/compact-twenty-two:$root/compact-twenty-three:$root/compact-twenty-four:$root/compact-twenty-five:$LEAN_PATH"
while IFS= read -r source; do
  (
    cd "$(dirname "$source")"
    file="$(basename "$source")"
    lean -j1 --trust=0 -DwarningAsError=true -o "${file%.lean}.olean" "$file"
  )
  printf 'strict %s OK\n' "$source"
done < dependency-order.txt
for module in NumericEmptyPairs Numeric26Chunk00 Numeric26Chunk01 Numeric26Chunk02 Numeric26Chunk03 Numeric26Chunk04 Numeric26Chunk05 Numeric26Chunk06 Numeric26Chunk07 Numeric26Chunk08 Numeric26Chunk09 Numeric26Chunk10 Numeric26Chunk11 Numeric26Chunk12 Numeric26Chunk13 Numeric26Chunk14 Numeric26Chunk15 Numeric26Chunk16 Numeric26Chunk17 Numeric26Chunk18 CoverageHeadSplit Coverage26Table Coverage26Width01 Coverage26Width02 Coverage26Width03 Coverage26Width04 Coverage26Width05 Coverage26Width06 Coverage26Width07 Coverage26Width08 Coverage26Width09 Coverage26Width10 Coverage26Width11 Coverage26Width12 Coverage26Width13 NumericCompact26HeadCoverage NumericThroughTwentySixHead; do
  leanchecker "$module"
  printf 'checked %s OK\n' "$module"
done
