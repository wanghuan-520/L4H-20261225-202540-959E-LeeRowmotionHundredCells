# Lee orbit bags through twenty-seven cells

If two Young diagrams have equal Lee orbit bags and one has at most 27 cells, the diagrams are equal or related by transpose. The theorem is `AllDiagrams.Compact.no_collision_through_twenty_seven`. Equal bags force equal areas.

Both independent enumerations agree on complete orbit bags for all 3,010 area-27 diagrams. There are 1,512 distinct bags and no nontranspose complete-bag collisions. The certificates keep 1,603 narrow row lists in 1,504 buckets. The lengths of the empty-antichain orbits distinguish seven of eight nontranspose equal-key pairs. The remaining pair has empty-orbit counts of two-element antichains 16 and 17.

The 24 bucket modules each check at most 64 buckets. For four of the seven pairs with different lengths, the checker uses the fact that the empty-orbit length is the least positive return time. Checking one fixed iterate on each diagram distinguishes each pair. Coverage checks each possible first-row length, from 1 to 14, across 13 modules, and the assembly combines their results. The original injectivity question asks for a bound of 100 cells.

## Reproduction

Use Lean 4.35.0 at commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and Mathlib at commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. Put `lean` and `leanchecker` on PATH and set LEAN_PATH to the compiled Mathlib workspace paths. From an empty directory with archive set to the absolute archive path, run

```sh
unzip "$archive"
cd compact-twenty-seven
shasum -a 256 -c source-closure.sha256
bash check-portable.sh
```

This builds 130 Lean files at trust level zero with warnings treated as errors, then independently checks the 41 new modules.
