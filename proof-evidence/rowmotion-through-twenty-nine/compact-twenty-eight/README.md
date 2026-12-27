# Lee orbit bags through twenty-eight cells

If two Young diagrams have equal Lee orbit bags and one has at most 28 cells, the diagrams are equal or related by transpose. The theorem is `AllDiagrams.Compact.no_collision_through_twenty_eight`. Equal bags force equal areas.

Both independent enumerations agree on all 3,718 complete orbit bags at area 28. There are 1,867 distinct bags and no nontranspose complete-bag collisions. The certificates keep 1,975 narrow row lists in 1,855 buckets, including one tripleton. The lengths of the empty-antichain orbits distinguish eleven of thirteen nontranspose equal-key pairs. The two remaining pairs have empty-orbit singleton counts 8 and 7, and empty-orbit counts of two-element antichains 23 and 26, respectively.

All length discrepancies use the fixed-return-time certificate introduced for area 27, including the two length comparisons in the tripleton. A new general lemma proves that a positive return time certifies the orbit enumerated by a finite prefix; this avoids traversing past a verified return when computing the singleton and pair counts.

The 29 bucket modules each check at most 64 buckets. Fourteen separate coverage modules verify every possible first-row length, and the final assembly combines their results. The original injectivity question asks for a bound of 100 cells.

## Reproduction

Use Lean 4.35.0 at commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and Mathlib at commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. Put `lean` and `leanchecker` on PATH and set LEAN_PATH to the compiled Mathlib workspace paths. From an empty directory with archive set to the absolute archive path, run

```sh
unzip "$archive"
cd compact-twenty-eight
shasum -a 256 -c source-closure.sha256
bash check-portable.sh
```

This builds 177 Lean files at trust level zero with warnings treated as errors, then independently checks the 47 new modules.
