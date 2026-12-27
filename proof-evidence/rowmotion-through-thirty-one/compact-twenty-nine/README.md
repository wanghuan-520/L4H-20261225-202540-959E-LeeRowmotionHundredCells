# Lee orbit bags through twenty-nine cells

If two Young diagrams have equal Lee orbit bags and one has at most 29 cells, the diagrams are equal or related by transpose. The theorem is `AllDiagrams.Compact.no_collision_through_twenty_nine`. Equal bags force equal areas.

Both independent enumerations agree on all 4,565 complete orbit bags at area 29. There are 2,291 distinct bags and no nontranspose complete-bag collisions. The certificate keeps 2,425 narrow row lists in 2,276 buckets, including one tripleton. Of sixteen nontranspose short-key pairs, eleven are distinguished by empty-orbit length, one by its singleton count, and three by its pair count.

The final pair shares both the full empty-orbit histogram and the multiset of orbit lengths. Its only length-10 orbit has no singleton in the first diagram and one singleton in the second. The proof establishes that a singleton returns after n iterations exactly when the bag contains an orbit with a singleton whose length divides n. Checking the two diagrams at n = 10 therefore suffices.

The 36 bucket modules each check at most 64 buckets. Twenty coverage modules verify the 26 key classes, partitioning the widest families by second-row length, and the final assembly combines the results. The original injectivity question asks for a bound of 100 cells.

## Reproduction

Use Lean 4.35.0 at commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and Mathlib at commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. Put `lean` and `leanchecker` on PATH and set LEAN_PATH to the compiled Mathlib workspace paths. From an empty directory with archive set to the absolute archive path, run

```sh
unzip "$archive"
cd compact-twenty-nine
shasum -a 256 -c source-closure.sha256
bash check-portable.sh
```

This builds 238 Lean files at trust level zero with warnings treated as errors, then independently checks the 61 new modules.
