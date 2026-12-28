# Lee orbit bags through thirty-one cells

If two Young diagrams have equal Lee orbit bags and one has at most 31 cells, the diagrams are equal or related by transpose. The theorem is `AllDiagrams.Compact.no_collision_through_thirty_one`. Equal bags force equal areas.

Both independent enumerations agree on all 6,842 complete orbit bags at area 31. There are 3,431 distinct bags and no nontranspose complete-bag collisions. The certificate keeps 3,628 narrow row lists in 3,428 buckets. Three nontranspose pairs share their short key. A fixed return time distinguishes the empty-orbit lengths of each pair, using test indices 11, 87 and 75.

The 27 bucket modules each check at most 128 buckets. Sixteen first-row coverage modules verify normalized row-list equalities, using a new bottom-up merge with structurally decreasing fuel that preserves permutations. The largest coverage class has 703 rows. The original injectivity question asks for a bound of 100 cells.

## Reproduction

Use Lean 4.35.0 at commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and Mathlib at commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. Put `lean` and `leanchecker` on PATH and set LEAN_PATH to the compiled Mathlib workspace paths. From an empty directory with archive set to the absolute archive path, run

```sh
unzip "$archive"
cd compact-thirty-one
shasum -a 256 -c source-closure.sha256
bash check-portable.sh
```

This builds 355 Lean files at trust level zero with warnings treated as errors, then independently checks the 47 new modules.
