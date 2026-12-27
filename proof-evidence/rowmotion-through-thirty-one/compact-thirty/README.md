# Lee orbit bags through thirty cells

If two Young diagrams have equal Lee orbit bags and one has at most 30 cells, the diagrams are equal or related by transpose. The theorem is `AllDiagrams.Compact.no_collision_through_thirty`. Equal bags force equal areas.

Both independent enumerations agree on all 5,604 complete orbit bags at area 30. There are 2,811 distinct bags and no nontranspose complete-bag collisions. The certificate keeps 2,970 narrow row lists in 2,803 buckets. Eight nontranspose pairs share their short key. The length of the empty orbit distinguishes all eight; each certificate verifies a fixed return time on both members.

The 44 bucket modules each check at most 64 buckets. Twenty-three coverage modules verify the 33 key classes, partitioning the three widest families by second-row length, and the final assembly combines the results. The original injectivity question asks for a bound of 100 cells.

## Reproduction

Use Lean 4.35.0 at commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and Mathlib at commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. Put `lean` and `leanchecker` on PATH and set LEAN_PATH to the compiled Mathlib workspace paths. From an empty directory with archive set to the absolute archive path, run

```sh
unzip "$archive"
cd compact-thirty
shasum -a 256 -c source-closure.sha256
bash check-portable.sh
```

This builds 308 Lean files at trust level zero with warnings treated as errors, then independently checks the 70 new modules.
