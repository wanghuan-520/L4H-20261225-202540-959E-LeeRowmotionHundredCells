# Lee orbit bags through thirty-two cells

If two Young diagrams have equal Lee orbit bags and one has at most 32 cells, the diagrams are equal or related by transpose. The theorem is `AllDiagrams.Compact.no_collision_through_thirty_two`. Equal bags force equal areas.

Both independent enumerations agree on all 8,349 complete orbit bags at area 32. There are 4,186 distinct bags and no nontranspose complete-bag collisions. The certificate keeps 4,417 narrow row lists in 4,171 buckets. Of 15 nontranspose pairs sharing a short key, empty-orbit length distinguishes 13, the two-element antichain count in the empty orbit distinguishes one, and the 26-step singleton-return flag distinguishes the remaining pair.

The 33 bucket modules each check at most 128 buckets. Sixteen first-row coverage modules verify normalized row-list equalities using the bottom-up structural merge from area 31. The largest coverage class has 834 rows. The original injectivity question asks for a bound of 100 cells.

## Reproduction

Use Lean 4.35.0 at commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and Mathlib at commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. Put `lean` and `leanchecker` on PATH and set LEAN_PATH to the compiled Mathlib workspace paths. From an empty directory with archive set to the absolute archive path, run

```sh
unzip "$archive"
cd compact-thirty-two
shasum -a 256 -c source-closure.sha256
bash check-portable.sh
```

This builds 407 Lean files at trust level zero with warnings treated as errors, then independently checks the 52 new modules.
