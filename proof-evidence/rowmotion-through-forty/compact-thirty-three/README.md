# Lee orbit bags through thirty-three cells

If two Young diagrams have equal Lee orbit bags and one has at most 33 cells, the diagrams are equal or related by transpose. The theorem is `AllDiagrams.Compact.no_collision_through_thirty_three`. Equal bags force equal areas.

Both independent enumerations agree on all 10,143 complete orbit bags at area 33. There are 5,084 distinct bags and no nontranspose complete-bag collisions. The certificate keeps 5,367 narrow row lists in 5,078 buckets. All six nontranspose pairs sharing a short key are distinguished by the length of the empty-antichain orbit.

The 40 bucket modules each check at most 128 buckets. Nine balanced coverage modules verify normalized row-list equalities using the bottom-up structural merge from area 31 and the general key-coverage theorem; each class has at most 697 rows. The original injectivity question asks for a bound of 100 cells.

## Reproduction

Use Lean 4.35.0 at commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and Mathlib at commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. Put `lean` and `leanchecker` on PATH and set LEAN_PATH to the compiled Mathlib workspace paths. From an empty directory with archive set to the absolute archive path, run

```sh
unzip "$archive"
cd compact-thirty-three
shasum -a 256 -c source-closure.sha256
bash check-portable.sh
```

This builds 460 Lean files at trust level zero with warnings treated as errors, then independently checks the 53 new modules.
