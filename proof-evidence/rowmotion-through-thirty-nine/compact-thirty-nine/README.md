# Lee orbit bags through thirty-nine cells

If two Young diagrams have equal Lee orbit bags and one has at most 39 cells, the diagrams are equal or related by transpose. The theorem is `AllDiagrams.Compact.no_collision_through_thirty_nine`. Equal bags force equal areas.

Two independent counting algorithms agree on the short key for all 31,185 area-39 diagrams. The narrow orientation has 16,423 row lists and 15,592 buckets. Twenty-one nontranspose same-key pairs involve 42 diagrams. Two independent orbit computations agree on every complete candidate bag. Nineteen pairs differ in empty-orbit length. The other two differ respectively in the number of singleton and two-element antichains in their empty orbits.

The 41 bucket modules each check at most 384 buckets. Seven validation modules check row legality and uniqueness within each bucket. Distinct verified short keys separate buckets, and the checked narrow row count is 16,423. The original injectivity question asks for a bound of 100 cells.

## Reproduction

Use Lean 4.35.0 at commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and Mathlib at commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. Put `lean` and `leanchecker` on PATH and set LEAN_PATH to the compiled Mathlib workspace paths. From an empty directory with archive set to the absolute archive path, run

```sh
unzip "$archive"
cd compact-thirty-nine
shasum -a 256 -c source-closure.sha256
bash check-portable.sh
```

This builds 969 Lean files at trust level zero with warnings treated as errors, then independently checks the 54 new modules.
