# Lee orbit bags through forty cells

If two Young diagrams have equal Lee orbit bags and one has at most 40 cells, the diagrams are equal or related by transpose. The theorem is `AllDiagrams.Compact.no_collision_through_forty`. Equal bags force equal areas.

Two independent counting algorithms agree on the short key for all 37,338 area-40 diagrams. The narrow orientation has 19,642 row lists and 18,677 buckets. Nineteen nontranspose same-key pairs involve 33 diagrams. Two independent orbit computations agree on every complete candidate bag. Sixteen pairs differ in empty-orbit length. Three equal-length pairs differ in the number of singleton or two-element antichains in their empty orbits.

The 49 bucket modules each check at most 384 buckets. Nine validation modules check row legality and uniqueness within each bucket. Distinct verified short keys separate buckets, and the checked narrow row count is 19,642. The original injectivity question asks for a bound of 100 cells.

## Reproduction

Use Lean 4.35.0 at commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and Mathlib at commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. Put `lean` and `leanchecker` on PATH and set LEAN_PATH to the compiled Mathlib workspace paths. From an empty directory with archive set to the absolute archive path, run

```sh
unzip "$archive"
cd compact-forty
shasum -a 256 -c source-closure.sha256
bash check-portable.sh
```

This builds 1,039 Lean files at trust level zero with warnings treated as errors, then independently checks the 70 new modules.
