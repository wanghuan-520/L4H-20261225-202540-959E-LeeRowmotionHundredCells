# Lee orbit bags through thirty-seven cells

If two Young diagrams have equal Lee orbit bags and one has at most 37 cells, the diagrams are equal or related by transpose. The theorem is `AllDiagrams.Compact.no_collision_through_thirty_seven`. Equal bags force equal areas.

Two independent counting algorithms agree on the short key for all 21,637 area-37 diagrams. The narrow orientation has 11,412 row lists and 10,828 buckets. Eight nontranspose same-key pairs involve 16 diagrams. Two independent orbit computations agree on every complete candidate bag. Five pairs differ in the length of the orbit containing the empty antichain, two differ in its count of two-element antichains, and the remaining pair differs in whether a singleton antichain returns after 32 steps.

The 85 bucket modules each check at most 128 buckets. Five validation modules check legal and duplicate-free bucket rows. Distinct checked short keys separate the buckets, and the checked count of all narrow row lists is 11,412. The original injectivity question asks for a bound of 100 cells.

## Reproduction

Use Lean 4.35.0 at commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and Mathlib at commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. Put `lean` and `leanchecker` on PATH and set LEAN_PATH to the compiled Mathlib workspace paths. From an empty directory with archive set to the absolute archive path, run

```sh
unzip "$archive"
cd compact-thirty-seven
shasum -a 256 -c source-closure.sha256
bash check-portable.sh
```

This builds 799 Lean files at trust level zero with warnings treated as errors, then independently checks the 96 new modules.
