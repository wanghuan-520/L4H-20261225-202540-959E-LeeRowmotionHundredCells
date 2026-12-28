# Lee orbit bags through thirty-eight cells

If two Young diagrams have equal Lee orbit bags and one has at most 38 cells, the diagrams are equal or related by transpose. The theorem is `AllDiagrams.Compact.no_collision_through_thirty_eight`. Equal bags force equal areas.

Two independent counting algorithms agree on the short key for all 26,015 area-38 diagrams. The narrow orientation has 13,702 row lists and 13,002 buckets. Twenty-four nontranspose same-key pairs involve 48 diagrams. Two independent orbit computations agree on every complete candidate bag. Twenty pairs differ in empty-orbit length. One differs in the number of singleton states of its empty orbit, one differs in the count of two-element states, and the remaining two differ respectively in their 30-step singleton return flag and their empty-orbit count of three-element antichains.

The 102 bucket modules each check at most 128 buckets. Six validation modules check row legality and uniqueness within each bucket. Distinct verified short keys separate buckets, and the checked narrow row count is 13,702. The original injectivity question asks for a bound of 100 cells.

## Reproduction

Use Lean 4.35.0 at commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and Mathlib at commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. Put `lean` and `leanchecker` on PATH and set LEAN_PATH to the compiled Mathlib workspace paths. From an empty directory with archive set to the absolute archive path, run

```sh
unzip "$archive"
cd compact-thirty-eight
shasum -a 256 -c source-closure.sha256
bash check-portable.sh
```

This builds 915 Lean files at trust level zero with warnings treated as errors, then independently checks the 116 new modules.
