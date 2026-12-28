# Lee orbit bags through thirty-four cells

If two Young diagrams have equal Lee orbit bags and one has at most 34 cells, the diagrams are equal or related by transpose. The theorem is `AllDiagrams.Compact.no_collision_through_thirty_four`. Equal bags force equal areas.

Two independent counting algorithms agree on the short key for all 12,310 area-34 diagrams. The narrow orientation has 6,503 row lists and 6,162 buckets. The six nontranspose within-key pairs contain exactly 12 diagrams, whose complete bags were independently recomputed in both orbit algorithms. There are no nontranspose complete-bag collisions. Five of six pairs have different empty-orbit lengths, and the last has empty-orbit length 182 and singleton counts 8 and 7.

The 49 bucket modules each check at most 128 buckets. Eleven balanced coverage classes have at most 696 rows each. Balanced interval comparisons compute the coverage keys, and the structural merge from area 31 verifies equal normalized row lists. The checked direct head enumerator for groups 2 through 10 avoids regenerating unrelated first-row families, while groups 0 and 1 retain their original verified checks. The original injectivity question asks for a bound of 100 cells.

## Reproduction

Use Lean 4.35.0 at commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and Mathlib at commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. Put `lean` and `leanchecker` on PATH and set LEAN_PATH to the compiled Mathlib workspace paths. From an empty directory with archive set to the absolute archive path, run

```sh
unzip "$archive"
cd compact-thirty-four
shasum -a 256 -c source-closure.sha256
bash check-portable.sh
```

This builds 525 Lean files at trust level zero with warnings treated as errors, then independently checks the 65 new modules.
