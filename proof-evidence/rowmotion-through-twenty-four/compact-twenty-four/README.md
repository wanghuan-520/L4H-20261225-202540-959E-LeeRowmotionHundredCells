# Lee orbit bags through twenty-four cells

The theorem `AllDiagrams.Compact.no_collision_through_twenty_four` states that two Young diagrams with equal Lee orbit bags are equal or related by transpose whenever one has at most 24 cells. Equal bags force equal areas. The exact theorem at area 24 extends the bounded result through area 23.

The independent set-based and bit-set computations agree on all 1,575 area-24 diagrams and find 793 distinct complete orbit bags, with no collisions between diagrams unrelated by transpose. Retaining width at most height gives 840 row lists in 788 short-key buckets, including 736 singleton buckets and 52 doubletons. Five same-key pairs remain after accounting for transposes. Each is distinguished by the length of the empty-antichain orbit.

Lean checks row coverage, uniqueness of bucket keys, the short key of every row list, and each pairwise comparison. The exact-area certificate uses the checked numeric short key and empty-orbit routines. The theorem validates the bounded injectivity conjunct through 24 cells. The original target asks for injectivity through 100 cells and also has a counting conjunct.

## Reproduction

Use Lean 4.35.0 at commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and Mathlib at commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. Put `lean` and `leanchecker` on `PATH` and set `LEAN_PATH` to the built Mathlib workspace paths. The pinned Mathlib workspace prints the paths with `lake env printenv LEAN_PATH`.

From an empty directory with `archive` set to the absolute source archive path, run the following.

```sh
unzip "$archive"
cd compact-twenty-four
shasum -a 256 -c source-closure.sha256
bash check-portable.sh
```

The script builds the 50 local Lean source files at trust level zero with warnings treated as errors. It then runs the independent checker on the two new modules. The checked tables are included in Lean source.
