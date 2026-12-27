# Lee orbit bags through twenty-one cells

The theorem `AllDiagrams.Compact.no_collision_through_twenty_one` states that two Young diagrams with the same Lee orbit bag are equal or transpose-related when one has at most 21 cells. Equality of the bags forces equal areas. The exact-area comparison `AllDiagrams.NumericCompact21.no_collision` extends the preceding result through area 20.

Independent cell-set and bit-set enumerations agree on all 792 diagrams at area 21, giving 400 distinct complete orbit bags. There are no nontranspose collisions. Keeping width at most height leaves 426 row lists in 399 short-key buckets, consisting of 373 singletons, 25 doubletons, and one triple. The only two nontranspose comparisons with the same short key lie in the triple with key `[377,102,158]`. All three diagrams have empty-antichain orbit length 30. One diagram has two singleton antichains in that orbit. The two transpose-related diagrams each have four. The pairwise certificate uses the singleton count for both comparisons with the first diagram and transpose for the remaining pair.

Lean checks all row coverage, uniqueness of keys, each short key and the pairwise comparisons in the table. The certificate uses the numerical short key and empty-orbit proofs from the earlier result. Its scope is the injectivity-through-21 part of 959E. The original target asks for this property through 100 cells and also has a separate counting conjunct.

## Reproduction

Use Lean 4.35.0 at commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and Mathlib at commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. Put `lean` and `leanchecker` on `PATH` and set `LEAN_PATH` to the built Mathlib workspace paths. The pinned Mathlib workspace prints the paths with `lake env printenv LEAN_PATH`.

From an empty directory with `archive` set to the absolute source archive path, run the following.

```sh
unzip "$archive"
cd compact-twenty-one
shasum -a 256 -c source-closure.sha256
bash check-portable.sh
```

The script builds the 43 local Lean source files at trust level zero with warnings treated as errors. It then runs the independent checker on the two new modules. The checked tables are included in Lean source.
