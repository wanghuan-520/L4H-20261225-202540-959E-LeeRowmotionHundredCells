# Lee orbit bags through nineteen cells

`AllDiagrams.Compact.no_collision_through_nineteen` states that two Young diagrams with the same Lee orbit bag are equal or related by transpose if one has at most 19 cells. Equality of orbit bags forces equal areas. The result combines the earlier bound of 18 with the exact-area theorem `AllDiagrams.NumericCompact19.no_collision`.

At area 19 there are 490 partitions. Retaining orientations with width at most height gives 265 row lists and 243 short-key buckets. Twenty-two buckets are doubletons. Five doubletons contain a pair of different, nontransposed Young diagrams. Empty-antichain orbit length distinguishes four of these pairs. For the last pair, both empty orbits have length 30. The diagrams with row lists `[4,3,3,3,2,2,1,1]` and `[4,4,3,3,2,2,1]` have respectively three and four singleton antichains in those orbits. Even their full antichain-size histograms and multisets of orbit lengths agree.

The short key comprises the total number of antichains and the counts of size two and three. `FastKey.lean` proves that number-only weighted counting gives exactly the original key. Its recursion either skips the current row or takes a cell in that row, with the remaining column bound forced by the chosen cell. `FastOrbit.lean` uses the same arithmetic total as the fuel for the original orbit computation. It proves equality of the entire computed empty orbit. The concrete theorem checks all keys, table coverage and every bucket decision in the Lean kernel.

## Reproduction

Use Lean 4.35.0 at commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and Mathlib at commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. Put `lean` and `leanchecker` on `PATH` and set `LEAN_PATH` to the built Mathlib and dependency paths. In the pinned Mathlib workspace, `lake env printenv LEAN_PATH` prints these paths.

From an empty directory with `archive` set to the absolute path of the source archive, run the following.

```sh
unzip "$archive"
cd compact-nineteen
shasum -a 256 -c source-closure.sha256
bash check-portable.sh
```

The archive contains all 37 local Lean modules in build order. The script compiles all modules with trust level zero and treats warnings as errors, then independently replays the four new modules. The table is entirely in Lean source. No reference computation is needed to rebuild the theorem.

This validates the injectivity-up-to-transpose part of 959E through area 19. The original question requires injectivity through area 100 and a count of transpose classes. The latter has a separate proof.
