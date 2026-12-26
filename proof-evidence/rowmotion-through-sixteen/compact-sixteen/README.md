# Compact certificate through sixteen cells

This comparison uses the already checked fourteen-cell theorem. Equality of orbit bags forces equal area, so the remaining comparisons are at exact areas 15 and 16. Transposing either diagram preserves its orbit bag. It is therefore enough to consider row lists whose first row has length at most the number of rows. The table has 96 row lists at area 15 and 125 at area 16.

The first comparison uses three integers, the total number of antichains and the numbers with size two or three. The resulting tables have 86 and 116 keys. Their remaining pairs are checked by transpose equality, by the length of the empty-antichain orbit, or by its number of singleton antichains. The last distinction handles the two area-16 shapes whose empty orbits each have length 56 and contain eight and seven singleton antichains respectively.

Run `python3 generate.py` and then `bash run.sh CompactRows Compact15 Compact16 ThroughSixteen`. The new modules use the existing dependencies in `../all-diagrams`, `../transpose`, and `../fast-antichains`. The original full certificate runs in its own directory.

## Source-only reproduction

Use Lean 4.35.0 (commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. Put `lean` and `leanchecker` on `PATH` and set `LEAN_PATH` to the compiled library paths from the pinned Mathlib environment. The source paths in `dependency-order.txt` are relative to this directory and preserve the original layout.

```sh
shasum -a 256 -c source-closure.sha256
bash check-portable.sh
```

The 29 source files listed in `dependency-order.txt` suffice to rebuild the bounded result. Re-generating the concrete tables also requires `generate.py` and `../all-diagrams/rows16-reference.json`, which are outside the Lean dependency closure. The source-only check script runs the strict compiler on the whole local dependency closure and runs the independent checker on the four new modules.

The frozen 959E target has two conjuncts. The separate theorem `Count.first_conjunct` checks its count of 821,517,786 transpose classes for positive diagrams through 100 cells. This certificate concerns the distinct injectivity conjunct. Its statement assumes each diagram has at most 16 cells, and admits the empty diagram. The original injectivity conjunct also requires the cases of 17 through 100 cells. Equality of the orbit bags implies equality of the areas, so comparing distinct areas cannot create those remaining cases.
