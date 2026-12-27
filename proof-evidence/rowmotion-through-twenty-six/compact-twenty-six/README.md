# Lee orbit bags through twenty-six cells

If two Young diagrams have equal Lee orbit bags and one has at most 26 cells, the diagrams are equal or related by transpose. The theorem is `AllDiagrams.Compact.no_collision_through_twenty_six`. Equal bags force equal areas.

Two enumerations agree on the complete orbit bags for all 2,436 area-26 diagrams. There are 1,224 distinct bags, with no collisions between diagrams unrelated by transpose. The table keeps 1,296 narrow row lists in 1,213 buckets. Empty-orbit length distinguishes nine of the eleven nontranspose same-key pairs, and the empty-orbit singleton count distinguishes one more. The counts of two-element antichains in the empty orbit distinguish the last pair, with 8 and 10 respectively. The proof uses the already proved pair-count invariant with the numeric traversal of the same orbit.

The area-26 table is divided into 19 modules with at most 64 buckets each. Each module proves its own key and comparison checks. The coverage check partitions the row lists by first-row length and verifies 13 smaller sorting equalities. The assembly joins the coverage, verifies distinctness of keys and uses the checked bucket results. The original injectivity statement extends to 100 cells.

## Reproduction

Use Lean 4.35.0 at commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and Mathlib at commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. Put `lean` and `leanchecker` on `PATH` and set `LEAN_PATH` to the built Mathlib workspace paths. The pinned Mathlib workspace prints the paths with `lake env printenv LEAN_PATH`.

From an empty directory with `archive` set to the absolute source archive path, run the following.

```sh
unzip "$archive"
cd compact-twenty-six
shasum -a 256 -c source-closure.sha256
bash check-portable.sh
```

The script builds the 89 local Lean source files at trust level zero with warnings treated as errors. It then runs the independent checker on the 37 new modules. The checked tables are included in Lean source.
