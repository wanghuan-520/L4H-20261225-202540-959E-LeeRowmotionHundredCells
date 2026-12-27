# Lee orbit bags through twenty-two cells

The theorem `AllDiagrams.Compact.no_collision_through_twenty_two` states that two Young diagrams with equal Lee orbit bags are equal or transpose-related if one has at most 22 cells. Equality of the bags forces equality of the areas. The exact theorem for area 22 extends the checked result through area 21.

At area 22, the set-based and bit-set enumerations agree on all 1,002 diagrams. There are 505 distinct complete orbit bags and no nontranspose collisions. The Lean table retains 536 row lists of width at most height, in 503 buckets. It consists of 470 singleton buckets and 33 doubletons. Only two same-key pairs are neither equal nor transpose-related, and both are distinguished by empty-antichain orbit length.

The Lean kernel checks coverage, key uniqueness, individual keys and each bucket comparison. This result establishes the bounded injectivity conjunct through area 22. The original conjecture asks for it through 100 cells.

## Reproduction

Use Lean 4.35.0 at commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and Mathlib at commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. Put `lean` and `leanchecker` on `PATH` and set `LEAN_PATH` to the built Mathlib workspace paths. The pinned Mathlib workspace prints the paths with `lake env printenv LEAN_PATH`.

From an empty directory with `archive` set to the absolute source archive path, run the following.

```sh
unzip "$archive"
cd compact-twenty-two
shasum -a 256 -c source-closure.sha256
bash check-portable.sh
```

The script builds the 45 local Lean source files at trust level zero with warnings treated as errors. It then runs the independent checker on the two new modules. The checked tables are included in Lean source.
