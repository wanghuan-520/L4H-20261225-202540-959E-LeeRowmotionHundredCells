# Lee orbit bags through thirty-five cells

If two Young diagrams have equal Lee orbit bags and one has at most 35 cells, the diagrams are equal or related by transpose. The theorem is `AllDiagrams.Compact.no_collision_through_thirty_five`. Equal bags force equal areas.

Two independent counting algorithms agree on the short key for all 14,883 area-35 diagrams. The narrow orientation has 7,861 row lists and 7,435 buckets. The 25 nontranspose within-key pairs contain exactly 42 diagrams, whose complete bags were independently recomputed in both orbit algorithms. There are no nontranspose complete-bag collisions. Two residual doubletons are separated by presence of returning singleton states at 15 and 10 steps, respectively. Four tripletons are handled by empty-orbit lengths and transposition.

The 59 bucket modules each check at most 128 buckets. A verified arithmetic equivalence identifies the memoized antichain-count table with the original short key. Fourteen balanced coverage classes have at most 698 rows each, and direct first-row enumeration supplies each class after a checked assignment of heads to classes. The original injectivity question asks for a bound of 100 cells.

## Reproduction

Use Lean 4.35.0 at commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and Mathlib at commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. Put `lean` and `leanchecker` on PATH and set LEAN_PATH to the compiled Mathlib workspace paths. From an empty directory with archive set to the absolute archive path, run

```sh
unzip "$archive"
cd compact-thirty-five
shasum -a 256 -c source-closure.sha256
bash check-portable.sh
```

This builds 605 Lean files at trust level zero with warnings treated as errors, then independently checks the 80 new modules.
