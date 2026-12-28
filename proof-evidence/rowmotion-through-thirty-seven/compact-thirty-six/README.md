# Lee orbit bags through thirty-six cells

If two Young diagrams have equal Lee orbit bags and one has at most 36 cells, the diagrams are equal or related by transpose. The theorem is `AllDiagrams.Compact.no_collision_through_thirty_six`. Equal bags force equal areas.

Two independent counting algorithms agree on the short key for all 17,977 area-36 diagrams. The narrow orientation has 9,482 row lists and 9,000 buckets. Five nontranspose within-key pairs involve ten diagrams. The independently computed complete bags agree for every candidate in both algorithms. All five pairs are distinguished by their empty-orbit lengths.

The 71 bucket modules each check at most 128 buckets. Seventeen balanced coverage groups have at most 692 rows each and use direct first-row enumeration. The new numerical rowmotion step checks only the first row and the rows below antichain cells, using the explicit row-length data. General equivalence proofs connect this calculation to the frozen rowmotion successor. The original injectivity question asks for a bound of 100 cells.

## Reproduction

Use Lean 4.35.0 at commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and Mathlib at commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. Put `lean` and `leanchecker` on PATH and set LEAN_PATH to the compiled Mathlib workspace paths. From an empty directory with archive set to the absolute archive path, run

```sh
unzip "$archive"
cd compact-thirty-six
shasum -a 256 -c source-closure.sha256
bash check-portable.sh
```

This builds 703 Lean files at trust level zero with warnings treated as errors, then independently checks the 98 new modules.
