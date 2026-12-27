# Lee orbit bags through twenty cells

The final theorem `AllDiagrams.Compact.no_collision_through_twenty` states that two Young diagrams with equal Lee orbit bags are equal or transpose-related whenever one has at most 20 cells. The exact-area theorem for 20 extends the already checked bound of 19. Equality of orbit bags forces equal area.

At area 20, enumeration gives 627 partitions. Keeping width at most height gives 336 row lists in 309 short-key buckets. There are 284 singleton buckets, 23 doubletons and two triples. Ten pairs in the same bucket are neither equal nor transpose-related. The empty-antichain orbit length separates nine pairs; its singleton count separates the last one. That pair has row lists `[5,4,3,3,2,2,1]` and `[5,4,4,3,2,1,1]`. Both have the same entire antichain-size histogram and the same multiset of orbit lengths. The empty orbits both have length 14, with respective size histograms `[1,1,3,5,2,2]` and `[1,2,3,2,4,2]`.

The bucket with key `[240,99,120]` needs two tests. Two diagrams form a transpose pair with the same empty-orbit length 16. The third has length 128. Each pair is checked separately. The key and empty-orbit traversal use the proved arithmetic counting recursions carried over from area 19. The Lean kernel checks table coverage, uniqueness of keys, correctness of each row's key and all pair decisions. No external numerical evidence is needed to compile the certificate.

## Reproduction

Use Lean 4.35.0 at commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and Mathlib at commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. Put `lean` and `leanchecker` on `PATH`. Set `LEAN_PATH` to the built Mathlib and dependency paths, as printed by `lake env printenv LEAN_PATH` in the pinned workspace.

From an empty directory with `archive` set to the absolute path of the source archive, run the following.

```sh
unzip "$archive"
cd compact-numeric-twenty
shasum -a 256 -c source-closure.sha256
bash check-portable.sh
```

The script compiles the 41 local modules at trust level zero, with warnings treated as errors. It then independently checks the four new modules. This result addresses the injectivity-up-to-transpose part of 959E through 20. Areas 21 to 100 lie outside its scope.
