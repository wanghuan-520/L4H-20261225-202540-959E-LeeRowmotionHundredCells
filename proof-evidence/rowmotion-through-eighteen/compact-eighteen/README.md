# Young diagram comparison through area 18

This directory extends the finite part of problem 959E's injectivity-up-to-transpose claim. It reuses the checked result through area 16 and checks areas 17 and 18 separately. The common theorem, `AllDiagrams.Compact.no_collision_through_eighteen`, assumes one diagram has at most 18 cells and the two Lee bags agree. Area equality then bounds the second diagram.

The key for each row list contains the total number of antichains and the counts of antichains of sizes two and three. After choosing orientations with width at most height, the certificate tests each equal-key bucket. For area 17, the only nontransposed pair left after comparing the empty-antichain orbit length and singleton count has row lists `[4,3,3,2,2,1,1,1]` and `[4,4,3,2,2,1,1]`. Both shapes have the same complete antichain-size histogram, `[1,17,65,71,19]`. The empty-antichain orbit histograms are `[1,3,15,15,5]` and `[1,3,16,13,6]`, so the certificate distinguishes them at size two. Area 18 requires only the empty-antichain orbit length for the nontransposed pairs.

| Area | All diagrams | Width at most height | Short keys | Equal-key nontranspose pairs | Pairs left after empty-antichain orbit length |
| --- | ---: | ---: | ---: | ---: | ---: |
| 17 | 297 | 161 | 143 | 8 | 1 |
| 18 | 385 | 207 | 193 | 2 | 0 |

The Python generator uses `../all-diagrams/rows18-reference.json` to propose bucket entries. Lean independently checks coverage, key consistency, distinct bucket keys and each bucket comparison. The generator's input carries no proof obligation.

With the inherited dependencies built, regenerate the area-specific modules and check this extension from this directory.

```sh
python3 generate.py
bash run.sh EmptyPairs Compact17 Compact18 ThroughEighteen
```

## Source-only reproduction

Use Lean 4.35.0 at commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and Mathlib at commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. Put `lean` and `leanchecker` from that toolchain on `PATH`. With the pinned Mathlib dependencies already built, set `LEAN_PATH` to their compiled library paths. One way to obtain those paths is to run `lake env printenv LEAN_PATH` inside the pinned workspace.

From an empty destination directory, with `archive` set to the absolute path of `compact-eighteen-reproduction.zip`, run the following.

```sh
unzip "$archive"
cd compact-eighteen
shasum -a 256 -c source-closure.sha256
bash check-portable.sh
```

The source archive includes all 33 local Lean modules listed in `dependency-order.txt`. The compiled Mathlib environment is the only library prerequisite. The script compiles all 33 modules with trust level zero and warnings as errors, then independently checks the four new modules with `leanchecker`. Regenerating the two new comparison tables before compilation is optional and uses the bundled `generate.py` and reference data.

The frozen 959E statement requires the count of 821,517,786 transpose classes and injectivity up to transpose through area 100. The count has a separate proof. This source archive covers injectivity through area 18, including the empty diagram. Areas 19 through 100 remain outside this result.
