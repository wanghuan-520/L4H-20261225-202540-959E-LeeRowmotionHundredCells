# Lee orbit bags through twenty-three cells

The theorem `AllDiagrams.Compact.no_collision_through_twenty_three` states that two Young diagrams with equal Lee orbit bags are equal or transpose-related if one has at most 23 cells. Equal bags force equal areas. The exact-area theorem at 23 extends the checked result through 22.

At area 23, independent set-based and bit-set computations agree on all 1,255 diagrams, with 632 distinct complete orbit bags. Keeping width at most height leaves 672 row lists in 623 short-key buckets, of which 574 are singleton buckets and 49 are doubletons. After accounting for transposes, empty-orbit length and singleton counts distinguish eight of the nine remaining same-key pairs.

The last pair has row lists `[6,6,3,3,2,1,1,1]` and `[6,6,4,2,2,1,1,1]`. Their complete empty-orbit antichain histograms agree. The counts of four-element antichains across all orbits are respectively 168 and 170. `FourthCount.lean` proves this coefficient of the global histogram is invariant under equal orbit bags and computes it with the previously checked weighted recurrence. Only the bucket for this last pair needs the new test.

Lean verifies row coverage, key uniqueness, individual keys and each bucket decision. This result proves the injectivity-through-23 portion of the original conjecture. Areas 24 through 100 remain outside the theorem.

## Reproduction

Use Lean 4.35.0 at commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and Mathlib at commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. Put `lean` and `leanchecker` on `PATH` and set `LEAN_PATH` to the built Mathlib workspace paths. The pinned Mathlib workspace prints the paths with `lake env printenv LEAN_PATH`.

From an empty directory with `archive` set to the absolute source archive path, run the following.

```sh
unzip "$archive"
cd compact-twenty-three
shasum -a 256 -c source-closure.sha256
bash check-portable.sh
```

The script builds the 48 local Lean source files at trust level zero with warnings treated as errors. It then runs the independent checker on the two new modules. The checked tables are included in Lean source.
