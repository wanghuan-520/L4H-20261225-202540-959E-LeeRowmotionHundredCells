# Complete separation on the positive branch of the fixed-middle Pell family

Use the classification of the preceding evidence. Write the amplitude as `a=2m+1`, put `t=2n+1), and take the positive offset `d=(1+k)/2`. The two competing Young diagrams, expressed in decreasing column heights, are

```text
(3n+m+3, 2n+d+1, n−m)
(3n−m+2, 2n+d+1, n+m+1).
```

For this branch, admissibility means `n≥max(m+1,m+d−1)`. The previous evidence covers `a=1`. For `a=13` one has `m=6,d=8` and the first admissible height parameter is `n=13`. The two replays in `high_positive.py` and `high_positive_ideal.py` distinguish the 50 finite cases through 62. For `n≥63` the first diagram has precisely 57 two-element antichains on the empty orbit and the second has at least 58.

## Pell parameter bounds

The positive branch has `(a,k)=(1,1),(13,15),(181,209),…`. Multiplication of `2a+k√3` by `(2+√3)^2=7+4√3` gives `a′=7a+6k` and `k′=8a+7k`. Both coordinates increase, and `a′≡a (mod 6)`, hence `m` is divisible by three for every admissible amplitude.

For amplitude at least 181, `d≥105` and `6d/7≤m≤7d/8`. The lower bound is equivalent to `7a≥6k+13`; the difference of squares is `3(k−209)(k+1)/4≥0`. The upper bound is equivalent to `8a≤7k+15`; the difference of squares is `k²+210k+209>0`. Both use `4a²=3k²+1`.

## Three ranges for the larger amplitudes

**1. High range, n≥d+3m−1.** The unshifted empty orbit closes after 100 compressed transitions and has polynomial

```text
1+6q+57q²+(24n+2d−4m−26)q³.
```

The shifted orbit is distinguished on 13 consecutive integer intervals. For `b_j=jd+m`, its two-element count is exactly 42 on `d+3m−1≤n≤b₃−1`, exactly 35 at `n=b₃`, precisely 47 at `n=b₅−1`, and at least 58 everywhere else in the high range. The detailed interval partition, checked for both independent successors, is in `positive_intervals.py`.

**2. Lower range, d+m−1≤n≤d+3m−2, except n=d+m.** At offsets `n=d+m−1,d+m+1,d+m+2,d+m+3`, the second diagram's empty orbit closes with two-element counts 10, 10, 40 and 42, respectively. The first diagram reaches 43 before its first return in each case.

For `d+m+4≤n≤d+3m−2`, the shifted diagram closes with two-element count 42. The exact symbolic exploration of the unshifted diagram uses condition branching and elimination of integer affine inequalities. There are 36 surviving antichain-coordinate leaves and 34 leaves in ideal coordinates. On each leaf the first diagram either reaches 43 two-element antichains without an earlier return or closes with only 12 or 31. Every feasible parameter is included in the explored leaves.

To check branches, take the integer inequality `f≥0` and its exhaustive complementary branch `−f−1≥0`. A branch is discarded only upon deriving an impossible integer inequality. Eliminate variables by adding positive multiples of inequalities with opposite coefficient signs; all such combinations are necessary conditions. One may divide the variable coefficients by their greatest common divisor and round the constant down after division because the variables are integers. Infeasibility after this reduction is a proof of infeasibility for the original integer parameters. Both branch explorations retain all conditions proved for each path.

**3. Diagonal n=d+m.** Put `p=m/3`. The unshifted trajectory has 135 compressed initial transitions, followed by `K=4p−d−4≥11` repetitions of a 32-transition word, and a suffix of 159 transitions. In antichain coordinates with zero-based row and column indices, after its initial segment the state is `((0,1),(L,0))`, where `L=12p−3d−8`. One repetition maps `((3r,1),(L,0))` to `((3r+3,1),(L,0))` for every `0≤r<K`. The repeated segments have no singletons. The prefix and suffix together have exactly four singletons. A separate replay in ideal-column-height coordinates checks the corresponding 32-transition step and closure. The shifted orbit has five singletons within 20 compressed antichain transitions, before it can return to empty.

The three ranges partition every admissible height at amplitude at least 181. The first case and the prior amplitude-one evidence cover all smaller amplitudes. Since the orbit through the empty antichain is the unique orbit with a nonzero constant coefficient, unequal empty-orbit polynomials imply unequal complete Lee bags. This proves complete separation for the positive Pell branch. The larger negative Pell branch remains open.

## Replay

All scripts use Python 3.9 or later and the standard library.

```sh
python3 nearest_neighbor.py
python3 nearest_neighbor_ideal.py
python3 high_positive.py
python3 high_positive_ideal.py
python3 positive_intervals.py
python3 positive_middle_branches.py
python3 positive_diagonal.py
```

The two successor implementations agree on the certified conclusions. Three-element compressed steps each advance all three cells uniformly until the first reaches its column boundary, so their duration changes only the cubic coefficient. The branch checks use exact integer and rational arithmetic. These symbolic certificates are executable Python proofs and have not been formalized in Lean.

`python3 positive_audit.py` directly replays three fresh parameters from the amplitude-2521 family. At `n=2793` the two-element counts are 235 and 42. At `n=2716` the singleton counts are 4 and 8,737. At the high-interval boundary `n=8539` the two-element counts are 57 and 47.
