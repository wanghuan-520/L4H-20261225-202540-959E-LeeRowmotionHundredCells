# Equal global antichain polynomials with fixed middle-column height

Consider two distinct Young diagrams with three positive ordered column heights and the same middle height `Y`. These diagrams have equal global antichain polynomials exactly when their height lists can be written, in some order, as

```text
((3t+a+2)/2, t+d, (t−a)/2)
((3t−a+2)/2, t+d, (t+a)/2).
```

Here `2a+k√3=(2+√3)^(2m+1)` for an integer `m≥0`, `d=(1+k)/2` or `d=(1−k)/2`, and `t≡a (mod 2)` with `t≥max(a+2,a+k−1)`. The first values of `a` are 1, 13, 181 and 2,521. In the exact width-three census up to area 4,000, this class accounts for 3,583 of the 4,784 pairs in which both shapes can be represented with three columns and have equal global antichain polynomials. Their empty-orbit polynomials were different in that finite census.

## Derivation

Since the areas and `Y` are equal, set `S=X+Z` and let `z,z′` be the two distinct final-column heights. The pair coefficient is

```text
2B = 2SY − Y² − Y + (2S−2)z − 4z² .
```

Equality is therefore equivalent to `S=2(z+z′)+1`. Put `t=z+z′` and `a=z′−z>0`, with `d=Y−t`. The displayed two shapes follow. Their common area is `3t+d+1`.

In the triple coefficient formula, substitution of `X=S−z` gives

```text
6C = z(A₀+A₁z+4z²),
A₀ = 3S(2Y−1) + 2 − 3Y² − 3Y,
A₁ = −3S−6Y+6.
```

For distinct `z,z′`, equality reduces to `A₀+A₁t+4(t²−zz′)=0`. With `S=2t+1` and `Y=t+d`, this simplifies to `a²=3d²−3d+1`. Thus `H=2a` and `k=|2d−1|` are positive and satisfy `H²−3k²=1`. If `k>1`, the inverse `(H,k)→(2H−3k,2k−H)` keeps both coordinates positive and decreases `k`, because `3k/2<H<2k` and `H>k`. Its unique positive seed is `(2,1)`, and the forward step exchanges the parities of the two coordinates. Consequently the even-`H` solutions are exactly the odd powers of `2+√3`.

The requirement `z>0` gives `t≥a+2` once parity is enforced. The two ordered lists require `z′≤Y≤S−z′`, giving `t≥a−2d` and `t≥a+2d−2`. Together these last two inequalities say `t≥a+k−1`. Each shape then has antichain width three because its third column is nonempty, its second column has height at least two, and the first has height at least three. The derivation and conditions work in both directions.

`check.py` regenerates all admissible pairs up to area 4,000 and compares them exactly with the three-column fixed-middle pairs in the earlier independently replayed census records. [Width-three census question](https://mathoverflow.net/questions/519995?tab=active#comment1357874_519995)

## Complete-bag separation for the first Pell amplitude

For `a=1`, write `t=2n+1`, with `n≥1` and `d∈{0,1}`. The two height lists are `(3n+3,2n+1+d,n)` and `(3n+2,2n+1+d,n+1)`. Their empty-orbit polynomials for `n≥8` are as follows.

| Middle-height offset | Unshifted empty-orbit polynomial | Shifted empty-orbit polynomial |
| --- | --- | --- |
| `d=0` | `1+8q+(12n+3)q²+(4n²+2n)q³` | `1+7q+(12n+5)q²+(4n²+2n−1)q³` |
| `d=1` | `1+6q+(12n−1)q²+(4n²+2)q³` | `1+7q+(12n−3)q²+(4n²+3)q³` |

The singleton counts differ in both formulas. The two programs also check the 14 pairs with `1≤n≤7` by direct iteration. This separates the complete Lee orbit bags throughout the `a=1` family, which has 1,331 representatives in the finite census through area 4,000. The symbolic result for larger amplitudes is the global-polynomial classification.

### Affine orbit replay

Write the trajectory as a fixed number of compressed prefix transitions, `n−k` repeated blocks of 18 compressed transitions, and a fixed number of compressed suffix transitions. A compressed transition in a three-element state is the run that moves its three cells down uniformly until the first one reaches its column height. In all other states it is a single rowmotion step.

| `d` | Shift | Prefix transitions | Repetition offset `k` | Suffix transitions |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 0 | 51 | 5 | 51 |
| 0 | 1 | 69 | 7 | 68 |
| 1 | 0 | 22 | 3 | 36 |
| 1 | 1 | 38 | 5 | 53 |

Each coordinate at the repeated block boundary is affine in `n` and the repetition index `r`. The program verifies the initial block state from the prefix, then proves the 18 transitions send the state at `r` to that at `r+1`. For an inequality `A n+B r+C≥0` with `0≤r≤n−k−1`, check its lower endpoint in `r` when `B≥0` and the upper endpoint otherwise. The remaining affine expression has nonnegative slope and is checked at `n=8`. This certifies all branch choices for every occurrence of the block. The suffix from `r=n−k` returns to empty. The check excludes earlier empty states.

For each antichain size, count the states in the fixed prefix and suffix and sum the affine counts over `r=0,…,n−k−1`. This gives the displayed quadratic polynomials. The second program uses the three column heights of an order ideal. It finds minimal complement cells from differences between neighboring ideal heights and generates the next ideal from those minima. Both symbolic replays agree on the final polynomials, using shared arithmetic for affine inequalities and summation.

### Reproduction

Use Python 3.9 or later.

```sh
python3 check.py
python3 nearest_neighbor.py
python3 nearest_neighbor_ideal.py
```

The [positive-branch extension](positive-complete.md) treats every admissible height at every positive Pell amplitude.
