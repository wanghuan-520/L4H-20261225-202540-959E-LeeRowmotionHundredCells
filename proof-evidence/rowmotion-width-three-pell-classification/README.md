# Complete classification for the column-height shift (−2,+3,−1)

Suppose two Young diagrams have ordered column-height lists `(X,Y,Z)` and `(X−2,Y+3,Z−1)`, where `X≥Y≥Z>0` and the shifted heights are ordered and nonnegative. The second shape is allowed a zero final column. These shapes have equal global antichain polynomials exactly along four sequences indexed below. Every pair has different complete Lee orbit bags. At area 10 the shapes have antichain width two. All other terms have width three. [Original infinite family](https://github.com/lean4human/L4H-20261225-202540-959E-LeeRowmotionHundredCells/issues/2#issuecomment-8139364520)

## Derive the norm equation

For an ordered three-column height vector, write `B` and `C` for the global counts of two- and three-element antichains. Counting the ordered row choices in two columns gives

```text
2B = 2X(Y+Z) + 2YZ − Y² − 2Z² − Y − 2Z .
```

To count triples, a middle-column cell in row `j` has `min(j,Z)` choices in the last column and `X−1−j` choices in the first column. Summing and splitting the sum at `Z` gives

```text
6C = Z(3X(2Y−Z−1) + Z² + 3Z + 2 − 3Y² − 3Y) .
```

The area and the constant coefficient are preserved under the shift. The shifted minus unshifted pair coefficient, multiplied by two, is `4X−12Y+6Z−26`. After substituting `2X=6Y−3Z+13`, the corresponding difference in the triple coefficient multiplied by twelve is

```text
−6(5Y² − 17YZ + 11Z² + 20Y − 34Z + 15) .
```

Let `D=10Y−17Z+20`. Twenty times the parenthesized expression is `D²−69Z²−100`. Thus equal global polynomials are equivalent to the norm equation and the displayed equation for `X`. The height formula for `X` is integral exactly when `Z` is odd. The formula `Y=(17Z−20+D)/10` is integral exactly when `D≡3Z (mod 10)`. The branch `D<0` is impossible for ordered heights because it gives `D<−8Z`, while `Y≥Z` gives `D≥20−7Z>−8Z`.

## Inverse reduction and completeness

Use the forward map `(D,Z) → (7775D+64584Z, 936D+7775Z)`. Its inverse is `(D,Z) → (7775D−64584Z, 7775Z−936D)`. The maps are integral inverses, preserve the norm, and preserve odd `Z` and the congruence `D≡3Z (mod 10)`. For parity, `936` is even and `7775` is odd. For the congruence, the forward map sends `(3Z,Z)` modulo ten to `(9Z,3Z)`, and the inverse to `(Z,7Z)`.

The first inverse coordinate is strictly positive because both sides of `7775D>64584Z` are positive and the difference of their squares is `69Z²+100·7775²`. The second inverse coordinate is positive exactly when `Z>9360`. Squaring the comparison `7775Z>936D` and using the norm gives `Z²>100·936²`. For every such positive inverse step, the new `Z` is strictly smaller than the old `Z`, since `936D>936√69·Z>7774Z`.

Every positive solution therefore reduces to a unique seed with `1≤Z≤9360`. The exact square checks in this interval give four seeds.

| Seed `(D,Z)` | Seed diagram area | First transformed `Z` | First transformed area |
| --- | ---: | ---: | ---: |
| `(13,1)` | 10 | 19,943 | 191,903 |
| `(125,15)` | 143 | 233,625 | 2,248,090 |
| `(3115,375)` | 3,607 | 5,831,265 | 56,112,218 |
| `(6637,799)` | 7,687 | 12,424,457 | 119,556,194 |

Applying the forward map to each seed produces the complete positive solution set. The four seeds give ordered heights by direct substitution, including the shifted lists. For subsequent terms, `Z≥19,943`. The norm and positivity imply `83Z<10D<84Z` for `Z≥375`. This yields `252Z≤100Y≤254Z` via `100Y=170Z−200+10D`. The resulting heights satisfy `X−2>Y+3>Z−1≥3` and `X>Y>Z≥3`, so both shapes have width exactly three. Within the fixed shift, the first diagram height decreases by two, so the shapes are distinct. Their row widths are at most three while the heights exceed three, ruling out transpose in every pair.

## Distinguish the complete orbit bags

At area 10 the empty-orbit polynomials have respective coefficient lists `(1,10,14,0)` and `(1,4,8,0)`. At area 143 the lists are `(1,3,24,207)` and `(1,8,50,426)`. At areas 3,607 and 7,687 the empty-orbit polynomials coincide. The numbers of orbits of the empty-orbit length containing exactly one singleton are 20 versus 24 and 59 versus 63, respectively. The script uses two raw successor descriptions for empty orbits and exact interval replay for the singleton counts.

On the full region `Z≥375` and `252Z≤100Y≤254Z`, the two empty-orbit polynomials are both `1+3q+24q²+(X+2Y+4Z−17)q³`. The two empty-orbit scripts check this by an affine trace of all 17 runs of triples and the intervening states. Put `Z=2u+1` and `Y=5u+s+2`. The common empty-orbit length is `T=30u+5s+30`, and the parameter cone is `2u+26≤50s≤4u+27`. All transformed terms have `u≥9971`.

For each starting column `j`, consider every singleton at row `i`. It contributes to the desired statistic precisely when the first subsequent singleton is itself and occurs at time `T`. Track affine time and coordinates on an inclusive interval of starting rows, splitting at the integer transition boundary whenever an inequality can change sign. Three-element antichains use all three columns, and their entries advance by one row at each step until the first entry reaches its column height. A whole triple run thus advances by the minimum remaining column height. The two symbolic scripts track that process independently using antichain coordinates and order-ideal column heights. A branch inequality on `u,s` is checked by the minimum over the appropriate affine bound for `s` and the lower bound `u=9971`. The four parity classes resolve boundary floors exactly.

| Column | Qualifying starting rows for `(X,Y,Z)` | Qualifying starting rows for `(X−2,Y+3,Z−1)` |
| --- | --- | --- |
| 0 | `[6u+s+11, 6u+2s]` | `[6u+s+1, 6u+2s+8]` |
| 1 | `[2, s+1]`, `[3u+s+1, 3u+2s]` | `[2, s−6]`, `[3u+s+5, 3u+2s−3]` |
| 2 | None | None |

The respective sums are `3s−10` and `3s−6`. The numeric interval check of the first transformed member of each chain uses no symbolic region logic.

## Reproduce

Use Python 3.9 or later in this directory.

```sh
shasum -a 256 -c manifest.sha256
python3 classify.py
python3 empty-orbit.py
python3 empty-orbit-ideal.py
python3 symbolic.py
python3 ideal_symbolic.py
```

This is a written proof with exact finite and regional replays. Its classification concerns the specified shift of the column heights.
