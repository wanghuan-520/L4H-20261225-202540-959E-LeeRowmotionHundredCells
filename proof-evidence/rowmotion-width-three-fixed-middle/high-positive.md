# Separation for larger positive Pell parameters in a high-height region

In the equal-middle parameterization write the odd amplitude as `a=2m+1` and write `t=2n+1`. The two height lists become `(3n+m+3,2n+d+1,n−m)` and `(3n−m+2,2n+d+1,n+m+1)`. Take the positive choice `d=(1+k)/2` and an amplitude at least 13. At amplitude 13 the empty orbit distinguishes all admissible positive-branch pairs. At larger amplitudes the argument applies when `n≥8d`.

For the first larger Pell amplitude, `(m,d)=(6,8)`. All subsequent positive-branch values satisfy `d≥105` and `6d/7≤m≤7d/8`. The lower ratio is equivalent to `7a≥6k+13`. The difference of squares is `3(k−209)(k+1)/4`, nonnegative for `k≥209`. For the upper ratio, `8a≤7k+15` follows since `(7k+15)²−16(3k²+1)=k²+210k+209` is positive.

The unshifted empty orbit has exactly 57 two-element antichains and returns to empty after 100 compressed transitions. Its polynomial is
`1+6q+57q²+(24n+2d−4m−26)q³`.
The shifted empty orbit already has 58 two-element antichains after 90 compressed transitions, with no return to empty among those transitions. The affine replay checks both cases throughout their respective regions. For an affine inequality, first substitute `n=8d` because the coefficient of `n` is nonnegative, then choose the minimizing endpoint for `m` and check the resulting lower bound at `d=105`. For amplitude 13, use the fixed values `m=6,d=8` and the lower bound `n=63`. The 50 remaining admissible values `13≤n≤62` are checked by direct compressed replays.

Run `python3 high_positive.py` to replay the branch checks. The argument leaves the negative branch and smaller values of `n` at amplitudes greater than 13 open.

## Refined positive-branch region

For all larger positive Pell amplitudes, `positive_intervals.py` extends the result to `n≥d+3m−1`. The unshifted empty orbit still has the stated complete polynomial. Put `b_j=jd+m`. The shifted empty orbit is separated on the successive integer intervals below.

| Lower endpoint | Upper endpoint | Shifted two-element count |
|---|---|---|
| d+3m−1 | b₃−1 | exactly 42 |
| b₃ | b₃ | exactly 35 |
| b₃+1 | b₃+1 | at least 58 |
| b₃+2 | b₃+2 | at least 58 |
| b₃+3 | b₅−2 | at least 58 |
| b₅−1 | b₅−1 | exactly 47 |
| b₅ | b₅ | at least 58 |
| b₅+1 | b₅+1 | at least 58 |
| b₅+2 | b₇−3 | at least 58 |
| b₇−2 | b₇−2 | at least 58 |
| b₇−1 | b₇−1 | at least 58 |
| b₇ | b₇ | at least 58 |
| b₇+1 | unbounded | at least 58 |

All intervals have nonnegative length throughout the region `d≥105, 6d/7≤m≤7d/8`. Every lower endpoint except the first follows from the preceding upper endpoint by adding one. The two programs evaluate the branch conditions throughout these intervals using integer affine inequalities. The endpoint choice in `n` minimizes each condition; then the sign of the remaining coefficient of `m` determines its minimizing ratio to `d`. Finally the slope and endpoint at `d=105` prove the inequality for larger `d`.

`high_positive_ideal.py` independently verifies the original positive region and the 50 finite amplitude-13 cases from rowmotion on order ideals. The extended interval script uses both that successor and the antichain successor and obtains the same decisive counts in each region.

Smaller positive-branch parameters with `n<d+3m−1` at amplitude at least 181 and all negative-branch parameters beyond amplitude one remain to be addressed.
