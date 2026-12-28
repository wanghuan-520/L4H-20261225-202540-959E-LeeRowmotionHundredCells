"""Affine proof of empty-orbit separation for the fixed-middle shift of one."""
from dataclasses import dataclass


@dataclass(frozen=True)
class Form:
    """An integer affine form a*n + b*r + c."""
    a: int
    b: int
    c: int

    def __add__(self, other):
        if isinstance(other, int):
            return Form(self.a, self.b, self.c + other)
        return Form(self.a + other.a, self.b + other.b, self.c + other.c)

    def __neg__(self):
        return Form(-self.a, -self.b, -self.c)

    def __sub__(self, other):
        return self + (-other)

    def at(self, n, r=0):
        return self.a*n + self.b*r + self.c

    def substitute(self, a, b, c):
        """Substitute r = a*n + b*r + c."""
        return Form(self.a + self.b*a, self.b*b, self.c + self.b*c)


ZERO = Form(0, 0, 0)
N = Form(1, 0, 0)
MIN_N = 8
SAMPLE = 32

# For each case there is a fixed prefix, n-offset repeats of one word of
# 18 compressed transitions, and a fixed suffix.
REGIONS = {(1, 0): (22, 3, 36), (1, 1): (38, 5, 53),
           (0, 0): (51, 5, 51), (0, 1): (69, 7, 68)}
EXPECTED = {
    (0, 0): ((0,0,1),(0,0,8),(0,12,3),(4,2,0)),
    (0, 1): ((0,0,1),(0,0,7),(0,12,5),(4,2,-1)),
    (1, 0): ((0,0,1),(0,0,6),(0,12,-1),(4,0,2)),
    (1, 1): ((0,0,1),(0,0,7),(0,12,-3),(4,0,3)),
}


def heights(n, d, shift):
    return n+n+n+3-shift, n+n+1+d, n+shift


def advance_numeric(h, state):
    if len(state) == 3:
        length = min(h[j] - row for row, j in state)
        return length, tuple((row+length,j) for row,j in state if row+length<h[j])
    rows = [0, *(row+1 for row,_ in state)]
    cols = [*(j+1 for _,j in state),0]
    return 1, tuple((row,j) for row,j in zip(rows,cols) if j<3 and row<h[j])


def numeric_trace(h):
    trace = []
    state = ()
    while True:
        length, successor = advance_numeric(h, state)
        trace.append((state,length))
        if not successor:
            return trace
        state = successor


class Region:
    def __init__(self, offset=None):
        self.offset = offset
        self.conditions = set()

    def decide(self, expr):
        truth = expr.at(SAMPLE) >= 0
        checked = expr if truth else -expr - 1
        if self.offset is None:
            assert checked.b == 0
        elif checked.b < 0:
            checked = checked.substitute(1, 0, -self.offset-1)
        assert checked.a >= 0 and checked.at(MIN_N) >= 0, (expr, checked)
        self.conditions.add(expr)
        return truth


def step(region, h, state):
    if len(state) == 3:
        gaps = tuple(h[j]-row for row,j in state)
        length = gaps[0]
        for gap in gaps[1:]:
            if region.decide(length-gap-1):
                length = gap
        assert region.decide(length-1)
        return length, tuple((row+length,j) for row,j in state
                             if region.decide(h[j]-row-length-1))
    rows = [ZERO, *(row+1 for row,_ in state)]
    cols = [*(j+1 for _,j in state),0]
    return ZERO+1, tuple((row,j) for row,j in zip(rows,cols)
                         if j<3 and region.decide(h[j]-row-1))


def segment(region, h, state, steps):
    counts = [ZERO] * 4
    for i in range(steps):
        assert i == 0 or state
        length, successor = step(region, h, state)
        counts[len(state)] += length
        state = successor
    return state, counts


def infer_entry(d, shift, prefix):
    left = numeric_trace(heights(SAMPLE,d,shift))
    right = numeric_trace(heights(SAMPLE+1,d,shift))
    initial = left[prefix][0]
    next_n = right[prefix][0]
    next_r = left[prefix+18][0]
    result = []
    for (i,j),(k,l),(p,q) in zip(initial,next_n,next_r):
        assert j == l == q
        a,b = k-i,p-i
        result.append((Form(a,b,i-a*SAMPLE),j))
    assert len(result) == len(initial) == len(next_n) == len(next_r)
    return tuple(result)


def sum_coefficients(prefix, loop, suffix, offset):
    """Sum loop forms over r = 0, ..., n-offset-1 and add the fixed segments."""
    total = []
    for before, each, after in zip(prefix,loop,suffix):
        edge = before + after
        assert edge.b == 0
        doubled = (2*each.a + each.b,
                   2*edge.a + 2*each.c - 2*each.a*offset - each.b*(2*offset+1),
                   2*edge.c - 2*each.c*offset + each.b*offset*(offset+1))
        assert all(c % 2 == 0 for c in doubled)
        total.append(tuple(c//2 for c in doubled))
    return tuple(total)


def trace_symbolic(d, shift):
    prefix, offset, suffix = REGIONS[d,shift]
    h = heights(N,d,shift)
    entry = infer_entry(d,shift,prefix)
    before = Region()
    mid, counts_prefix = segment(before,h,(),prefix)
    assert mid == tuple((row.substitute(0,0,0),j) for row,j in entry)
    loop = Region(offset)
    next_entry, counts_loop = segment(loop,h,entry,18)
    assert next_entry == tuple((row.substitute(0,1,1),j) for row,j in entry)
    assert counts_loop[0] == counts_loop[1] == ZERO
    after = Region()
    exit_state = tuple((row.substitute(1,0,-offset),j) for row,j in entry)
    final, counts_suffix = segment(after,h,exit_state,suffix)
    assert not final
    coefficients = sum_coefficients(counts_prefix,counts_loop,counts_suffix,offset)
    assert coefficients == EXPECTED[d,shift]
    return coefficients, tuple(len(r.conditions) for r in (before,loop,after))


def main():
    for n in range(1, MIN_N):
        for d in (0,1):
            singles = [sum(len(state)==1 for state,_ in numeric_trace(heights(n,d,side)))
                       for side in (0,1)]
            assert singles[0] != singles[1], (n,d,singles)
    print("All 14 small pairs have different empty-orbit singleton counts.")
    for d in (0, 1):
        for shift in (0, 1):
            value, checks = trace_symbolic(d,shift)
            print("d, shifted", d,shift,"n ≥",MIN_N,"empty orbit coefficients in n",value,
                  "distinct affine inequalities by segment",checks)


if __name__ == "__main__":
    main()
