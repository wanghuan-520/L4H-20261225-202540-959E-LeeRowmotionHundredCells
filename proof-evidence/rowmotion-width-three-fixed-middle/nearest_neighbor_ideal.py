"""Verify the same singleton counts using ideal column heights."""
import nearest_neighbor as helper
from nearest_neighbor import EXPECTED, MIN_N, N, REGIONS, SAMPLE, ZERO, Form, Region, heights, sum_coefficients


def step(region, h, state):
    minimal = [j for j in range(3) if region.decide(h[j] - state[j] - 1)
               and (j == 0 or region.decide(state[j-1] - state[j] - 1))]
    if len(minimal) == 3:
        gaps = [hh - level for hh,level in zip(h,state)]
        length = gaps[0]
        for gap in gaps[1:]:
            if region.decide(length - gap - 1):
                length = gap
        assert region.decide(length - 1)
        return 3, length, tuple(level+length for level in state)
    out = tuple(next((state[k]+1 for k in minimal if k>=j),ZERO) for j in range(3))
    return len(minimal), ZERO+1, out


def discover(shape, stop):
    state = (0,0,0)
    h = heights(*shape)
    for _ in range(stop):
        cols = [j for j in range(3) if h[j]>state[j] and (j==0 or state[j-1]>state[j])]
        if len(cols)==3:
            advance = min(a-b for a,b in zip(h,state))
            state = tuple(i+advance for i in state)
        else:
            state = tuple(next((state[k]+1 for k in cols if k>=j),0) for j in range(3))
    return state


def segment(region, h, state, steps, may_end=False):
    counts = [ZERO] * 4
    for i in range(steps):
        size, length, state = step(region,h,state)
        if size == 0:
            assert may_end and i == steps-1
        counts[size] += length
    return state,counts


def verify(d, side):
    prefix, offset, suffix = REGIONS[d,side]
    h = heights(N,d,side)
    values = [discover((SAMPLE+i,d,side),prefix+18*j) for i,j in ((0,0),(1,0),(0,1))]
    entry = tuple(Form(b-a,c-a,a-(b-a)*SAMPLE) for a,b,c in zip(*values))
    before, loop, after = Region(), Region(offset), Region()
    middle, begin_counts = segment(before,h,(ZERO,ZERO,ZERO),prefix)
    assert middle == tuple(x.substitute(0,0,0) for x in entry)
    next_loop, loop_counts = segment(loop,h,entry,18)
    assert next_loop == tuple(x.substitute(0,1,1) for x in entry)
    assert loop_counts[0] == loop_counts[1] == ZERO
    out, end_counts = segment(after,h,tuple(x.substitute(1,0,-offset) for x in entry),suffix,may_end=True)
    assert out == (ZERO,ZERO,ZERO)
    coefficients = sum_coefficients(begin_counts,loop_counts,end_counts,offset)
    assert coefficients == EXPECTED[d,side]
    return coefficients, tuple(len(r.conditions) for r in (before,loop,after))


def verify_small():
    for n in range(1,MIN_N):
        for d in (0,1):
            counts = []
            for side in (0,1):
                h = heights(n,d,side)
                state = (0,0,0)
                singletons=0
                while True:
                    cols = [j for j in range(3) if h[j]>state[j] and (j==0 or state[j-1]>state[j])]
                    if not cols:
                        break
                    singletons += len(cols)==1
                    state = tuple(next((state[k]+1 for k in cols if k>=j),0) for j in range(3))
                direct = sum(len(s)==1 for s,_ in helper.numeric_trace(h))
                assert singletons==direct
                counts.append(singletons)
            assert counts[0]!=counts[1]


if __name__ == "__main__":
    verify_small()
    print("Uncompressed ideal enumeration agrees on all 14 small pairs.")
    for d in (0,1):
        for side in (0,1):
            print("d, shifted", d, side,"empty orbit coefficients and affine checks",verify(d,side))
