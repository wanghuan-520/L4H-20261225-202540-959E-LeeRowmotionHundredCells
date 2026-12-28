"""Verify the two 3,607-cell shapes and one full-bag distinguishing statistic."""
from collections import Counter


def corner_step(w, state):
    """A minimal uncovered cell is at the boundary of its row and above."""
    next_state = []
    above = w[0]
    q = 0
    for i, width in enumerate(w):
        while q < len(state) and state[q][0] < i:
            q += 1
        uncovered = state[q][1] + 1 if q < len(state) else 0
        if uncovered < width and uncovered < above:
            next_state.append((i,uncovered))
        above = uncovered
    return tuple(next_state)


def sparse_corner_step(w, state):
    """Only the top row and the row after each antichain cell are candidates."""
    rows = [0, *(i+1 for i,_ in state)]
    columns = [*(j+1 for _,j in state), 0]
    return tuple((i,j) for i,j in zip(rows,columns) if i < len(w) and j < w[i])


def antichain_polynomial(a, b, c):
    h = (a+b+c, a+b, a)
    pairs = sum(h[i]-j-1 for i,k in ((0,1),(0,2),(1,2)) for j in range(h[k]))
    triples = sum(min(j,h[2])*(h[0]-1-j) for j in range(h[1]))
    return (1, sum(h), pairs, triples)


def ending_polynomial(w):
    # Count antichains by last column and their size.
    ending = [[0] * 4 for _ in range(3)]
    for width in w:
        for j in range(width):
            ending[j][1] += 1
            for size in (2,3):
                ending[j][size] += sum(ending[k][size-1] for k in range(j+1,3))
    return (1, *(sum(column[size] for column in ending) for size in (1,2,3)))


def empty_polynomial(w, step):
    state = step(w, ())
    counts = Counter({0: 1})
    while state:
        counts[len(state)] += 1
        state = step(w, state)
    return tuple(counts[k] for k in range(4))


def length_period_one(w, period):
    # When an orbit has exactly one singleton, that singleton is its unique
    # possible start here. Stop immediately at the first later singleton.
    matches = []
    for i, width in enumerate(w):
        for j in range(width):
            start = ((i,j),)
            state = start
            for k in range(1, period+1):
                state = sparse_corner_step(w, state)
                if len(state) == 1:
                    if k == period and state == start:
                        matches.append((i,j))
                    break
    return matches


def main():
    for a,b,c,expected in ((375,572,1338,20),(374,576,1333,24)):
        w = (3,)*a+(2,)*b+(1,)*c
        global_poly = antichain_polynomial(a,b,c)
        empty_poly = empty_polynomial(w,sparse_corner_step)
        assert global_poly == ending_polynomial(w) == (1,3607,2786017,490898375)
        assert empty_poly == empty_polynomial(w,corner_step) == (1,3,24,5662)
        matches = length_period_one(w, 5690)
        assert len(matches) == expected
        print(f"shape (3^{a},2^{b},1^{c}); height {len(w)}",flush=True)
        print("global antichain coefficients",global_poly,flush=True)
        print("empty orbit coefficients",empty_poly,flush=True)
        print("length-5690 orbits with one singleton",len(matches),flush=True)


if __name__ == "__main__":
    main()
