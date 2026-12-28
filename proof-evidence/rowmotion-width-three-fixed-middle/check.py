"""Check the fixed-middle-height parameterization against the width-three census."""
from collections import Counter
from pathlib import Path


def column_vectors(row_counts):
    three, two, one = row_counts
    return three + two + one, three + two, three


def coefficients(x, y, z):
    pairs = (2*x*(y+z) + 2*y*z - y*y - 2*z*z - y - 2*z) // 2
    triples = z*(3*x*(2*y-z-1) + z*z + 3*z + 2 - 3*y*y - 3*y) // 6
    return x+y+z, pairs, triples


def shapes(t, a, d):
    assert (t+a) % 2 == 0
    return (((3*t+a+2)//2, t+d, (t-a)//2),
            ((3*t-a+2)//2, t+d, (t+a)//2))


def generate(bound):
    """The (H,K) recurrence applies the Pell unit twice and keeps H even."""
    h,k = 2,1
    while h//2 + k - 1 < bound:
        a = h//2
        minimum = max(a+2, a+k-1)
        minimum += (minimum-a) % 2
        for d in ((1+k)//2, (1-k)//2):
            for t in range(minimum, bound+1, 2):
                left,right = shapes(t,a,d)
                if sum(left) > bound:
                    break
                assert coefficients(*left) == coefficients(*right)
                assert left[0] >= left[1] >= left[2] > 0
                assert right[0] >= right[1] >= right[2] > 0
                yield left,right
        h,k = 7*h+12*k,4*h+7*k


def census(paths, bound):
    fixed = set()
    nontranspose = 0
    for path in paths:
        for line in path.read_text().splitlines():
            n,b,c,f,a,d,e,g,p,q,r,*orbits = map(int,line.split())
            if f or g:
                continue
            nontranspose += 1
            aa,bb = (column_vectors(w) for w in ((a,d,e),(p,q,r)))
            assert coefficients(*aa) == coefficients(*bb) == (n,b,c)
            if aa[1] == bb[1]:
                left,right = sorted((aa,bb), reverse=True)
                assert (left,right) not in fixed
                fixed.add((left,right))
    pairs = set(generate(bound))
    assert pairs == fixed
    by_shift = Counter(left[0] - right[0] for left,right in pairs)
    print("bound", bound, "three-column global candidates", nontranspose,
          "equal-middle cases", len(pairs), "by shift", dict(sorted(by_shift.items())))


if __name__ == "__main__":
    here = Path(__file__).resolve().parent
    names = ("poset-width-three-through-2300-witnesses.txt",
             "poset-width-three-2301-4000-witnesses.txt")
    census([here / name for name in names], 4000)
