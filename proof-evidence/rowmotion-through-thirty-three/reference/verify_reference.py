"""Independently recompute complete orbit bags by bit sets and by explicit cell sets."""

from collections import Counter, defaultdict
from itertools import combinations
import json
from pathlib import Path

def partitions(area, cap):
    if area == 0:
        yield ()
    else:
        for width in range(1, min(cap, area) + 1):
            for tail in partitions(area - width, width):
                yield (width, *tail)

def conjugate(rows):
    return tuple(sum(row > column for row in rows) for column in range(rows[0]))

def orbits(rows):
    cells = {(i, j): 1 << label for label, (i, j) in enumerate(
        (i, j) for i, width in enumerate(rows) for j in range(width)
    )}
    downsets = {}
    lowers = {}
    for (i, j), cell in cells.items():
        downsets[cell] = sum(cells[i0, j0] for i0 in range(i + 1) for j0 in range(j + 1))
        lowers[cell] = cells.get((i - 1, j), 0) | cells.get((i, j - 1), 0)
    full = sum(cells.values())

    def antichains(i, col):
        if i == len(rows):
            yield 0
            return
        yield from antichains(i + 1, col)
        for j in range(min(col, rows[i])):
            for tail in antichains(i + 1, j):
                yield cells[i, j] | tail

    remaining = set(antichains(0, rows[0]))
    seen = set()
    signature = []
    while remaining:
        a = first = next(iter(remaining))
        orbit_sizes = []
        while a not in seen:
            remaining.remove(a)
            seen.add(a)
            orbit_sizes.append(bin(a).count('1'))
            ideal = 0
            while a:
                cell = a & -a
                a ^= cell
                ideal |= downsets[cell]
            complement = full ^ ideal
            a = sum(cell for cell, lower in lowers.items()
                    if complement & cell and not complement & lower)
        assert a == first
        signature.append(sorted(orbit_sizes))
    return sorted(signature)

def short_key(signature):
    return (sum(map(len, signature)),
            sum(orbit.count(2) for orbit in signature),
            sum(orbit.count(3) for orbit in signature))

def empty_orbit(signature):
    return next(orbit for orbit in signature if 0 in orbit)

def measure(area, all_rows):
    buckets = defaultdict(list)
    signatures = defaultdict(list)
    for rows, signature in all_rows:
        if rows[0] <= len(rows):
            buckets[short_key(signature)].append((rows, signature))
        signatures[tuple(map(tuple, signature))].append(rows)
    collisions = [
        (a, b) for rows in signatures.values() for a, b in combinations(rows, 2)
        if conjugate(a) != b
    ]
    print(f"area {area}: total {len(all_rows)}, narrow {sum(map(len, buckets.values()))}, "
          f"keys {len(buckets)}, bucket sizes {dict(sorted(Counter(map(len, buckets.values())).items()))}")
    pairs = [(key, left, right) for key, bucket in buckets.items()
             for left, right in combinations(bucket, 2)]
    print(f"equal short keys: {len(pairs)}")
    pairs = [(key, left, right) for key, left, right in pairs if conjugate(left[0]) != right[0]]
    print(f"after transpose: {len(pairs)}")
    filters = [("length", len), ("ones", lambda orbit: orbit.count(1)),
               ("pairs", lambda orbit: orbit.count(2)), ("triples", lambda orbit: orbit.count(3))]
    for name, value in filters:
        before = pairs
        pairs = [(key, left, right) for key, left, right in pairs
                 if value(empty_orbit(left[1])) == value(empty_orbit(right[1]))]
        print(f"after empty orbit {name}: {len(pairs)}")
        for key, left, right in before:
            if (key, left, right) not in pairs:
                print("distinguished", key, left[0], right[0],
                      value(empty_orbit(left[1])), value(empty_orbit(right[1])))
    for key, left, right in pairs:
        print("remaining", key, left, right)
    print(f"nontranspose equal full orbit bags: {len(collisions)}")
    for a, b in collisions:
        print("collision", a, b)

def rows(k,n):
    yield ()
    for i in range(1,min(k,n)+1):
        for tail in rows(i,n-i):
            yield (i,*tail)

def score(w):
    V = [(i,j) for i,m in enumerate(w) for j in range(m)]
    lower = lambda a,b: a[0]<=b[0] and a[1]<=b[1]
    def antichains(row, cap):
        if row == len(w):
            yield frozenset()
            return
        yield from antichains(row+1, cap)
        for j in range(min(w[row],cap)):
            for a in antichains(row+1,j):
                yield a | {(row,j)}
    A = list(antichains(0,w[0] if w else 0))
    def step(a):
        r=[x for x in V if not any(lower(x,y) for y in a)]
        return frozenset(x for x in r if not any(y!=x and lower(y,x) for y in r))
    seen=set(); out=[]
    for a in A:
        if a in seen: continue
        component=set()
        b=a
        while b not in component:
            component.add(b)
            seen.add(b)
            b=step(b)
        assert b==a
        out.append(sorted(map(len,component)))
    return sorted(out)
if __name__ == "__main__":
    supplied = json.loads(Path(__file__).with_name("rows33-reference.json").read_text())
    expected = {tuple(w): bag for w, bag in supplied}
    bitwise = {w: orbits(w) for w in partitions(33, 33)}
    cellwise = {w: score(w) for w in rows(33, 33) if sum(w) == 33}
    assert len(supplied) == len(expected) == 10143
    assert bitwise == cellwise == expected
    print("Both independent methods agree on all 10,143 orbit bags.")
    print("distinct bags", len({tuple(map(tuple, b)) for b in bitwise.values()}))
    measure(33, list(bitwise.items()))
