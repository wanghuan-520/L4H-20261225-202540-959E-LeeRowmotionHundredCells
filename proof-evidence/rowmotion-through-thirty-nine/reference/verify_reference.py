"""Recompute all short keys by two methods and both complete bags in every remaining pair."""

from collections import Counter, defaultdict
from functools import lru_cache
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

def recursive_key(w):
    """Select or skip each row, remembering the column bound on later rows."""
    @lru_cache(None)
    def go(i, cap):
        if i == len(w):
            return 1, 1, 0, 0, 0
        total, c0, c1, c2, c3 = go(i+1, cap)
        for j in range(min(w[i], cap)):
            subtot, s0, s1, s2, _ = go(i+1, j)
            total += subtot
            c1 += s0
            c2 += s1
            c3 += s2
        return total, c0, c1, c2, c3
    total, _, _, pairs, triples = go(0, w[0])
    return total, pairs, triples

def ending_key(w):
    """Accumulate antichains whose last cell is in each column."""
    width = w[0]
    all_ends = [0] * width
    one_ends = [0] * width
    two_ends = [0] * width
    triple_count = 0
    for length in w:
        sums = [sum(all_ends[j+1:]) for j in range(length)]
        pairs = [sum(one_ends[j+1:]) for j in range(length)]
        triple_count += sum(sum(two_ends[j+1:]) for j in range(length))
        for j in range(length):
            all_ends[j] += 1 + sums[j]
            one_ends[j] += 1
            two_ends[j] += pairs[j]
    return 1 + sum(all_ends), sum(two_ends), triple_count

def bag_key(bag):
    return sum(map(len,bag)), sum(o.count(2) for o in bag), sum(o.count(3) for o in bag)

HERE = Path(__file__).resolve().parent

def audit(area):
    data = json.loads((HERE / f"keys{area}-reference.json").read_text())
    assert data["area"] == area
    rows = [tuple(w) for w,k in data["keys"]]
    keys = {tuple(w): tuple(k) for w,k in data["keys"]}
    assert len(rows) == len(keys)
    count = [0]*(area+1)
    count[0] = 1
    for k in range(1,area+1):
        for j in range(k,area+1):
            count[j] += count[j-k]
    assert count[area] == len(rows)
    for w,k in keys.items():
        assert w and sum(w) == area and w[-1] > 0
        assert all(u>=v for u,v in zip(w,w[1:]))
        assert keys[conjugate(w)] == k
        assert recursive_key(w) == ending_key(w) == k
    odd = [0]*(area+1)
    odd[0] = 1
    for k in range(1,area+1,2):
        for j in range(area,k-1,-1):
            odd[j] += odd[j-k]
    self_transpose = sum(w==conjugate(w) for w in rows)
    assert self_transpose == odd[area]
    narrow = [w for w in rows if w[0]<=len(w)]
    narrow_set = set(narrow)
    assert all(w in narrow_set or conjugate(w) in narrow_set for w in rows)
    buckets = defaultdict(list)
    for w in narrow:
        buckets[keys[w]].append(w)
    hard = {(a,b) for ws in buckets.values() for a,b in combinations(ws,2) if conjugate(a)!=b}
    expected = {w for pair in hard for w in pair}
    full = {tuple(w):bag for w,bag in data["full"]}
    assert len(full)==len(data["full"]) and set(full)==expected
    for w,bag in full.items():
        assert bag_key(bag)==keys[w]
    assert all(full[a] != full[b] for a,b in hard)
    print(f"area {area}: {count[area]} legal partitions, all unique, no omissions. "
          f"{self_transpose} self-transposes agree with independent distinct odd-part count. "
          f"Every transpose has its own matching key. All {len(hard)} nontranspose pairs "
          f"and exactly their {len(full)} members were checked against complete bags.")
    print(f"narrow {len(narrow)}, buckets {len(buckets)}, "
          f"size distribution {sorted(Counter(map(len,buckets.values())).items())}")
if __name__ == "__main__":
    path = HERE / "keys39-reference.json"
    supplied = json.loads(path.read_text())
    expected = {tuple(w): tuple(key) for w,key in supplied["keys"]}
    keys1 = {w: recursive_key(w) for w in partitions(39,39)}
    keys2 = {w: ending_key(w) for w in rows(39,39) if sum(w)==39}
    assert keys1 == expected == keys2
    candidates = {tuple(w): bag for w,bag in supplied["full"]}
    assert len(candidates) == 42
    assert candidates == {w: orbits(w) for w in candidates}
    assert candidates == {w: score(w) for w in candidates}
    audit(39)
