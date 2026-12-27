"""Recompute rowmotion using explicit cell sets and exact integer coordinates."""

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

def verify():
    from collections import Counter
    import json
    from pathlib import Path

    data = json.loads(Path(__file__).with_name("rows25-reference.json").read_text())
    expected = {tuple(row): bag for row, bag in data}
    computed = {row: score(row) for row in rows(25, 25) if sum(row) == 25}
    assert len(data) == len(expected)
    assert computed == expected
    print("The set-based implementation matches every supplied orbit bag.")
    print(dict(sorted(Counter(map(sum, computed)).items())))


if __name__ == "__main__":
    verify()
