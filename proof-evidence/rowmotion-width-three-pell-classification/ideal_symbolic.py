"""Independently replay singleton returns using the three order-ideal heights."""
from collections import deque
from itertools import combinations, product

from symbolic import BEGIN, INDEX, MIN_U, MODULUS, S, U, ZERO, Region, partition, split_at, zeros


def update_ideal(region, interval, heights, ideal):
    """Return the next generated ideal or a run of uniform growth."""
    gaps = [BEGIN + height - level for height, level in zip(heights, ideal)]
    drops = [ideal[i - 1] - ideal[i] for i in (1, 2)]
    for part in partition(region, interval, [condition - 1 for condition in (*gaps, *drops)]):
        low = part[0]
        minimal = [j for j in range(3)
                   if region.nonnegative(gaps[j](low) - 1)
                   and (j == 0 or region.nonnegative(drops[j - 1](low) - 1))]
        if len(minimal) == 3:
            comparisons = [test for a, b in combinations(gaps, 2) for test in (a - b, b - a)]
            for subinterval in partition(region, part, comparisons):
                start = subinterval[0]
                shortest = gaps[0]
                for gap in gaps[1:]:
                    if region.nonnegative(shortest(start) - gap(start) - 1):
                        shortest = gap
                assert region.nonnegative(shortest(start) - 1)
                yield subinterval, shortest, tuple(level + shortest for level in ideal), None
        else:
            new = []
            for column in range(3):
                first = next((j for j in minimal if j >= column), None)
                new.append(BEGIN if first is None else ideal[first] + 1)
            singleton = (ideal[minimal[0]], minimal[0]) if len(minimal) == 1 else None
            yield part, BEGIN + 1, tuple(new), singleton


def find(heights, period, residues):
    region = Region(residues)
    matches = []
    steps = 0
    for column, height in enumerate(heights):
        init = tuple(INDEX + 1 if j <= column else BEGIN for j in range(3))
        work = deque([((ZERO, height - 1), BEGIN, init)])
        while work:
            interval, elapsed, ideal = work.popleft()
            steps += 1
            for part, length, after, singleton in update_ideal(region, interval, heights, ideal):
                time = elapsed + length
                if singleton is not None:
                    row, j = singleton
                    if column == j:
                        for return_time in zeros(region, part, time - period):
                            for return_row in zeros(region, return_time, row - INDEX):
                                matches.append((column, *return_row))
                    continue
                for active in split_at(region, part, time - period):
                    if not region.nonnegative(time(active[0]) - period):
                        work.append((active, time, after))
    matches.sort(key=lambda term: (term[0], term[1].at(*region.sample)))
    combined = []
    for column, start, end in matches:
        if combined and combined[-1][0] == column:
            previous_column, initial, last = combined[-1]
            assert region.nonnegative(start - last - 1)
            if region.nonnegative(last + 1 - start):
                combined[-1] = previous_column, initial, end
                continue
        combined.append((column, start, end))
    count = ZERO
    for _, start, end in combined:
        count += end - start + 1
    return count, combined, steps, len(region.conditions)


def main():
    x = U.scale(12) + S.scale(3) + 11
    y = U.scale(5) + S + 2
    z = U.scale(2) + 1
    period = U.scale(30) + S.scale(5) + 30
    expected = [
        [(0, U.scale(6) + S + 11, U.scale(6) + S.scale(2)),
         (1, ZERO + 2, S + 1),
         (1, U.scale(3) + S + 1, U.scale(3) + S.scale(2))],
        [(0, U.scale(6) + S + 1, U.scale(6) + S.scale(2) + 8),
         (1, ZERO + 2, S - 6),
         (1, U.scale(3) + S + 5, U.scale(3) + S.scale(2) - 3)],
    ]
    print("minimum u", MIN_U, "region bounds: 2u+26 <= 50s <= 4u+27")
    for residues in product(range(MODULUS), repeat=2):
        for index, heights in enumerate(((x, y, z), (x - 2, y + 3, z - 1))):
            count, matches, steps, conditions = find(heights, period, residues)
            assert count == S.scale(3) - (10 - 4 * index)
            assert matches == expected[index]
            print("shape", index, "parities", residues, "count coefficients", count,
                  "processed", steps, "distinct inequalities", conditions)


if __name__ == "__main__":
    main()
