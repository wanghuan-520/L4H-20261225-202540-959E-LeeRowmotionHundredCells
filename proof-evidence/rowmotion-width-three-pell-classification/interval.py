"""Exact affine interval search for singleton-only orbits in three columns."""
from collections import deque
from dataclasses import dataclass
from itertools import combinations


@dataclass(frozen=True)
class Linear:
    slope: int
    offset: int

    def __call__(self, index):
        return self.slope * index + self.offset

    def __add__(self, other):
        if isinstance(other, int):
            return Linear(self.slope, self.offset + other)
        return Linear(self.slope + other.slope, self.offset + other.offset)

    def __sub__(self, other):
        if isinstance(other, int):
            return Linear(self.slope, self.offset - other)
        return Linear(self.slope - other.slope, self.offset - other.offset)


INDEX = Linear(1, 0)
ZERO = Linear(0, 0)


def pieces(interval, linear):
    """Split an inclusive integer interval where linear changes from negative to nonnegative."""
    low, high = interval
    a, b = linear.slope, linear.offset
    if a == 0:
        return [interval]
    boundary = -(b // a) if a > 0 else b // -a + 1
    if low < boundary <= high:
        return [(low, boundary - 1), (boundary, high)]
    return [interval]


def split_all(interval, tests):
    parts = [interval]
    for test in tests:
        parts = [piece for part in parts for piece in pieces(part, test)]
    return parts


def transitions(heights, interval, state):
    if len(state) == 3:
        remains = [(ZERO + heights[j]) - row for row, j in state]
        tests = [test for a, b in combinations(remains, 2) for test in (a - b, b - a)]
        for part in split_all(interval, tests):
            low, _ = part
            length = min(remains, key=lambda x: x(low))
            new = tuple((row + length, j) for (row, j), remains_j in zip(state, remains)
                        if remains_j(low) > length(low))
            yield part, length, new
        return
    rows = [ZERO, *(row + 1 for row, _ in state)]
    cols = [*(j + 1 for _, j in state), 0]
    candidates = [(row, j) for row, j in zip(rows, cols) if j < 3]
    tests = [row - heights[j] for row, j in candidates]
    for part in split_all(interval, tests):
        low, _ = part
        new = tuple((row, j) for row, j in candidates if row(low) < heights[j])
        yield part, ZERO + 1, new


def equalities(interval, left, right):
    for part in split_all(interval, [left, right]):
        low, _ = part
        if left(low) >= 0 and right(low) >= 0:
            yield part


def find(heights, period):
    matches = []
    processed = 0
    for column, height in enumerate(heights):
        pending = deque([((0, height - 1), ZERO, ((INDEX, column),))])
        while pending:
            interval, elapsed, state = pending.popleft()
            processed += 1
            for part, length, state2 in transitions(heights, interval, state):
                time = elapsed + length
                if len(state2) == 1:
                    row, j = state2[0]
                    if j == column:
                        for same_row in equalities(part, row - INDEX, INDEX - row):
                            for same_time in equalities(same_row, time - period, (ZERO + period) - time):
                                matches.append((column, *same_time))
                    continue
                for eligible in pieces(part, time - period):
                    if time(eligible[0]) < period:
                        pending.append((eligible, time, state2))
    matches.sort()
    assert all(a[0] != b[0] or a[2] < b[1] for a, b in zip(matches, matches[1:]))
    return sum(end - start + 1 for _, start, end in matches), matches, processed


def main():
    d, z = 3115, 375
    for _ in range(4):
        y = (17 * z - 20 + d) // 10
        x = (6 * y - 3 * z + 13) // 2
        period = x + 2 * y + 4 * z + 11
        print("area", x+y+z, "period", period, flush=True)
        for shape in ((x, y, z), (x - 2, y + 3, z - 1)):
            print(shape, find(shape, period), flush=True)
        d, z = 7775 * d + 64584 * z, 936 * d + 7775 * z


if __name__ == "__main__":
    main()
