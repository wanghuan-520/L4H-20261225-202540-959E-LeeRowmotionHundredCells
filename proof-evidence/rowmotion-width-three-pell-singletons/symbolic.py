"""Prove a singleton-orbit distinction on a rational region of the Pell family."""
from collections import deque
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, product


@dataclass(frozen=True)
class Affine:
    """a*u + b*s + c, where Z = 2*u + 1 and Y = 5*u + s + 2."""
    a: int
    b: int
    c: int

    def __add__(self, other):
        if isinstance(other, int):
            return Affine(self.a, self.b, self.c + other)
        return Affine(self.a + other.a, self.b + other.b, self.c + other.c)

    def __neg__(self):
        return Affine(-self.a, -self.b, -self.c)

    def __sub__(self, other):
        return self + (-other)

    def scale(self, n):
        return Affine(n * self.a, n * self.b, n * self.c)

    def __repr__(self):
        return f"({self.a}, {self.b}, {self.c})"

    def at(self, u, s):
        return self.a * u + self.b * s + self.c



ZERO = Affine(0, 0, 0)
U = Affine(1, 0, 0)
S = Affine(0, 1, 0)
MIN_U = 100000
SAMPLE = (2_915_632, 178_799)
MODULUS = 2


class Region:
    """u >= MIN_U, 50*s between 2*u+26 and 4*u+27, both parameters integral."""

    def __init__(self, residues):
        self.conditions = set()
        self.sample = tuple(x + (r - x) % MODULUS for x, r in zip(SAMPLE, residues))
        u, s = self.sample
        assert u >= MIN_U and 2*u+26 <= 50*s <= 4*u+27
        assert (u % MODULUS, s % MODULUS) == residues

    def floor_divide(self, expression, n):
        assert n > 0
        a, b = expression.a, expression.b
        assert a * MODULUS % n == b * MODULUS % n == 0, (expression, n)
        value = expression.at(*self.sample)
        assert value % 1 == 0, expression
        return Affine(Fraction(a, n), Fraction(b, n), Fraction(expression.c - value % n, n))

    def nonnegative(self, expression):
        result = expression.at(*self.sample) >= 0
        tested = expression if result else -expression - 1
        # The endpoint that minimizes the s contribution is an exact rational
        # expression in u. Its slope must point away from the lower boundary.
        slope, intercept = (2, 26) if tested.b >= 0 else (4, 27)
        a = 50 * tested.a + slope * tested.b
        c = 50 * tested.c + intercept * tested.b
        assert a >= 0 and a * MIN_U + c >= 0, (expression, result, a, c)
        self.conditions.add(tested)
        return result


@dataclass(frozen=True)
class Linear:
    """a times the variable singleton starting row, plus an affine offset."""
    a: int
    offset: Affine

    def __call__(self, row):
        return row.scale(self.a) + self.offset

    def __add__(self, other):
        if isinstance(other, Linear):
            return Linear(self.a + other.a, self.offset + other.offset)
        return Linear(self.a, self.offset + other)

    def __neg__(self):
        return Linear(-self.a, -self.offset)

    def __sub__(self, other):
        return self + (-other)


INDEX = Linear(1, ZERO)
BEGIN = Linear(0, ZERO)


def split_at(region, interval, linear):
    low, high = interval
    a, offset = linear.a, linear.offset
    if a == 0:
        return [interval]
    boundary = -region.floor_divide(offset, a) if a > 0 else region.floor_divide(offset, -a) + 1
    if region.nonnegative(boundary - low - 1) and region.nonnegative(high - boundary):
        return [(low, boundary - 1), (boundary, high)]
    return [interval]


def partition(region, interval, tests):
    result = [interval]
    for test in tests:
        result = [sub for part in result for sub in split_at(region, part, test)]
    return result


def transitions(region, heights, interval, state):
    if len(state) == 3:
        remaining = [BEGIN + heights[j] - row for row, j in state]
        tests = [condition for a, b in combinations(remaining, 2) for condition in (a - b, b - a)]
        for part in partition(region, interval, tests):
            low, _ = part
            length = remaining[0]
            for candidate in remaining[1:]:
                if region.nonnegative(length(low) - candidate(low) - 1):
                    length = candidate
            assert region.nonnegative(length(low) - 1)
            new = tuple((row + length, j) for (row, j), left in zip(state, remaining)
                        if region.nonnegative(left(low) - length(low) - 1))
            yield part, length, new
        return
    rows = [BEGIN, *(row + 1 for row, _ in state)]
    columns = [*(j + 1 for _, j in state), 0]
    candidates = [(row, j) for row, j in zip(rows, columns) if j < 3]
    tests = [row - heights[j] for row, j in candidates]
    for part in partition(region, interval, tests):
        low, _ = part
        state_after = tuple((row, j) for row, j in candidates
                            if not region.nonnegative(row(low) - heights[j]))
        yield part, BEGIN + 1, state_after


def zeros(region, interval, linear):
    for part in partition(region, interval, (linear, -linear)):
        if region.nonnegative(linear(part[0])) and region.nonnegative(-linear(part[0])):
            yield part


def find(heights, period, residues):
    region = Region(residues)
    matches = []
    processed = 0
    for column, height in enumerate(heights):
        pending = deque([((ZERO, height - 1), BEGIN, ((INDEX, column),))])
        while pending:
            interval, elapsed, state = pending.popleft()
            processed += 1
            for part, length, state_after in transitions(region, heights, interval, state):
                time = elapsed + length
                if len(state_after) == 1:
                    row, j = state_after[0]
                    if j == column:
                        for same_row in zeros(region, part, row - INDEX):
                            for same_time in zeros(region, same_row, time - period):
                                matches.append((column, *same_time))
                    continue
                for eligible in split_at(region, part, time - period):
                    if not region.nonnegative(time(eligible[0]) - period):
                        pending.append((eligible, time, state_after))
    matches.sort(key=lambda term: (term[0], term[1].at(*region.sample)))
    combined = []
    for column, start, end in matches:
        if combined and combined[-1][0] == column:
            previous_column, initial, last = combined[-1]
            assert region.nonnegative(start - last - 1)
            if region.nonnegative(last + 1 - start):
                combined[-1] = (previous_column, initial, end)
                continue
        combined.append((column, start, end))
    count = ZERO
    for _, start, end in combined:
        count += end - start + 1
    return count, combined, processed, len(region.conditions)


def main():
    x = U.scale(12) + S.scale(3) + 11
    y = U.scale(5) + S + 2
    z = U.scale(2) + 1
    period = U.scale(30) + S.scale(5) + 30
    print("minimum u", MIN_U, "region bounds: 2u+26 <= 50s <= 4u+27")
    for residues in product(range(MODULUS), repeat=2):
        first = find((x, y, z), period, residues)
        second = find((x - 2, y + 3, z - 1), period, residues)
        assert first[0] == S.scale(3) - 10
        assert second[0] == S.scale(3) - 6
        print("Pell first", residues, first)
        print("Pell shifted", residues, second)


if __name__ == "__main__":
    main()
