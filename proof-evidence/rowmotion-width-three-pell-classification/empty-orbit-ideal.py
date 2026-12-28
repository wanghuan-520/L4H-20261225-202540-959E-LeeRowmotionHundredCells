"""Verify the Pell-family empty orbit using order ideals and affine bounds."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction


@dataclass(frozen=True)
class Form:
    coefficients: tuple = (0, 0, 0, 0)

    def __add__(self, other):
        return Form(tuple(a + b for a, b in zip(self.coefficients, other.coefficients)))

    def __sub__(self, other):
        return Form(tuple(a - b for a, b in zip(self.coefficients, other.coefficients)))

    def at(self, x, y, z):
        a, b, c, d = self.coefficients
        return a * x + b * y + c * z + d

    def extrema_vertices_and_rays(self):
        a, b, c, d = self.coefficients
        slopes = tuple((3 * a + b) * t + c - Fraction(3 * a, 2)
                       for t in (Fraction(63, 25), Fraction(127, 50)))
        vertices = tuple(375 * slope + Fraction(13 * a, 2) + d
                         for slope in slopes)
        return vertices, slopes

    def nonnegative(self):
        vertices, slopes = self.extrema_vertices_and_rays()
        return min(vertices) >= 0 and min(slopes) >= 0

    def positive(self):
        vertices, slopes = self.extrema_vertices_and_rays()
        if min(vertices) > 0 and min(slopes) >= 0:
            return True
        if max(vertices) <= 0 and max(slopes) <= 0:
            return False
        raise AssertionError(f"Uncertified sign over the entire region: {self}")


ZERO = Form()
ONE = Form((0, 0, 0, 1))


def minimum_complement(ideal, heights):
    return tuple(j for j in range(3)
                 if (heights[j] - ideal[j]).positive()
                 and (j == 0 or (ideal[j - 1] - ideal[j]).positive()))


def next_ideal(ideal, minimal):
    result = []
    for j in range(3):
        above = next((k for k in minimal if k >= j), None)
        result.append(ZERO if above is None else ideal[above] + ONE)
    return tuple(result)


def orbit(heights):
    ideal = (ZERO, ZERO, ZERO)
    counts = [ZERO for _ in range(4)]
    seen = {ideal}
    triple_runs = []
    short_sizes = []
    for _ in range(46):
        minimal = minimum_complement(ideal, heights)
        size = len(minimal)
        if size == 3:
            gaps = tuple(height - level for height, level in zip(heights, ideal))
            length = next(gap for gap in gaps
                          if all((other - gap).nonnegative() for other in gaps))
            assert length.positive()
            triple_runs.append(length)
            counts[3] += length
            ideal = tuple(level + length for level in ideal)
        else:
            counts[size] += ONE
            short_sizes.append(size)
            ideal = next_ideal(ideal, minimal)
        if ideal == (ZERO, ZERO, ZERO):
            assert size == 0
            assert ideal in seen
            return counts, triple_runs, short_sizes
        assert ideal not in seen
        seen.add(ideal)
    raise AssertionError("Compressed orbit did not return to empty")


def main():
    left = (Form((1, 0, 0, 0)), Form((0, 1, 0, 0)), Form((0, 0, 1, 0)))
    right = (Form((1, 0, 0, -2)), Form((0, 1, 0, 3)), Form((0, 0, 1, -1)))
    expected = [ONE, Form((0, 0, 0, 3)), Form((0, 0, 0, 24)), Form((1, 2, 4, -17))]
    expected_left = (375, 375, 194, 375, 375, 375, 206, 375, 362,
                     375, 207, 374, 375, 375, 194, 375, 375)
    for side, heights in (("left", left), ("right", right)):
        counts, triple_runs, short_sizes = orbit(heights)
        assert counts == expected
        assert Counter(short_sizes) == Counter({0: 1, 1: 3, 2: 24})
        assert len(triple_runs) == 17
        print(side, "verified", len(triple_runs), "triple runs and", len(short_sizes),
              "short states over the entire region")
        at_seed = tuple(run.at(2285, 947, 375) for run in triple_runs)
        if side == "left":
            assert at_seed == expected_left
        print("  Seed run lengths:", at_seed)
        print("  Seed coefficients:", tuple(value.at(2285, 947, 375) for value in counts))


if __name__ == "__main__":
    main()
