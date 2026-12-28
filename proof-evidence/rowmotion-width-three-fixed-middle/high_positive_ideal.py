"""Replay the positive-branch separation in coordinates of Young ideals."""
from high_positive import Affine, D, M, N, ZERO, Region


def step(region, h, state):
    minimal = [j for j in range(3) if (j == 0 or region.decide(state[j-1] - state[j] - 1))
               and region.decide(h[j] - state[j] - 1)]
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


def ideal_coefficients(heights):
    levels = (0, 0, 0)
    coefficients = [0] * 4
    while True:
        minima = [
            column for column in range(3)
            if levels[column] < heights[column]
            and (column == 0 or levels[column - 1] > levels[column])
        ]
        coefficients[len(minima)] += 1
        if not minima:
            return tuple(coefficients)
        levels = tuple(
            next((levels[k] + 1 for k in minima if k >= j), 0)
            for j in range(3)
        )


def symbolic_prefix(region, heights, limit):
    levels = (ZERO, ZERO, ZERO)
    coefficients = [ZERO] * 4
    for index in range(limit):
        size, duration, levels = step(region, heights, levels)
        coefficients[size] += duration
        if size == 0:
            return tuple(coefficients), index + 1, True
    return tuple(coefficients), limit, False


def main():
    for n in range(13, 63):
        a = ideal_coefficients((3*n+9, 2*n+9, n-6))
        b = ideal_coefficients((3*n-4, 2*n+9, n+7))
        assert a != b, (n, a, b)
    print("Uncompressed ideal enumeration separates all 50 finite cases.")

    left = (N+N+N+M+3, N+N+D+1, N-M)
    right = (N+N+N-M+2, N+N+D+1, N+M+1)
    for seed_case in (True, False):
        unshifted, shifted = Region(seed_case), Region(seed_case)
        a, steps, closed = symbolic_prefix(unshifted, left, 110)
        assert closed and steps == 100
        assert a == (ZERO+1, ZERO+6, ZERO+57, Affine(24, 2, -4, -26))
        b, prefix, closed = symbolic_prefix(shifted, right, 89)
        assert not closed and prefix == 89
        assert b[2] == ZERO+58
        print("seed region" if seed_case else "larger-amplitude region",
              "complete ideal orbit", a, "ideal prefix", b,
              "inequalities", len(unshifted.conditions), len(shifted.conditions))


if __name__ == "__main__":
    main()
