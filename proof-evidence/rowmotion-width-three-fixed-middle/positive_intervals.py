"""Certify empty-orbit separation for positive Pell parameters above d+3m-1."""
from dataclasses import dataclass
from fractions import Fraction
from typing import Optional

from high_positive import Affine, D, M, N, ZERO, step as antichain_step
from high_positive_ideal import step as ideal_step


@dataclass(frozen=True)
class Interval:
    lower: Affine
    upper: Optional[Affine]

    def certify(self, form):
        # n ranges from lower to upper, whose coefficients of n are zero.
        if form.n > 0:
            extreme = self.lower
        elif form.n < 0:
            assert self.upper is not None
            extreme = self.upper
        else:
            extreme = ZERO
        d = form.d + form.n * extreme.d
        m = form.m + form.n * extreme.m
        c = form.c + form.n * extreme.c
        # Substitute the worst endpoint of 6d/7 <= m <= 7d/8.
        ratio = Fraction(6, 7) if m >= 0 else Fraction(7, 8)
        slope = d + m * ratio
        assert slope >= 0 and slope * 105 + c >= 0, (self, form)


class Replay:
    def __init__(self, interval):
        self.interval = interval
        self.checked = set()
        self.sample = (interval.lower.at(0, 105, 90), 105, 90)

    def decide(self, form):
        truth = form.at(*self.sample) >= 0
        validated = form if truth else -form - 1
        if validated not in self.checked:
            self.interval.certify(validated)
            self.checked.add(validated)
        return truth


def antichain_count(replay, heights, stop):
    state = ()
    coefficients = [ZERO] * 4
    for i in range(1, 111):
        length, after = antichain_step(replay, heights, state)
        coefficients[len(state)] += length
        if not after or (stop is not None and coefficients[2] == stop):
            return i, not after, tuple(coefficients)
        state = after
    raise AssertionError("Antichain replay did not reach its endpoint")


def ideal_count(replay, heights, stop):
    levels = (ZERO, ZERO, ZERO)
    coefficients = [ZERO] * 4
    for i in range(1, 111):
        size, length, levels = ideal_step(replay, heights, levels)
        coefficients[size] += length
        if size == 0 or (stop is not None and coefficients[2] == stop):
            return i, size == 0, tuple(coefficients)
    raise AssertionError("Ideal replay did not reach its endpoint")


def main():
    lower = D+M+M+M-1
    left = (N+N+N+M+3, N+N+D+1, N-M)
    right = (N+N+N-M+2, N+N+D+1, N+M+1)
    expected = (ZERO+1, ZERO+6, ZERO+57, Affine(24, 2, -4, -26))
    for replay in (antichain_count, ideal_count):
        assert replay(Replay(Interval(lower, None)), left, None) == (100, True, expected)

    first = Affine(0, 3, 1, 0)
    second = Affine(0, 5, 1, 0)
    third = Affine(0, 7, 1, 0)
    regions = (
        (first-1, 42, True),
        (first, 35, True),
        (first+1, 58, False),
        (first+2, 58, False),
        (second-2, 58, False),
        (second-1, 47, True),
        (second, 58, False),
        (second+1, 58, False),
        (third-3, 58, False),
        (third-2, 58, False),
        (third-1, 58, False),
        (third, 58, False),
        (None, 58, False),
    )
    for upper, count, closes in regions:
        interval = Interval(lower, upper)
        if upper is not None:
            interval.certify(upper - lower)
        for replay in (antichain_count, ideal_count):
            checker = Replay(interval)
            steps, observed_close, coefficients = replay(checker, right, None if closes else ZERO+58)
            assert observed_close == closes and coefficients[2] == ZERO+count
            print(replay.__name__, interval, "transitions", steps,
                  "closed", closes, "pairs counted", count, "inequalities", len(checker.checked))
        if upper is not None:
            lower = upper+1


if __name__ == "__main__":
    main()
