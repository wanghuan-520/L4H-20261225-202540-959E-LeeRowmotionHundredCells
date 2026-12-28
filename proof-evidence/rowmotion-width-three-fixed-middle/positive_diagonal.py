"""Verify separation when n=d+m on the positive Pell branch."""
from fractions import Fraction

from high_positive import Affine, D, M, N, ZERO, step as antichain_step
from high_positive_ideal import step as ideal_step
from positive_intervals import Interval, Replay


# Here p=m/3, and the first variable in an affine form is the loop index r.
REPEATS = Affine(0, -1, 4, -4)
LEFT = (Affine(0, 3, 12, 3), Affine(0, 3, 6, 1), D)
RIGHT = (Affine(0, 3, 6, 2), Affine(0, 3, 6, 1), Affine(0, 1, 6, 1))


class Region:
    def __init__(self, has_loop=False):
        self.has_loop = has_loop
        self.conditions = set()

    def decide(self, form):
        truth = form.at(0, 105, 30) >= 0
        checked = form if truth else -form-1
        assert self.has_loop or checked.n == 0
        # Each replayed loop starts at 0 <= r <= REPEATS-1.
        endpoint = REPEATS-1 if checked.n < 0 else ZERO
        d = checked.d + checked.n*endpoint.d
        p = checked.m + checked.n*endpoint.m
        c = checked.c + checked.n*endpoint.c
        ratio = Fraction(2, 7) if p >= 0 else Fraction(7, 24)
        slope = d + p*ratio
        assert slope >= 0 and slope*105+c >= 0, (form, checked)
        self.conditions.add(checked)
        return truth


def antichain_segment(region, state, length, closes=False):
    singles = 0
    for i in range(length):
        assert i == 0 or state
        singles += len(state) == 1
        _, state = antichain_step(region, LEFT, state)
    assert (not state) == closes
    return state, singles


def ideal_segment(region, state, length, closes=False):
    singles = 0
    for i in range(length):
        size, _, state = ideal_step(region, LEFT, state)
        assert (size == 0) == (closes and i == length-1)
        singles += size == 1
    return state, singles


def main():
    assert Region().decide(REPEATS-11)

    # Antichain coordinates. Column indices are zero-based.
    low = Affine(0, -3, 12, -8)
    entry, before = antichain_segment(Region(), (), 135)
    assert entry == ((ZERO,1), (low,0))
    next_entry, inside = antichain_segment(Region(True), ((N+N+N,1), (low,0)), 32)
    assert next_entry == ((N+N+N+3,1), (low,0)) and inside == 0
    _, after = antichain_segment(Region(), ((REPEATS+REPEATS+REPEATS,1), (low,0)), 159, True)
    assert before + after == 4

    # At the common middle height offset n=d+m, the shifted shape already
    # reaches five singleton antichains before its first return to empty.
    checker = Replay(Interval(D+M, D+M))
    shifted = (N+N+N-M+2, N+N+D+1, N+M+1)
    state = ()
    singles = 0
    for _ in range(20):
        singles += len(state) == 1
        _, state = antichain_step(checker, shifted, state)
        assert state
    assert singles == 5
    print("Antichain replay: four on the unshifted orbit, five before the shifted return.")

    start = (ZERO, ZERO, ZERO)
    entry, before = ideal_segment(Region(), start, 135)
    assert entry == (low+1, ZERO+1, ZERO)
    transition, inside = ideal_segment(Region(True), (low+1, N+N+N+1, ZERO), 32)
    assert transition == (low+1, N+N+N+4, ZERO) and inside == 0
    exit_state = (low+1, REPEATS+REPEATS+REPEATS+1, ZERO)
    finish, after = ideal_segment(Region(), exit_state, 159, True)
    assert finish == start and before + after == 4
    checker = Region()
    singles = 0
    for _ in range(19):
        size, _, start = ideal_step(checker, RIGHT, start)
        assert size > 0
        singles += size == 1
    assert singles == 5
    print("Ideal replay: four on the unshifted orbit, five before the shifted return.")


if __name__ == "__main__":
    main()
