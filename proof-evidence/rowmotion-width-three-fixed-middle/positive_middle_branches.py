"""Prove the lower positive region via branching affine inequalities."""
from collections import deque
from math import gcd

from high_positive import Affine, D, M, N, ZERO
from positive_intervals import Interval, Replay as IntervalReplay, antichain_count, ideal_count


def normalize(form):
    # For integer arguments, divide out the gcd of variable coefficients.
    # The new constant is rounded down, yielding an equivalent inequality.
    *variables, constant = form
    factor = gcd(*variables)
    if factor:
        return (*[x//factor for x in variables], constant//factor)
    return (*variables, 0 if constant >= 0 else -1)


def eliminate(forms):
    # Combine each positive and negative occurrence of the first variable
    # with nonnegative multipliers to obtain valid necessary conditions.
    positive, negative, zero = [], [], set()
    for x, *rest in forms:
        if x > 0:
            positive.append((x, rest))
        elif x < 0:
            negative.append((x, rest))
        else:
            zero.add(normalize(rest))
    for p, left in positive:
        for q, right in negative:
            zero.add(normalize(tuple(-q*a+p*b for a,b in zip(left,right))))
    return zero


def possibly_feasible(conditions):
    forms = {normalize((f.n, f.m, f.d, f.c)) for f in conditions}
    for dimension in (3, 2, 1):
        if (*[0]*dimension, -1) in forms:
            return False
        forms = eliminate(forms)
    return (-1,) not in forms


class Branch(Exception):
    def __init__(self, expression):
        self.expression = expression


class Replay:
    def __init__(self, conditions):
        self.conditions = set(conditions)

    def decide(self, expression):
        negative = -expression-1
        if expression in self.conditions:
            return True
        if negative in self.conditions:
            return False
        yes = possibly_feasible(self.conditions | {expression})
        no = possibly_feasible(self.conditions | {negative})
        if yes and no:
            raise Branch(expression)
        assert yes or no
        self.conditions.add(expression if yes else negative)
        return yes


def all_branches(replay, heights, inequalities, stop):
    queue = deque([inequalities])
    leaves, splits = [], 0
    while queue:
        condition = queue.pop()
        checker = Replay(condition)
        try:
            steps, closed, coefficients = replay(checker, heights, stop)
        except Branch as branch:
            expr = branch.expression
            splits += 1
            queue.extend((checker.conditions | {expr}, checker.conditions | {-expr-1}))
        else:
            leaves.append((steps, closed, coefficients, checker.conditions))
    return leaves, splits


def main():
    left = (N+N+N+M+3, N+N+D+1, N-M)
    right = (N+N+N-M+2, N+N+D+1, N+M+1)
    for replay in (antichain_count, ideal_count):
        wide = Interval(D+M+4, D+M+M+M-2)
        steps, closed, coeff = replay(IntervalReplay(wide), right, None)
        assert closed and steps == 70 and coeff[2] == ZERO+42
        for offset, count in ((-1,10), (1,10), (2,40), (3,42)):
            endpoint = D+M+offset
            narrow = Interval(endpoint, endpoint)
            _, ended, coefficients = replay(IntervalReplay(narrow), right, None)
            assert ended and coefficients[2] == ZERO+count
            _, ended, coefficients = replay(IntervalReplay(narrow), left, ZERO+43)
            assert not ended and coefficients[2] == ZERO+43
        print(replay.__name__, "four small offsets verified", flush=True)

    base = {
        D-105,
        Affine(0,-6,7,0),
        Affine(0,7,-8,0),
        N-D-M-4,
        D+M+M+M-2-N,
    }
    for replay in (antichain_count, ideal_count):
        leaves, splits = all_branches(replay, left, base, ZERO+43)
        for steps, closed, coeff, conditions in leaves:
            if closed:
                assert coeff[2] != ZERO+42, (steps, coeff, conditions)
            else:
                assert coeff[2] == ZERO+43
        print(replay.__name__, "feasible leaves", len(leaves), "splits", splits,
              "complete orbits and pair counts",
              sorted({(steps, coeff[2].c) for steps, closed, coeff, _ in leaves if closed}),
              flush=True)


if __name__ == "__main__":
    main()
