"""Check the complete seed list for the fixed three-column shift."""
from math import isqrt

from interval import find
from seed import antichain_polynomial, corner_step, empty_polynomial, ending_polynomial, sparse_corner_step

SEEDS = [(13, 1), (125, 15), (3115, 375), (6637, 799)]


def forward(d, z):
    return 7775 * d + 64584 * z, 936 * d + 7775 * z


def inverse(d, z):
    return 7775 * d - 64584 * z, 7775 * z - 936 * d


def shape(d, z):
    assert d > 0 and z % 2 == 1 and d % 10 == 3*z % 10
    y, remainder = divmod(17 * z - 20 + d, 10)
    assert remainder == 0
    x, remainder = divmod(6 * y - 3 * z + 13, 2)
    assert remainder == 0
    return x, y, z


def verify_seeds():
    assert 7775**2 - 69 * 936**2 == 1
    assert 64584 == 69 * 936 and 64584 % 10 == 4
    # D' remains congruent to 3Z' if D is congruent to 3Z.
    assert (3*7775 + 64584 - 3*(3*936 + 7775)) % 10 == 0
    assert (3*7775 - 64584 - 3*(-3*936 + 7775)) % 10 == 0
    assert (64584**2 - 69 * 7775**2) == -69
    assert (936**2 * 69) > (7775 - 1)**2
    bound = 936 * 10
    seeds = []
    for z in range(1, bound + 1, 2):
        q = 69*z*z + 100
        d = isqrt(q)
        if d*d == q and (d - 3*z) % 10 == 0:
            seeds.append((d, z))
    assert seeds == SEEDS
    for d, z in seeds:
        assert inverse(d, z)[1] < 0
        assert inverse(*forward(d, z)) == (d, z)
        assert forward(d, z)[1] > bound
    print("Positive integral-height seeds in the inverse reduction interval", bound, seeds)


def orbit_counts(heights):
    x, y, z = heights
    assert x >= y >= z >= 0
    rows = tuple(sum(i < column for column in heights) for i in range(x))
    global_poly = antichain_polynomial(z, y - z, x - y)
    assert global_poly == ending_polynomial(rows)
    empty = empty_polynomial(rows, sparse_corner_step)
    assert empty == empty_polynomial(rows, corner_step)
    return global_poly, empty


def verify_seed_profiles():
    assert shape(*SEEDS[0]) == (8, 1, 1)
    assert orbit_counts((8, 1, 1)) == ((1, 10, 14, 0), (1, 10, 14, 0))
    assert orbit_counts((6, 4, 0)) == ((1, 10, 14, 0), (1, 4, 8, 0))
    print("area 10", "third shifted height is zero", "empty coefficients", (1,10,14,0), (1,4,8,0))
    for (d,z), expected in zip(SEEDS[1:], (
        ((1, 3, 24, 207), (1, 8, 50, 426)),
        ((1, 3, 24, 5662), (1, 3, 24, 5662)),
        ((1, 3, 24, 12087), (1, 3, 24, 12087)),
    )):
        x, y, z = shape(d, z)
        shifted = x - 2, y + 3, z - 1
        global_a, empty_a = orbit_counts((x, y, z))
        global_b, empty_b = orbit_counts(shifted)
        assert global_a == global_b and (empty_a, empty_b) == expected
        print("seed area", x+y+z, "empty coefficients", empty_a, empty_b)
        if empty_a == empty_b:
            period = sum(empty_a)
            a = find((x, y, z), period)[0]
            b = find(shifted, period)[0]
            assert (a,b) == {3607: (20,24), 7687: (59,63)}[x+y+z]
            print("seed area", x+y+z, "period", period, "singleton counts", a,b)


def verify_first_transformed_terms():
    expected = [(191903, 1820, 1824), (2248090, 21476, 21480),
                (56112218, 536387, 536391), (119556194,1142876,1142880)]
    for (d,z), want in zip(SEEDS, expected):
        d,z = forward(d,z)
        x,y,z = shape(d,z)
        u = (z - 1) // 2
        s = y - 5*u - 2
        assert u >= 9971 and 2*u + 26 <= 50*s <= 4*u + 27
        period = x + 2*y + 4*z + 11
        a = find((x,y,z), period)[0]
        b = find((x-2,y+3,z-1), period)[0]
        assert (x+y+z, a, b) == want
        assert (a,b) == (3*s-10,3*s-6)
        print("first transformed area", x+y+z, "Z", z, "u", u,
              "period", period, "singleton counts", a,b)


if __name__ == "__main__":
    verify_seeds()
    verify_seed_profiles()
    verify_first_transformed_terms()
