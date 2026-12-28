"""Check fresh representatives of the three symbolic regions directly."""
from nearest_neighbor import numeric_trace


def coefficients(columns):
    result = [0] * 4
    for state, duration in numeric_trace(columns):
        result[len(state)] += duration
    return tuple(result)


def main():
    d, m = 1456, 1260
    for name, n in (
        ("low", d+m+77),
        ("diagonal", d+m),
        ("high interval boundary", 5*d+m-1),
    ):
        left = coefficients((3*n+m+3, 2*n+d+1, n-m))
        right = coefficients((3*n-m+2, 2*n+d+1, n+m+1))
        print(name, n, left, right)
        if name == "diagonal":
            assert left[1] == 4 and right[1] >= 5
        elif name == "low":
            assert left[2] != 42 and right[2] == 42
        else:
            assert left[2] == 57 and right[2] == 47


if __name__ == "__main__":
    main()
