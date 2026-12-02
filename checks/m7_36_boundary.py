"""Exact scalar checks for the boundary-response gap extraction."""

from fractions import Fraction
from math import comb, factorial


def overlaps(level):
    return 1 if level <= 10 else ((level - 11) // 4 + 2)**2


def cost(level):
    return overlaps(level) * (2000 * (13 + level) + 500)


def main():
    initial = size = 31000
    for level in range(1, 21):
        next_size = min(4 * size // 3, 2 * size - cost(level))
        assert size < next_size and cost(level) <= 2 * size - next_size
        if level >= 17:
            assert 3 * cost(level) <= 2 * size
        print(level, size, next_size, overlaps(level), cost(level))
        size = next_size

    # From level 17 onwards, repeat each base check by increasing the level by four.
    assert Fraction(9, 4) * Fraction(68500, 60500) < Fraction(13, 10)**4
    assert (Fraction(4, 3) - Fraction(1, 30)) == Fraction(13, 10)
    assert sum(Fraction(1, factorial(k)) for k in range(5)) > Fraction(8, 3)
    assert Fraction(7, 10) / (1 - Fraction(1, 250)) < 1

    first_error = (initial + 405) * Fraction(4, 3) * Fraction(3, 8)**14
    assert first_error < Fraction(1, 20)
    assert Fraction(4, 3) * Fraction(3, 8) == Fraction(1, 2)
    retention = (Fraction(9, 10) * Fraction(1, 2)**14)**2
    assert retention > Fraction(1, 2**29)

    sites = 2 * (initial + 405)**2
    assert sites == 1972548050 and 30 * sites < 2**36
    for total in range(7):
        probabilities = [Fraction(comb(3, r) * comb(3, total-r), comb(6, total))
                         for r in range(4) if 0 <= total-r <= 3]
        assert sum(probabilities) == 1
        assert all((20 * q).denominator == 1 for q in probabilities)
    print(f"first discrepancy < 1/20, exact majorant {first_error}")
    print(f"retention > 2^-29, exact lower bound {retention}")
    print(f"N={sites}; explicit gap > 2^(-(29+36*4^{sites}))")


if __name__ == "__main__":
    main()
