"""Exact checks for signed digit deviations around a constant decimal background."""

from fractions import Fraction
from itertools import combinations_with_replacement
from math import isqrt


def gauge(x, theta):
    u = x % 1
    return min(u / theta, (1 - u) / (1 - theta))


def cost(z, theta):
    """Sum the finite non-linear part and the remaining geometric series."""
    result = Fraction(0)
    denominator = 10
    while abs(z) > denominator * min(theta, 1 - theta):
        result += gauge(Fraction(z, denominator), theta)
        denominator *= 10
    return result + Fraction(10, 9) * gauge(Fraction(z, denominator), theta)


def pair_costs(background, multiplier):
    p = Fraction(background, 9)
    theta = (-multiplier * p.numerator**2 / Fraction(p.denominator)) % 1
    rows = [[], [], []]
    for a, b in combinations_with_replacement(range(10), 2):
        if background not in (a, b):
            term = 2 * p.denominator * multiplier * (a - background) * (b - background)
            rows[(a == 7) + (b == 7)].append(cost(term, theta))
    return tuple(max(row) for row in reversed(rows))


def check_phase_orbits():
    for base in (10, 100):
        for r in range(4, 81, 9):
            orbit = [r * pow(base, i, 81) % 81 for i in range(9)]
            assert sorted(orbit) == list(range(4, 81, 9))
            assert sum(min(x, 8 * (81 - x)) for x in orbit) == 324
            assert sum(min(5*x, 76 * (81 - x)) for x in orbit) == 1800


def check_actual_tails(d, decimal_length, block_length):
    """Compare the exact prefix recurrence to the congruence and phase motion."""
    scale = 10**decimal_length
    radical = d * scale**2
    read = isqrt(radical)
    assert read**2 < radical < (read + 1)**2
    integral = read // scale
    digits = str(read % scale).zfill(decimal_length)
    base = 10**block_length
    block = 8 * (base - 1) // 9
    v = [0] + [int(digits[t:t+block_length]) - block
               for t in range(0, decimal_length, block_length)]
    head = 9 * integral + 8
    numerator = 81 * d - head**2
    for j in range(1, len(v)):
        row = sum(v[i] * v[j-i] for i in range(1, j))
        old = numerator
        numerator = base * old - 81*row - 18*head*v[j]
        assert numerator % 9 == 8
        if j % 2 or not v[j//2] % 2:
            assert numerator % 2 == 0
            assert (numerator // 2) % 9 == 4
        if not v[j] and (j % 2 or not v[j//2]):
            assert (base * old - numerator) % 162 == 0


def main():
    exact = {
        (3, 1): (Fraction(59, 50), Fraction(17, 10), Fraction(177, 100)),
        (6, 5): (1, 1, Fraction(177, 100)),
        (8, 5): (Fraction(81, 200), Fraction(801, 400), Fraction(9, 4)),
    }
    for key, expected in exact.items():
        assert pair_costs(*key) == expected
    check_phase_orbits()
    for d in [2, 3, 5, 7, 23]:
        for block_length in (1, 2):
            check_actual_tails(d, 200, block_length)
    print("Checked three signed cost tables, 18 full orbits and 1500 real square-root rows.")


if __name__ == "__main__":
    main()
