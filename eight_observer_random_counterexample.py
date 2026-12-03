"""Check translated digit reports on every binary two-digit cylinder."""

from fractions import Fraction as F
from itertools import product


LABELS = (2, 30, 39, 48, 58, 63, 71, 100)


def predicted(phase, a, b):
    rows = (
        {71: a},
        {2: a ^ b, 63: 1 - a},
        {30: a},
        {39: a, 48: 1 - a, 58: 1 - a, 100: a * b},
    )
    return {r for r, value in rows[phase].items() if value}


def digit_bounds(phase, a, b, row, denominator):
    low = 10**phase * (F(94, 99) + F(row, denominator)) + F(10*a+b, 100)
    return (10 * low) // 1, (10 * (low + F(1, 900))) // 1


def hits(bounds):
    low, high = bounds
    flags = {digit % 10 == 7 for digit in range(low, high + 1)}
    assert len(flags) == 1, bounds
    return flags.pop()


def verify():
    for phase, a, b in product(range(4), range(2), range(2)):
        actual = {r for r in LABELS if hits(digit_bounds(phase, a, b, r, 101))}
        assert actual == predicted(phase, a, b)
        mod11 = {r for r in range(11) if hits(digit_bounds(phase, a, b, r, 11))}
        assert mod11 == {8 + (a if phase % 2 else 1 - a)}
    print("All 16 phase/cylinder pairs checked on 8 + 11 rows.")


def verify_positive_runs():
    lengths = {
        2: (2, 3, 2, 3),
        30: (5, 4, 3, 2),
        71: (3, 2, 5, 4),
        100: (2, 3, 2, 3),
    }
    for row, phase in product(LABELS, range(4)):
        centre = (F(7, 9) - 10**phase * F(row, 101)) % 1
        if row not in lengths:
            period = 9999 * centre
            assert period.denominator == 1 and "7" not in str(period.numerator)
            continue
        length = lengths[row][phase]
        assert lengths[row][(phase + length - 2) % 4] == 2
        left = 10**length * centre - F(7, 9)
        assert 0 < left < left + 1 < 10**length and left.denominator > 1
        assert all("7" in str(left // 1 + i) for i in range(2))
        if length == 2:
            assert all((left // 1 + i) // 10 == 7 for i in range(2))
        # One fewer observed 7. Find a terminating, entirely 7-free tail
        # strictly inside the target interval, leaving room for perturbation.
        lower = 100 * (10**(length - 1) * centre - F(7, 9))
        assert any(lower < m < lower + 100 and "7" not in str(m)
                   for m in range(lower // 1, lower // 1 + 101))
    print("All 32 single-row phase thresholds checked.")


if __name__ == "__main__":
    verify()
    verify_positive_runs()
