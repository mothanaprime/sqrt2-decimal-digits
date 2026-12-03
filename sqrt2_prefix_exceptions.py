"""Certify every exception to the zero-offset digit-sum bounds for sqrt(2)."""

from fractions import Fraction
from math import isqrt
import sys


MAIN_COEFFICIENT = Fraction(43966056087446806, 20147838920734525)
PUBLISHED_COEFFICIENT = Fraction(21821, 10000)
LARGE_THRESHOLD = 2**38
SMALL_PREFIX = 32
CASES = (
    (2, 1650000, [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15]),
    (10, 550000, [1, 2]),
)


def exact_digits(base, length):
    """Take the floor of base**length * sqrt(2) and certify it with integers."""
    scale = base**length
    radicand = 2 * scale**2
    root = isqrt(radicand)
    assert root**2 <= radicand < (root + 1)**2
    assert scale <= root < 2 * scale
    if base == 2:
        digits = bin(root)[3:]
    else:
        # Python 3.11+ limits decimal formatting by default.
        if hasattr(sys, "get_int_max_str_digits"):
            limit = sys.get_int_max_str_digits()
            if 0 < limit < length + 1:
                sys.set_int_max_str_digits(length + 1)
        digits = str(root)[1:]
    assert len(digits) == length
    return digits


def check_case(base, length, expected):
    digits = exact_digits(base, length)
    coefficient = (base - 1) * PUBLISHED_COEFFICIENT
    totals = {}

    def digit_sum(n):
        if n not in totals:
            prefix = digits[:n]
            totals[n] = prefix.count("1") if base == 2 else sum(map(int, prefix))
        return totals[n]

    bad = [n for n in range(1, SMALL_PREFIX + 1) if digit_sum(n)**2 < coefficient*n]
    assert bad == expected

    # From each anchor n the constant S(n) covers all later indices through right.
    n = SMALL_PREFIX
    anchors = []
    while True:
        right = digit_sum(n)**2 // coefficient
        assert right >= n
        anchors.append((n, digit_sum(n), right))
        if right >= LARGE_THRESHOLD:
            break
        next_anchor = min(right + 1, length)
        assert n < next_anchor <= right + 1
        n = next_anchor

    # Verify the extremizing small prefix without comparing approximate radicals.
    if base == 2:
        assert digit_sum(1) == 0 and Fraction(7, 5)**2 < coefficient
        assert all((digit_sum(n) + Fraction(7, 5))**2 >= coefficient*n for n in bad if n != 1)
    else:
        assert digit_sum(2) == 5 and (digit_sum(2) + 1)**2 < 2*coefficient
        assert all((digit_sum(n) + 1)**2 >= coefficient*n for n in bad if n != 2)

    print(f"base {base}, exceptions {bad}")
    print("anchor, digit sum, certified through")
    for anchor in anchors:
        print(*anchor)


def main():
    # sqrt(C0)+sqrt(C) < 3, while sqrt(2**38)*(C0-C)>30.
    assert PUBLISHED_COEFFICIENT < MAIN_COEFFICIENT < Fraction(9, 4)
    assert isqrt(LARGE_THRESHOLD)**2 == LARGE_THRESHOLD
    assert isqrt(LARGE_THRESHOLD)*(MAIN_COEFFICIENT - PUBLISHED_COEFFICIENT) > 30
    for case in CASES:
        check_case(*case)


if __name__ == "__main__":
    main()
