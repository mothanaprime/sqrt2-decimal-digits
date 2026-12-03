"""Certify the two weighted decimal prefix bounds for sqrt(2)."""

from fractions import Fraction

from inverse_power_coverage import fractional_prefix
from sqrt2_prefix_exceptions import MAIN_COEFFICIENT


TARGET = Fraction(196389, 5000)
LARGE_THRESHOLD = 2**42
LAST_ANCHOR = 3_000_000


def weighted_bound_holds(length, digit_sum, ones, threes):
    """Compare (a + b sqrt(10))²/25 with TARGET * length by integers."""
    a = 5 * (digit_sum - ones) + 9 * threes
    b = 5 * ones
    q = TARGET.denominator
    remainder = 25 * TARGET.numerator * length - q * (a*a + 10*b*b)
    return remainder <= 0 or 10 * (2*q*a*b)**2 >= remainder**2


def check_low_odd(digits):
    # If W² < TARGET*N then S <= W < 6.3 sqrt(N).
    gap = 18 * MAIN_COEFFICIENT - TARGET
    x = 2**21
    assert x*x == LARGE_THRESHOLD and TARGET < Fraction(63, 10)**2
    assert gap*x > 5*84*Fraction(63, 10) + Fraction(735, x)

    digit_sum = ones = threes = 0
    exceptions = []
    for length, digit in enumerate(digits[:32], 1):
        digit_sum += int(digit)
        ones += digit == "1"
        threes += digit == "3"
        if not weighted_bound_holds(length, digit_sum, ones, threes):
            exceptions.append(length)
    assert exceptions == [1, 2]
    print("Exceptions:", exceptions)

    cover_later_prefixes(digits, TARGET, LAST_ANCHOR, LARGE_THRESHOLD)


def check_positive_seven(digits):
    target = Fraction(1571, 20)
    root_threshold = 3_000_000
    gap = 36 * MAIN_COEFFICIENT - target
    # W² < target N implies S < 9 sqrt(N).
    assert target < 81
    assert gap * root_threshold > 5 * 487 * 9 + Fraction(1675, root_threshold)

    five_times_weight = 0
    exceptions = []
    for n, value in enumerate(map(int, digits[:32]), 1):
        five_times_weight += 5 * value + 36 * (1 <= value <= 3) + 9 * (value == 7)
        if target.denominator * five_times_weight**2 < 25 * target.numerator * n:
            exceptions.append(n)
    assert exceptions == [1, 2]
    print("7-weight exceptions:", exceptions)
    cover_later_prefixes(digits, target, 6_000_000, root_threshold**2)


def cover_later_prefixes(digits, target, last_anchor, large_threshold):
    # Both weighted sums dominate the ordinary digit sum on every prefix.
    print("anchor, digit sum, certified through")
    n = 32
    digit_sum = sum(map(int, digits[:n]))
    while True:
        right = target.denominator * digit_sum**2 // target.numerator
        assert right >= n
        print(n, digit_sum, right)
        if right >= large_threshold:
            break
        next_anchor = min(right + 1, last_anchor)
        assert n < next_anchor <= right + 1
        digit_sum += sum(map(int, digits[n:next_anchor]))
        n = next_anchor


if __name__ == "__main__":
    digits = fractional_prefix(0, 6_000_000)
    check_low_odd(digits)
    check_positive_seven(digits)
