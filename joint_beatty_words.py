"""Count simultaneous words for the same multiplier using integer square roots."""
from collections import Counter
from itertools import product
from math import isqrt

DIGITS = "012345689"


def root_digit(k, radicand):
    return isqrt(radicand * (10 * k) ** 2) % 10


def count_words(n):
    """Start the integer part with 1, skip digit 7, and take k = 1 mod 9."""
    decimal_scale = 10**n
    by_prefix = Counter()
    by_multiplier = Counter()
    shifted_words = Counter()
    for word in product(DIGITS, repeat=n):
        integer_part = decimal_scale + int("".join(word))
        k = isqrt(integer_part**2 // 2) + 1
        if k % 9 != 1 or not integer_part**2 <= 2 * k**2 < (integer_part + 1)**2:
            continue
        by_prefix[root_digit(k, 2), root_digit(k, 3)] += 1

    # k*sqrt(2) is at most 2*10^n in this window, so this range suffices.
    for k in range(1, 2 * decimal_scale, 9):
        integer_part = isqrt(2 * k**2)
        if not decimal_scale <= integer_part < 2 * decimal_scale or "7" in str(integer_part):
            continue
        a, b = root_digit(k, 2), root_digit(k, 3)
        by_multiplier[a, b] += 1
        if a == 7:
            # k = 1 mod 9 makes the fractional shift equal to -7/9.
            shifted_digit = ((isqrt(2 * (90 * k)**2) - 70) // 9) % 10
            assert shifted_digit in (0, 9)
            shifted_words[shifted_digit] += 1

    assert by_prefix == by_multiplier
    assert sum(shifted_words.values()) == sum(v for (a, _), v in by_prefix.items() if a == 7)
    return sum(by_prefix.values()), len(by_prefix), by_prefix[7, 3], shifted_words[9], shifted_words[0]


if __name__ == "__main__":
    for length in (3, 4, 5):
        print(length, *count_words(length))
