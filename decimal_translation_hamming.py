"""Exact minimum Hamming distance for a circle translation of digit blocks.

Digits are given most significant first. For a translation theta and length L,
use the L digits of floor(b**L * {theta}), padding on the left. Set on_grid
exactly when b**L * theta is an integer.
"""

from itertools import product
from math import isqrt


def distance_terms(digits, base, on_grid=False):
    """Return the forced interior digits, maximum matching, and grid correction."""
    if base < 2:
        raise ValueError("the base must be at least two")
    interior = matching = trailing = 0
    pending = previous = None
    for digit in digits:
        if not 0 <= digit < base:
            raise ValueError("digit outside the given base")
        if 0 < digit < base - 1:
            interior += 1
            pending = None
            trailing = 0
        else:
            trailing = trailing + 1 if previous == base - 1 - digit else 1
            if pending is not None and digit != pending:
                matching += 1
                pending = None
            else:
                pending = digit
        previous = digit
    boundary = trailing % 2 if on_grid and previous == base - 1 else 0
    return interior, matching, boundary


def check_small_bases():
    pairs = cases = 0
    for base, length in ((2, 9), (3, 6), (4, 4), (5, 4), (7, 3), (10, 3)):
        words = list(product(range(base), repeat=length))
        modulus = len(words)
        # Every ordered pair of length-L words occurs once, grouped by
        # its integer difference modulo b**L.
        exact = [
            min(sum(a != b for a, b in zip(words[i], words[(i + offset) % modulus]))
                for i in range(modulus))
            for offset in range(modulus)
        ]
        for offset, digits in enumerate(words):
            assert sum(distance_terms(digits, base, on_grid=True)) == exact[offset]
            between = min(exact[offset], exact[(offset + 1) % modulus])
            assert sum(distance_terms(digits, base)) == between
        pairs += modulus**2
        cases += 2 * modulus
    print(f"Verified {pairs:,} ordered word pairs and {cases:,} shift cases")


def sqrt2_decimal_digits(multiplier, length):
    scale = 10**length
    radicand = 2 * (multiplier * scale)**2
    prefix = isqrt(radicand)
    assert prefix**2 < radicand < (prefix + 1)**2
    fraction = prefix - isqrt(2 * multiplier**2) * scale
    # Short chunks avoid Python's per-conversion decimal string length limit.
    chunks = []
    for end in range(length, 0, -1000):
        width = min(end, 1000)
        fraction, block = divmod(fraction, 10**width)
        chunks.append(str(block).zfill(width))
    return [int(c) for c in "".join(reversed(chunks))]


if __name__ == "__main__":
    check_small_bases()
    print("M       L   interior   matching   minimum")
    lengths = (1000, 10000, 100000)
    for multiplier in (1, 9, 35):
        digits = sqrt2_decimal_digits(multiplier, max(lengths))
        for length in lengths:
            interior, matching, boundary = distance_terms(digits[:length], 10)
            minimum = interior + matching + boundary
            print(f"{multiplier:2} {length:7} {interior:10} {matching:10} {minimum:9}")
