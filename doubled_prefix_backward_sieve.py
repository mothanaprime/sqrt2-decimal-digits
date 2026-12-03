"""Verify the backward norm identity and count a finite set of candidate blocks."""

from itertools import product
from math import isqrt


def norm_candidate(block, scale_squared, slope_denominator=5):
    scaled_block = block * scale_squared // slope_denominator
    return (isqrt(2 * scaled_block**2) - block**2) // scale_squared + 1


def norm_pair(block, scale, slope_denominator=5):
    """The integers read from a block and its digitwise nines' complement."""
    scale_squared = scale**2
    lower = norm_candidate(block, scale_squared, slope_denominator)
    complement = scale - 1 - block
    scaled = complement * scale_squared // slope_denominator
    upper = (isqrt(2 * scaled**2) + complement**2) // scale_squared + 1
    return lower, upper


def passes(block, candidate, scale_squared, shift, squares, modulus):
    # candidate - Y < sqrt(2)/5, squared with positive sides
    in_arc = (5 * (candidate * scale_squared + block**2)) ** 2 < (
        2 * ((block + 1) * scale_squared) ** 2
    )
    return in_arc and (shift - candidate) % modulus in squares


def real_block(n):
    q = 10**n
    prefix = isqrt(2 * q**2)
    end = isqrt(2 * (10 * q**2) ** 2)
    block = end - 10 * q * prefix
    return prefix, block


def check_real_prefix(n):
    q = 10**n
    prefix, block = real_block(n)
    scale_squared = (10 * q) ** 2
    candidate, upper = norm_pair(block, 10 * q)
    assert candidate == 2 * q**2 - prefix**2
    assert upper == (prefix + 1)**2 - 2 * q**2
    assert upper + candidate == 2 * prefix + 1
    assert ((upper + candidate) % 20 == 15) == (prefix % 10 == 7)
    for modulus in (7, 15, 105):
        squares = {v * v % modulus for v in range(modulus)}
        assert passes(block, candidate, scale_squared, 2 * q**2, squares, modulus)
    digit = block // q
    if digit:
        _, next_block = real_block(n + 1)
        next_candidate = norm_candidate(next_block, 100 * scale_squared)
        residue = (100 * candidate - next_candidate - digit**2) % (200 * digit)
        assert (residue == 140 * digit) == (prefix % 10 == 7)


def count_blocks(n, alphabet, modulus):
    q = 10**n
    scale_squared = (10 * q) ** 2
    squares = {v * v % modulus for v in range(modulus)}
    count = 0
    for digits in product(alphabet, repeat=n + 1):
        block = 0
        for digit in digits:
            block = 10 * block + digit
        candidate = norm_candidate(block, scale_squared)
        count += passes(block, candidate, scale_squared, 2 * q**2, squares, modulus)
    return count, len(alphabet) ** (n + 1)


if __name__ == "__main__":
    for n in (*range(1, 101), 300, 1000):
        check_real_prefix(n)
    print("Verified 102 real prefixes with moduli 7, 15 and 105.")
    for n in range(2, 8):
        count, total = count_blocks(n, (3, 4, 5, 6, 8), 7)
        print(f"n={n}: {count}/{total} = {count / total:.6%}")
