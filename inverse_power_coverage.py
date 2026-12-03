"""Compare certified decimal word coverage for sqrt(2) and its powers-of-two multiples."""

import argparse

import gmpy2


def fractional_prefix(exponent, length):
    scale = gmpy2.mpz(10) ** length
    radicand = 2 * ((2**exponent) * scale) ** 2
    root = gmpy2.isqrt(radicand)
    if not root**2 <= radicand < (root + 1) ** 2:
        raise ArithmeticError("integer square-root certificate failed")
    return (root % scale).digits(10).zfill(length)


def words_at_starts(digits, width, starts):
    return {digits[n:n + width] for n in range(starts)}


def compare(widths, starts):
    base = fractional_prefix(0, (max(widths) + 1) * starts + max(widths) - 1)
    multiples = {j: fractional_prefix(j, starts + max(widths) - 1)
                 for j in range(1, max(widths) + 1)}
    print("width one_track pooled equal_total_starts")
    for k in widths:
        own = words_at_starts(base, k, starts)
        pooled = set(own)
        for j in range(1, k + 1):
            pooled.update(words_at_starts(multiples[j], k, starts))
        single = words_at_starts(base, k, (k + 1) * starts)
        print(k, len(own), len(pooled), len(single))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("widths", nargs="+", type=int)
    parser.add_argument("--starts", type=int, default=20000)
    args = parser.parse_args()
    if min(args.widths) < 1 or args.starts < 1:
        parser.error("widths and number of starts must be positive")
    compare(args.widths, args.starts)
