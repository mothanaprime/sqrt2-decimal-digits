"""Exact bounded projective periods of 3+2 sqrt(2) modulo the common repunit."""
import argparse
from math import isqrt

import gmpy2

from prime_stride_counts import stride_groups


def product(x, y, modulus):
    a, b = x
    c, d = y
    return (a*c + 2*b*d) % modulus, (a*d + b*c) % modulus


def period_through(q, bound):
    """Return the exact positive period if at most bound, otherwise None.

    In the odd residue ring (3+2 sqrt(2))^n is scalar exactly when
    (17+12 sqrt(2))^n is the identity. Enumerate exponents jm-b.
    """
    if bound < 1 or q < 1:
        raise ValueError("positive bound and stride required")
    modulus = gmpy2.mpz(10)**q - 1
    step = 1 + isqrt(bound - 1)
    one = (gmpy2.mpz(1), gmpy2.mpz(0))
    babies = {}
    current = one
    for exponent in range(step):
        if current == one and exponent:
            return exponent
        babies[current] = exponent
        a, b = current
        current = (17*a + 24*b) % modulus, (12*a + 17*b) % modulus
    giant = current
    for j in range(1, (bound + step - 1)//step + 1):
        b = babies.get(current)
        if b is not None:
            answer = j*step - b
            if answer <= bound:
                return answer
        current = product(current, giant, modulus)
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("k", nargs="+", type=int)
    parser.add_argument("--multiple", type=int, default=1,
                        help="certify all exponents up to this multiple of N")
    args = parser.parse_args()
    if min(args.k) < 4 or args.multiple <= 0:
        parser.error("k must be at least 4 and the multiple must be positive")
    for k in args.k:
        n = 10**k
        bound = n*args.multiple
        _, primes = stride_groups(n, isqrt(n))
        small = {q: period for q in primes if (period := period_through(q, bound)) is not None}
        print(f"k={k} tested={len(primes)} bound={bound} above={len(primes)-len(small)} "
              f"exact_periods_below_or_equal={small}", flush=True)


if __name__ == "__main__":
    main()
