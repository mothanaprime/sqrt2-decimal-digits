"""Test bounded decimal quotient orders on exact isolated reduced rows of sqrt(2)."""
import argparse
from collections import defaultdict
from itertools import combinations
from math import isqrt

import gmpy2
import numpy as np

from local_norm_factors import prefix_residues
from prime_stride_counts import certified_sqrt2, stride_groups, summarize


def shares_coset(left, right):
    """Multiplication by ten rotates the q-digit word. Negation complements it."""
    return any(word in circle for word in left for circle in right)


def count_orders(k, digits, bound, pair_bound):
    rows = summarize(k, digits)
    groups = defaultdict(list)
    for row in rows:
        if row[0] + row[1] + 1 < 10**k:
            groups[row[2]].append(row)
    total = 0
    short = 0
    pairs = 0
    shared = 0
    for q, group in groups.items():
        row_words = []
        modulus = gmpy2.mpz(10)**q - 1
        powers = {gmpy2.mpz(10)**a for a in range(q)}
        signed_powers = powers | {modulus - power for power in powers}
        ends = {j for i, d, _, _ in group for j in (i, i+d)}
        prefixes = prefix_residues(digits, ends, modulus)
        for i, d, _, carry in group:
            p = (prefixes[i+d] - prefixes[i] + carry) % modulus
            if gmpy2.gcd(p, modulus) != 1:
                raise ArithmeticError("a supposedly reduced row has non-unit numerator")
            norm_residue = p*p % modulus
            power = gmpy2.mpz(1)
            total += 1
            words = []
            circles = []
            seen_short = False
            for exponent in range(1, max(bound, pair_bound)+1):
                power = power*norm_residue % modulus
                if exponent <= bound and power in signed_powers:
                    seen_short = True
                if exponent <= pair_bound:
                    word = power.digits(10).zfill(q)
                    negative = (modulus-power).digits(10).zfill(q)
                    words.append(word)
                    circles.extend((word*2, negative*2))
            short += seen_short
            row_words.append((words, circles))
        for left, right in combinations(row_words, 2):
            pairs += 1
            shared += shares_coset(left[0], right[1])
    print(f"k={k} interior_isolated_reduced={total} "
          f"signed_decimal_power_return_through_{bound}={short} "
          f"same_group_pairs={pairs} shared_coset_through_{pair_bound}={shared}", flush=True)


def check_peeled_returns(k, digits):
    """Bound all ||10^j (1+10^q+...+10^((h-1)q)) sqrt(2)|| < 10^-15.

    Each tail is enclosed by its next 15 certified digits and one unit
    of the last place. Count all intervals which could intersect the target.
    """
    n = 10**k
    width = 15
    scale = 10**width
    raw = np.frombuffer(digits[:n+width].encode("ascii"), dtype=np.uint8) - ord("0")
    prefix = np.zeros(n, dtype=np.int64)
    for shift in range(width):
        prefix *= 10
        prefix += raw[shift:shift+n]
    r, primes = stride_groups(n, isqrt(n))
    tested = 0
    possible = 0
    for q in primes:
        for start in range(0, n, 65536):
            length = min(65536, n-start)
            total = np.zeros(length, dtype=np.int64)
            for h in range(1, r):
                size = min(length, n-start-q*h)
                if size <= 0:
                    break
                offset = start+(h-1)*q
                # Reduce at each addition, so storage stays bounded even for larger r.
                total[:size] += prefix[offset:offset+size]
                np.remainder(total[:size], scale, out=total[:size])
                possible += int(np.count_nonzero(
                    (total[:size] <= 1) | (total[:size] >= scale-h-1)))
                tested += size
    print(f"k={k} peeled_triples={tested} possible_within_1e-15={possible}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("k", nargs="+", type=int)
    parser.add_argument("--bound", type=int, default=4096)
    parser.add_argument("--pair-bound", type=int, default=32)
    parser.add_argument("--check-deep", action="store_true",
                        help="enclose all geometric-sum returns, for k up to 7")
    args = parser.parse_args()
    if min(args.k) < 4 or max(args.k) > 11 or min(args.bound, args.pair_bound) < 1:
        parser.error("use scales from 4 to 11 and positive exponent bounds")
    if args.check_deep and max(args.k) > 7:
        parser.error("the full in-memory deep-return scan supports scales up to seven")
    digits = certified_sqrt2(10**max(args.k) + max(args.k) + 42)
    for k in args.k:
        count_orders(k, digits, args.bound, args.pair_bound)
        if args.check_deep:
            check_peeled_returns(k, digits)
