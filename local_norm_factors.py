"""Find fully reduced isolated time windows and their norm factors up to a bound."""
import argparse
from collections import Counter, defaultdict, deque
from math import isqrt

import gmpy2

from prime_stride_counts import certified_sqrt2, stride_groups, summarize


def candidate_factors(limit):
    # A prime dividing a primitive norm either equals 2 or splits in Q(sqrt(2)).
    sieve = bytearray([1]) * (limit + 1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes(len(range(p*p, limit+1, p)))
    return [p for p in range(2, limit + 1) if sieve[p] and (p == 2 or p % 8 in (1, 7))]


def prefix_residues(digits, endpoints, mod):
    """floor(10^j sqrt(2)) modulo mod at the required indices."""
    value, start = 1, 0
    residues = {}
    for stop in sorted(endpoints):
        if stop > start:
            value = (value * gmpy2.powmod(10, stop-start, mod)
                     + gmpy2.mpz(digits[start:stop], 10)) % mod
        residues[stop] = value
        start = stop
    return residues


def norm_mod(row, residues, mod):
    i, d, _, winding = row
    num = residues[i+d] - residues[i] + winding
    den = gmpy2.powmod(10, i, mod) * (gmpy2.powmod(10, d, mod) - 1) % mod
    return (num*num - 2*den*den) % mod


def small_prime_parts(digits, factors_by_row):
    """Recover the full small-prime part, increasing precision on saturated factors."""
    parts = {row: gmpy2.mpz(1) for row in factors_by_row}
    pending = {row: primes for row, primes in factors_by_row.items() if primes}
    precision = 4
    while pending:
        mod = gmpy2.mpz(1)
        for prime in {p for primes in pending.values() for p in primes}:
            mod *= gmpy2.mpz(prime)**precision
        indices = {j for i, d, _, _ in pending for j in (i, i+d)}
        residues = prefix_residues(digits, indices, mod)
        next_pending = {}
        for row, primes in pending.items():
            norm = norm_mod(row, residues, mod)
            saturated = []
            for prime in primes:
                prime_power = gmpy2.mpz(prime)**precision
                factor = gmpy2.gcd(norm, prime_power)
                if factor == prime_power:
                    saturated.append(prime)
                else:
                    parts[row] *= factor
            if saturated:
                next_pending[row] = saturated
        pending = next_pending
        precision *= 2
    return parts


def window_stats(k, digits, limit):
    rows = summarize(k, digits)
    horizon = isqrt(10**k)
    _, qs = stride_groups(10**k, horizon)
    small = candidate_factors(limit)
    mod = gmpy2.mpz(1)
    for p in small:
        mod *= p
    residues = prefix_residues(digits, {j for i, d, _, _ in rows for j in (i, i+d)}, mod)
    by_stride = defaultdict(list)
    all_factors = set()
    factors_by_row = {}
    for row in rows:
        i, d, q, _ = row
        common = gmpy2.gcd(norm_mod(row, residues, mod), mod)
        factors = tuple(p for p in small if common % p == 0)
        factors_by_row[row] = factors
        all_factors.update(factors)
        by_stride[q].append((i, d, factors))

    parts = small_prime_parts(digits, factors_by_row)
    interior = 0
    below_one_percent = 0
    for (i, d, _, _), part in parts.items():
        if i+d+1 == 10**k:
            continue
        interior += 1
        # Isolation gives D > Q/(10N) > 10**(i+d-k-2).
        if len((part**100).digits(10)) <= i+d-k-2:
            below_one_percent += 1
    print(f"full_prime_powers_to={limit} certified_below_one_percent="
          f"{below_one_percent}/{interior} interior_rows")

    empty = [q for q in qs if not by_stride[q]]
    most_rows = 0
    most_small = -1
    witness = None
    for q in qs:
        active = deque()
        counts = Counter()
        for row in sorted(by_stride[q]):
            i = row[0]
            while active and active[0][0] <= i-horizon:
                for p in active.popleft()[2]:
                    counts[p] -= 1
                    if not counts[p]:
                        del counts[p]
            active.append(row)
            counts.update(row[2])
            most_rows = max(most_rows, len(active))
            if len(counts) > most_small:
                most_small = len(counts)
                witness = q, i, tuple(sorted(counts))
    print(f"empty_strides={len(empty)}/{len(qs)} first_empty={next(iter(empty), None)} "
          f"max_rows_in_any_H_window={most_rows}")
    print(f"factor_limit={limit} distinct_factors_all={len(all_factors)} "
          f"max_distinct_in_any_stride_window={max(0,most_small)} "
          f"(q,last_start,primes)={witness}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("k", nargs="+", type=int)
    parser.add_argument("--limit", type=int, default=100000)
    args = parser.parse_args()
    if not all(4 <= k <= 11 for k in args.k) or args.limit < 2:
        parser.error("supported word lengths are 4 through 11 and the prime limit must be at least 2")
    digits = certified_sqrt2(10**max(args.k) + max(args.k) + 22)
    for k in args.k:
        window_stats(k, digits, args.limit)
