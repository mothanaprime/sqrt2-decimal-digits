"""Certify composite absolute Pell norms on fully reduced isolated candidate rows."""
import argparse
from collections import Counter
from math import isqrt

import gmpy2

from local_norm_factors import norm_mod, prefix_residues
from prime_stride_counts import certified_sqrt2, stride_groups, summarize


def exact_norm(row, digits):
    i, d, _, winding = row
    qden = gmpy2.mpz(10)**i * (gmpy2.mpz(10)**d - 1)
    p = gmpy2.mpz("1" + digits[:i+d]) - gmpy2.mpz("1" + digits[:i]) + winding
    return abs(p*p - 2*qden*qden)


def certify_norms(k, digits, limit, max_digits):
    rows = summarize(k, digits)
    size = 10**k
    _, strides = stride_groups(size, isqrt(size))
    modulus = gmpy2.primorial(limit)
    endpoints = {j for i, d, _, _ in rows for j in (i, i+d)}
    residues = prefix_residues(digits, endpoints, modulus)
    total, unknown = Counter(), Counter()
    counts = Counter()
    for row in rows:
        i, d, q, _ = row
        total[q] += 1
        divisor = gmpy2.gcd(norm_mod(row, residues, modulus), modulus)
        norm = None
        if divisor > 1:
            # A right neighbor exists, hence D > Q/(10N) > 10^(i+d-k-2).
            if i+d+1 < size and divisor.num_digits(10) <= i+d-k-2:
                counts["divisor"] += 1
                continue
            norm = exact_norm(row, digits)
            if divisor < norm:
                counts["divisor"] += 1
                continue
        # D < 4*10^(i+d)/N, so we can decide when to construct it.
        if i+d-k+1 <= max_digits:
            if norm is None:
                norm = exact_norm(row, digits)
            if norm == 1:
                counts["unit"] += 1
                continue
            if norm > 2 and gmpy2.powmod(2, norm-1, norm) != 1:
                counts["fermat"] += 1
                continue
        unknown[q] += 1
    certified = [q for q in strides if total[q] and not unknown[q]]
    example = min(certified, key=lambda q: (-total[q], q)) if certified else None
    print(f"k={k} rows={len(rows)} divisor={counts['divisor']} fermat={counts['fermat']} "
          f"unit={counts['unit']} unresolved={sum(unknown.values())} "
          f"prime_free_groups={sum(not unknown[q] for q in strides)}/{len(strides)} "
          f"nonempty_certified_groups={len(certified)} "
          f"example_q={example} rows_in_example={total[example]}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("k", nargs="+", type=int)
    parser.add_argument("--limit", type=int, default=100000)
    parser.add_argument("--fermat-max-digits", type=int, default=65000)
    args = parser.parse_args()
    if not all(4 <= k <= 11 for k in args.k) or args.limit < 2 or args.fermat_max_digits < 0:
        parser.error("use k from 4 to 11, a prime cutoff of at least 2 and a nonnegative Fermat cutoff")
    digits = certified_sqrt2(10**max(args.k) + max(args.k) + 22)
    for k in args.k:
        certify_norms(k, digits, args.limit, args.fermat_max_digits)
