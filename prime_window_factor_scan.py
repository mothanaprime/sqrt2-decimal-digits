"""Screen previously large unresolved Pell norms with a larger prime product."""
import argparse
import csv
from collections import Counter
from math import isqrt, prod
from pathlib import Path

import gmpy2

from local_norm_factors import norm_mod, prefix_residues
from prime_norm_certificates import exact_norm
from prime_stride_counts import certified_sqrt2, close_pairs, stride_groups, summarize


def batch_factors(rows, digits, k, limit):
    """Return proper divisors; skipping completed rows keeps each new pass smaller."""
    if not rows:
        return {}
    modulus = gmpy2.primorial(limit)
    endpoints = {j for i, d, _, _ in rows for j in (i, i+d)}
    residues = prefix_residues(digits, endpoints, modulus)
    if len(rows) > 3:
        product = gmpy2.mpz(1)
        for row in rows:
            product = (product * norm_mod(row, residues, modulus)) % modulus
        modulus = gmpy2.gcd(product, modulus)
        if modulus == 1:
            return {}
        residues = {j: value % modulus for j, value in residues.items()}
    found = {}
    for row in rows:
        i, d, _, _ = row
        divisor = gmpy2.gcd(norm_mod(row, residues, modulus), modulus)
        if divisor == 1:
            continue
        if i+d+1 >= 10**k or divisor.num_digits(10) > i+d-k-2:
            raise ArithmeticError(f"the interior norm size bound does not certify {row}")
        found[row] = divisor
    return found


def report(k, digits, limits, exact_last_cutoff):
    rows = summarize(k, digits)
    # The published base-2 Fermat route was used below this size.
    large = [r for r in rows if r[0]+r[1]-k+1 > 65000]
    previous = batch_factors(large, digits, k, 100000)
    remaining = [r for r in large if r not in previous]
    print(f"baseline_large_unresolved k={k} rows={len(remaining)}", flush=True)
    for limit in limits:
        found = batch_factors(remaining, digits, k, limit)
        for (i, d, q, winding), divisor in sorted(found.items()):
            print(f"proper_factor k={k} i={i} d={d} q={q} winding={winding} divisor={divisor}")
        remaining = [r for r in remaining if r not in found]
        print(f"limit={limit} k={k} newly_certified={len(found)} large_still_open={len(remaining)}",
              flush=True)
    if remaining and exact_last_cutoff:
        product = gmpy2.primorial(exact_last_cutoff)
        still_open = []
        for row in remaining:
            norm = exact_norm(row, digits)
            divisor = gmpy2.gcd(norm, product)
            print(f"exact_norm_gcd k={k} row={row} cutoff={exact_last_cutoff} gcd={divisor}")
            if divisor == 1 or divisor >= norm:
                still_open.append(row)
        remaining = still_open
    _, primes = stride_groups(10**k,isqrt(10**k))
    by_q = Counter(r[2] for r in remaining)
    print(f"remaining k={k} rows={remaining} "
          f"strides_without_large_unresolved={sum(q not in by_q for q in primes)}/{len(primes)}",
          flush=True)


def verify(k, digits, certificates):
    certified = {row: value for (scale, row), value in certificates.items() if scale == k}
    if not certified:
        print(f"verified_factors k={k} newly_composite=0 replaces_fermat=0")
        return
    events = set(summarize(k, digits))
    old_modulus = gmpy2.primorial(100000)
    modulus = old_modulus * prod(factor for factor, _ in certified.values())
    endpoints = {j for i, d, _, _ in certified for j in (i, i+d)}
    residues = prefix_residues(digits, endpoints, modulus)
    categories = Counter()
    for row, (factor, category) in certified.items():
        i, d, _, _ = row
        expected = "new" if i+d-k+1 > 65000 else "fermat"
        if (row not in events or i+d+1 >= 10**k or not 1 < factor
                or len(str(factor)) > i+d-k-2 or category != expected
                or any(factor % j == 0 for j in range(2, isqrt(factor)+1))):
            raise ArithmeticError(f"invalid new row or proper factor size: {row}")
        value = norm_mod(row, residues, modulus)
        if value % factor or gmpy2.gcd(value, old_modulus) != 1:
            raise ArithmeticError(f"factor failed or the row already had a certificate: {row}")
        categories[category] += 1
    print(f"verified_factors k={k} newly_composite={categories['new']} "
          f"replaces_fermat={categories['fermat']}", flush=True)


def all_hits(k, digits, limit, fermat_max_digits):
    n = 10**k
    h = isqrt(n)
    r, primes = stride_groups(n, h)
    owners = Counter(q*t for q in primes for t in range(1,r))
    product = gmpy2.primorial(limit)
    counts = Counter()
    for i, d, _, winding in close_pairs(digits, k, h):
        multiplicity = owners[d]
        if not multiplicity:
            continue
        p = gmpy2.mpz("1"+digits[:i+d])-gmpy2.mpz("1"+digits[:i])+winding
        den = gmpy2.mpz(10)**i * (gmpy2.mpz(10)**d-1)
        if gmpy2.gcd(p, den) > 1:
            category = "nonreduced"
        else:
            norm = abs(p*p-2*den*den)
            factor = gmpy2.gcd(norm, product)
            if 1 < factor < norm:
                category = "factor"
            elif ((fermat_max_digits is None or i+d-k+1 <= fermat_max_digits)
                    and norm > 2 and gmpy2.powmod(2,norm-1,norm) != 1):
                category = "fermat"
            else:
                category = "unresolved"
        counts[category] += multiplicity
    print(f"all_hits k={k} total={sum(counts.values())} nonreduced={counts['nonreduced']} "
          f"proper_factor={counts['factor']} fermat={counts['fermat']} unresolved={counts['unresolved']}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("k", type=int, nargs="+")
    parser.add_argument("--limits", type=int, nargs="+", default=[10**6,10**7])
    parser.add_argument("--exact-last-cutoff", type=int, default=0,
                        help="take a final gcd of each unresolved exact norm with one prime product")
    parser.add_argument("--verify", type=Path, help="verify a CSV of distinct new proper divisors")
    parser.add_argument("--all-hits", action="store_true",
                        help="check every candidate hit, allowing nonisolated events (k=4,5)")
    parser.add_argument("--fermat-max-digits", type=int,
                        help="optional size bound for Fermat tests in --all-hits mode")
    args = parser.parse_args()
    if (not all(4 <= k <= 8 for k in args.k) or not all(v > 100000 for v in args.limits)
            or args.exact_last_cutoff < 0):
        parser.error("use scales 4..8 and limits greater than the published 100000")
    if args.all_hits and (max(args.k)>5 or args.verify):
        parser.error("--all-hits supports k=4,5 and is separate from --verify")
    max_k = max(args.k)
    digits = certified_sqrt2(10**max_k+max_k+24)
    certificates = {}
    if args.verify:
        with args.verify.open(newline="") as source:
            for entry in csv.DictReader(source):
                key = int(entry["k"]), tuple(int(entry[name]) for name in ("i","d","q","winding"))
                if key in certificates:
                    parser.error(f"duplicate row in certificate file: {key}")
                certificates[key] = int(entry["divisor"]), entry["category"]
    for k in args.k:
        if args.all_hits:
            all_hits(k, digits, max(args.limits), args.fermat_max_digits)
        elif args.verify:
            verify(k, digits, certificates)
        else:
            report(k, digits, sorted(set(args.limits)), args.exact_last_cutoff)
