"""Certify canonical Pell exponents and scalar residue matches on actual isolated rows."""
import argparse
from collections import Counter, defaultdict
from math import isqrt

import gmpy2

from prime_stride_counts import certified_sqrt2, summarize
from unit_window_periods import product


def canonical_exponent(row, digits, places=40):
    i, d, _, winding = row
    if len(digits) < i+d+places:
        raise ValueError("the two decimal intervals need a longer certified prefix")
    scale = 10**places
    left = int(digits[i:i+places])
    right = int(digits[i+d:i+d+places])
    center = abs(winding*scale - right + left)
    if center <= 1:
        raise ArithmeticError("tail enclosure crosses zero")
    root = isqrt(2*scale**2)
    rat = gmpy2.mpq
    # e = p - sqrt(2)*Q. Both omitted decimal tails belong to [0, 1).
    elo, ehi = rat(center-1, scale), rat(center+1, scale)
    # Bound (p + sqrt(2)*Q)/10^(i+d) using |e|<1 and i>=0.
    u_lo = 2*rat(root, scale)*(1-rat(1, 10**d)) - rat(1, 10**d)
    u_hi = 2*rat(root+1, scale)*(1-rat(1, 10**d)) + rat(1, 10**d)
    down = gmpy2.context(precision=180, round=gmpy2.RoundDown)
    up = gmpy2.context(precision=180, round=gmpy2.RoundUp)
    with down:
        num_lo = (i+d)*gmpy2.log(10) + gmpy2.log(gmpy2.mpfr(u_lo/ehi))
        den_lo = 2*gmpy2.log(gmpy2.mpfr(3+2*rat(root, scale)))
    with up:
        num_hi = (i+d)*gmpy2.log(10) + gmpy2.log(gmpy2.mpfr(u_hi/elo))
        den_hi = 2*gmpy2.log(gmpy2.mpfr(3+2*rat(root+1, scale)))
        upper = int(gmpy2.floor(num_hi/den_lo))
    if num_lo <= 0 or den_lo <= 0:
        raise ArithmeticError("logarithmic ratio requires positive endpoints")
    with down:
        lower = int(gmpy2.floor(num_lo/den_hi))
    if lower != upper:
        raise ArithmeticError(f"undecided canonical exponent at {(i, d)}")
    return lower


def unit_coefficient(n, modulus):
    unit = (gmpy2.mpz(3), gmpy2.mpz(2))
    result = (gmpy2.mpz(1), gmpy2.mpz(0))
    while n:
        if n & 1:
            result = product(result, unit, modulus)
        unit = product(unit, unit, modulus)
        n //= 2
    return result[1]


def lower_window_label(endpoint, k):
    """Floor of log(2*10^(endpoint+k))/(2 log(3+2 sqrt(2)))."""
    with gmpy2.context(precision=180, round=gmpy2.RoundDown):
        lo = gmpy2.log(2) + (endpoint+k)*gmpy2.log(10)
        base_lo = 2*gmpy2.log(3 + 2*gmpy2.sqrt(2))
    with gmpy2.context(precision=180, round=gmpy2.RoundUp):
        hi = gmpy2.log(2) + (endpoint+k)*gmpy2.log(10)
        base_hi = 2*gmpy2.log(3 + 2*gmpy2.sqrt(2))
        upper = int(gmpy2.floor(hi/base_lo))
    with gmpy2.context(precision=180, round=gmpy2.RoundDown):
        lower = int(gmpy2.floor(lo/base_hi))
    if lower != upper:
        raise ArithmeticError(f"undecided lower window label at {(endpoint, k)}")
    return lower


def rotation_spacing(size):
    """Certified lower bound for min_{0<h<size} ||h log_eta(10)||."""
    with gmpy2.context(precision=220, round=gmpy2.RoundDown):
        num_lo = gmpy2.log(10)
        den_lo = gmpy2.log(3 + 2*gmpy2.sqrt(2))
    with gmpy2.context(precision=220, round=gmpy2.RoundUp):
        num_hi = gmpy2.log(10)
        den_hi = gmpy2.log(3 + 2*gmpy2.sqrt(2))
        beta_hi = gmpy2.mpq(num_hi/den_lo)
    with gmpy2.context(precision=220, round=gmpy2.RoundDown):
        beta_lo = gmpy2.mpq(num_lo/den_hi)
    lo, hi = beta_lo, beta_hi
    prev_p, p, prev_q, q = 0, 1, 1, 0
    while True:
        term = lo // 1
        if term != hi // 1:
            raise ArithmeticError("continued-fraction interval needs more precision")
        if term*q + prev_q >= size:
            break
        prev_p, p = p, term*p + prev_p
        prev_q, q = q, term*q + prev_q
        lo, hi = 1/(hi-term), 1/(lo-term)
    if (q*beta_lo-p)*(q*beta_hi-p) <= 0:
        raise ArithmeticError("minimum rotation gap interval crosses zero")
    distance = min(abs(q*beta_lo-p), abs(q*beta_hi-p))
    return int(q), int(distance*100*size)


def summarize_windows(k, digits):
    rows = summarize(k, digits)
    groups = defaultdict(list)
    scalar_half = 0
    branches = Counter()
    for row in rows:
        q = row[2]
        m = canonical_exponent(row, digits)
        groups[q].append(m)
        endpoint = row[0]+row[1]
        if endpoint+1 < 10**k:
            branch = m - lower_window_label(endpoint, k)
            if branch not in (0, 1):
                raise ArithmeticError(f"exponent outside both inner window labels at {row}")
            branches[branch] += 1
        f = (gmpy2.mpz(10)**q-1)//9
        scalar_half += gmpy2.gcd(unit_coefficient(m, f), f)**2 >= f
    pairs = half = full = same_m = 0
    sixth = tenth = hundredth = 0
    for q, exponents in groups.items():
        f = (gmpy2.mpz(10)**q-1)//9
        counts = Counter(abs(m-n) for j,m in enumerate(exponents) for n in exponents[:j])
        for gap, multiplicity in counts.items():
            g = gmpy2.gcd(unit_coefficient(gap, f), f)
            pairs += multiplicity
            half += multiplicity * (g*g >= f)
            sixth += multiplicity * (g**6 >= f)
            tenth += multiplicity * (g**10 >= f)
            hundredth += multiplicity * (g**100 >= f)
            full += multiplicity * (g == f)
            same_m += multiplicity * (gap == 0)
    print(f"k={k} rows={len(rows)} scalar_half={scalar_half} same_group_pairs={pairs} "
          f"half_overlap={half} sixth_overlap={sixth} tenth_overlap={tenth} "
          f"hundredth_overlap={hundredth} full_overlap={full} equal_exponent={same_m} "
          f"interior_lower={branches[0]} interior_upper={branches[1]}",
          flush=True)
    gap_index, gap_units = rotation_spacing(10**k)
    endpoints = {i+d for i, d, _, _ in rows}
    print(f"k={k} distinct_endpoints={len(endpoints)} best_rotation_index={gap_index} "
          f"rotation_gap_lower={gap_units}/{100*10**k}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("k", nargs="+", type=int)
    args = parser.parse_args()
    if not all(4 <= k <= 11 for k in args.k):
        parser.error("the short-lag enumerator supports scales 4 through 11")
    digits = certified_sqrt2(10**max(args.k) + max(args.k) + 42)
    for k in args.k:
        summarize_windows(k, digits)
