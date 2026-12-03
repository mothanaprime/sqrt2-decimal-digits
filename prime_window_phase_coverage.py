"""Certify bounded-denominator rational phase coverage of isolated reduced sqrt(2) hits."""
import argparse
from collections import Counter
from fractions import Fraction
from math import gcd, isqrt

import gmpy2

from local_norm_factors import candidate_factors, norm_mod, prefix_residues
from prime_stride_counts import certified_sqrt2, stride_groups, summarize


def closest_phase(center, bound, coprime_ten):
    """Closest Farey fraction, optionally restricted to denominators coprime to 10."""
    nearest = center.limit_denominator(bound)
    a, b = nearest.as_integer_ratio()
    if not coprime_ten or gcd(b, 10) == 1:
        return nearest
    choices = []
    for sign in (-1, 1):
        # b*c-a*d=sign and the largest d <= bound give the adjacent Farey neighbor.
        residue = -sign * pow(a, -1, b) % b
        d = bound - (bound - residue) % b
        c = (a * d + sign) // b
        prev_num, prev_den = a, b
        while gcd(d, 10) != 1:
            step = (bound + prev_den) // d
            prev_num, c = c, step * c - prev_num
            prev_den, d = d, step * d - prev_den
        choices.append(Fraction(c, d))
    return min(choices, key=lambda f: abs(center-f))


def decimal_depth(distance):
    """Largest integer j with distance <= 10**(-j), for 0 < distance <= 1."""
    numerator, denominator = distance.as_integer_ratio()
    if not 0 < numerator <= denominator:
        raise ArithmeticError("expected a positive distance at most one")
    depth = len(str(denominator)) - len(str(numerator))
    return depth if numerator * 10**depth <= denominator else depth - 1


def certified_phase(digits, i, k, bound, coprime_ten):
    """Prove the nearest fraction and its depth on the actual irrational tail."""
    for width in (6*k+12, 12*k+40):
        word = digits[i:i+width]
        if len(word) < width:
            raise ArithmeticError("not enough certified digits to decide the phase")
        unit = 10**width
        lo = Fraction(int(word), unit)
        hi = lo + Fraction(1, unit)
        nearest = closest_phase(lo, bound, coprime_ten)
        if nearest != closest_phase(hi, bound, coprime_ten):
            continue
        # Its interval of nearestness is convex, so it wins throughout [lo,hi].
        if lo <= nearest <= hi:
            continue
        endpoint_depths = {decimal_depth(abs(x-nearest)) for x in (lo, hi)}
        if len(endpoint_depths) == 1:
            return nearest, endpoint_depths.pop()
    raise ArithmeticError(f"phase requires more precision at offset {i}")


def least_denominator(low, high, unit):
    """Find a least-denominator fraction in [low/unit,high/unit] meeting [0,1]."""
    if low <= 0:
        return 0, 1
    if high >= unit:
        return 1, 1
    a, b, c, d = 0, 1, 1, 1
    # Cross-products bounding the interval between Farey neighbors a/b and c/d.
    left_low, left_high = low, high
    right_low, right_high = unit-low, unit-high
    while True:
        if left_low > right_low:
            step = (left_low-1)//right_low
            a, b = a+step*c, b+step*d
            left_low, left_high = left_low-step*right_low, left_high-step*right_high
        elif right_high > left_high:
            step = (right_high-1)//left_high
            c, d = c+step*a, d+step*b
            right_low, right_high = right_low-step*left_low, right_high-step*left_high
        else:
            return a+c, b+d


def certified_minimum(digits, i, requested_depth):
    if requested_depth <= 0:
        return 0, 1
    for guard in (18, 48):
        width = requested_depth+guard
        word = digits[i:i+width]
        if len(word) != width:
            raise ArithmeticError("not enough digits for the minimum denominator")
        lower = gmpy2.mpz(word, 10)
        unit = gmpy2.mpz(10)**width
        radius = 10**guard
        numerator, denominator = least_denominator(lower-radius, lower+1+radius, unit)
        if ((lower+1-radius)*denominator <= numerator*unit
                <= (lower+radius)*denominator):
            return numerator, denominator
    raise ArithmeticError(f"minimum denominator ambiguous at {(i, requested_depth)}")


def square_grids(digits, i, k, depth, max_shift):
    width = 6*k+12
    unit = 10**width
    word = int(digits[i:i+width])
    radius = Fraction(1, 10**max(0, depth))
    lo, hi = Fraction(word, unit), Fraction(word+1, unit)
    accepted = []
    for s in range(1, max_shift+1):
        grid = (10**s-1)**2
        numerator = round(grid*lo)
        if numerator != round(grid*hi):
            raise ArithmeticError("square-grid nearest integer requires more precision")
        phase = Fraction(numerator, grid)
        near = max(0, lo-phase, phase-hi)
        far = max(abs(lo-phase), abs(hi-phase))
        if far <= radius:
            accepted.append(s)
        elif near <= radius:
            raise ArithmeticError("square-grid radius comparison requires more precision")
    return accepted


def report(k, digits, show_rows, minimum):
    n = 10**k
    slack = int(gmpy2.iroot(n, 3)[0])
    rows = sorted(summarize(k, digits))
    _, primes = stride_groups(n, isqrt(n))
    boundary = sum(i == 0 or i+d == n-1 for i,d,_,_ in rows)
    print(f"coverage k={k} strides={len(primes)} rows={len(rows)} boundary={boundary} D={slack}")
    factors = candidate_factors(1000)
    modulus = gmpy2.primorial(1000)
    covered_factors = {}
    for power in (1, 2):
        for coprime in (False, True):
            counts, witnesses = Counter(), []
            for row in rows:
                i, d, q, _ = row
                nearest, depth = certified_phase(digits, i, k, n**power, coprime)
                for D in (0, slack):
                    counts[D] += (depth >= d-D)
                witnesses.append((d-depth, i, q, d//q, depth, nearest))
                if depth >= d-slack and row not in covered_factors:
                    residues = prefix_residues(digits, {i, i+d}, modulus)
                    residue = norm_mod(row, residues, modulus)
                    # An interior isolated row has |norm| > 10**(i+d-k-2).
                    covered_factors[row] = next((p for p in factors
                        if residue % p == 0 and i+d+1 < n and len(str(p)) <= i+d-k-2), None)
                if show_rows:
                    print(f"row k={k} B=N^{power} coprime10={coprime} i={i} "
                          f"q={q} t={d//q} fractional_phase={nearest} depth={depth}")
            print(f"B=N^{power} coprime10={coprime} strict={counts[0]}/{len(rows)} "
                  f"slack={counts[slack]}/{len(rows)} "
                  f"min_needed_slack={min(witnesses) if witnesses else None}")
    print(f"covered_rows_and_certified_proper_norm_factors={covered_factors}", flush=True)
    max_shift = int(gmpy2.iroot(n, 15)[0])
    if (10**max_shift-1)**2 > n**2:
        raise ArithmeticError("the N² superset would not cover the square-grid test")
    square_covered = sum(bool(square_grids(digits, i, k, d-slack, max_shift))
                         for i, d, _, _ in covered_factors)
    print(f"relaxed_square_grid_coverage={square_covered}/{len(rows)} s_max={max_shift}")
    if minimum:
        for D in (0, slack):
            records = []
            for i, d, q, _ in rows:
                a, b = certified_minimum(digits, i, d-D)
                records.append((b, a, i, q, d//q))
                if show_rows:
                    print(f"minimum k={k} D={D} i={i} q={q} t={d//q} a0={a} b={b}")
            if records:
                b, a, i, q, t = min(records)
                print(f"global_minimum k={k} D={D} i={i} q={q} t={t} "
                      f"denominator_digits={len(str(b))} a0={a} b={b}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("k", type=int, nargs="+")
    parser.add_argument("--rows", action="store_true", help="print every nearest fraction and depth")
    parser.add_argument("--minimum", action="store_true", help="also determine the smallest covering denominator")
    args = parser.parse_args()
    if not all(4 <= k <= 8 for k in args.k):
        parser.error("supported scales are 4 through 8")
    max_k = max(args.k)
    certified_digits = certified_sqrt2(10**max_k + 12*max_k + 48)
    for k in args.k:
        report(k, certified_digits, args.rows, args.minimum)
