"""Enumerate all possible divisors of three successive norms with both digits different from 7."""

import argparse
from collections import defaultdict
from decimal import Decimal, Inexact, localcontext
from functools import lru_cache
from math import gcd, isqrt, lcm


@lru_cache(None)
def scaled_squares(modulus):
    residues = set()
    value = 162 % modulus
    while value not in residues:
        residues.add(value)
        value = 100 * value % modulus
    return residues


def possible_divisors():
    possible = defaultdict(set)
    errors = [d-7 for d in range(10) if d != 7]
    for e in errors:
        for f in errors:
            product = abs(e * f * (10*e+f))
            divisors = {m for i in range(1, isqrt(product)+1) if product % i == 0
                        for m in (i, product//i) if gcd(m, 9) == 1}
            for m in divisors:
                for u in range(m):
                    if e*(20*u+9*e) % m or f*(200*u+180*e+9*f) % m:
                        continue
                    if u*u % m in scaled_squares(m):
                        possible[m].add((e+7, f+7))
                        break
    return possible


def certified_prefix(length):
    try:
        import gmpy2
    except ImportError:
        with localcontext() as ctx:
            ctx.prec = length + 15
            ctx.Emax = max(ctx.Emax, 2*length+20)
            ctx.Emin = -ctx.Emax
            scale = Decimal(1).scaleb(length)
            value = (Decimal(2).sqrt()*scale).to_integral_value(rounding="ROUND_FLOOR")
            ctx.prec = 2*length+15
            ctx.traps[Inexact] = True
            if not value**2 <= 2*scale**2 < (value+1)**2:
                raise ArithmeticError("uncertified square root prefix")
            return format(value, "f")[1:]
    scale = gmpy2.mpz(10)**length
    return gmpy2.isqrt(2*scale**2).digits(10)[1:]


def witnesses(digits, m, allowed_pairs):
    a, q = 1 % m, 9 % m
    consecutive = 0
    for n in range(len(digits)+1):
        if ((9*a+7)**2 - 2*q*q) % m == 0:
            consecutive += 1
            if consecutive >= 3:
                start = n-2
                pair = tuple(map(int, digits[start:n]))
                if pair in allowed_pairs:
                    yield start, digits[start:n]
        else:
            consecutive = 0
        if n < len(digits):
            a = (10*a+int(digits[n])) % m
            q = 10*q % m


def gcd_spectrum(digits, divisors):
    modulus = lcm(*divisors)
    a, q = 1, 9
    prev2, prev = 0, 0
    first = {}
    for n in range(len(digits)+1):
        norm = ((9*a+7)**2-2*q*q) % modulus
        if n >= 2 and digits[n-2] != "7" and digits[n-1] != "7":
            value = gcd(modulus, prev2, prev, norm)
            first.setdefault(value, n-2)
        prev2, prev = prev, norm
        if n < len(digits):
            a = (10*a+int(digits[n])) % modulus
            q = 10*q % modulus
    return sorted(first.items())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--digits", type=int, default=0)
    parser.add_argument("--spectrum", action="store_true",
                        help="compute exact missed-word gcds using the common modulus")
    args = parser.parse_args()
    if args.digits < 0:
        parser.error("prefix length must be nonnegative")
    divisors = possible_divisors()
    print("Possible divisors:", sorted(divisors))
    largest = max(divisors)
    print("Largest divisor:", largest, "digit pairs:", sorted(divisors[largest]))
    if args.digits:
        digits = certified_prefix(args.digits)
        print("Certified digits:", len(digits))
        matches = list(witnesses(digits, largest, divisors[largest]))
        print("Number of matches:", len(matches), "first (prefix length, pair):", matches[:3])
        if args.spectrum:
            print("Gcd and first prefix length:", gcd_spectrum(digits, divisors))
