"""Exact integer checks of the modular criterion and two actual tail pairs."""

from fractions import Fraction
from math import gcd, isqrt
import sys


def strip_eleven(n):
    v = 0
    while n % 11 == 0:
        n //= 11
        v += 1
    return v, n % 11


def check_modular_criterion():
    checked = 0
    targets = (25, 27, 42, 57, 75, 78, 89, 98)
    lags = [*range(1, 32, 2), 33, 55, 121, 363]
    for d in lags:
        for e in lags:
            a = 10**d + 1
            b = 10**e + 1
            g = gcd(a,b)
            assert g == 10**gcd(d,e) + 1
            vd, ud = strip_eleven(d)
            ve, ue = strip_eleven(e)
            for s in range(4):
                for p in targets:
                    for r in targets:
                        compatible = ((b//g) * 10**s * p - (a//g) * r) % 99 == 0
                        predicted = (p-r) % 9 == 0 and vd == ve and (
                            (-1)**s * p * ue - r * ud
                        ) % 11 == 0
                        assert predicted == compatible
                        checked += 1
    return checked


def check_actual_pairs():
    # sqrt(242) = 11 sqrt(2), the genuine d=1 observable at j=0.
    precision = 180_012
    scale = 10**precision
    numerator = isqrt(242 * scale**2)
    assert numerator**2 < 242 * scale**2 < (numerator+1)**2
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    digits = str(numerator % scale).zfill(precision)
    word_scale = 10**12
    target = Fraction(75,99)
    samples = ((155_395,1), (145_188,2))
    for start, gap in samples:
        words = [int(digits[i:i+12]) for i in (start,start+gap)]
        upper = max(
            abs(Fraction(w + endpoint, word_scale) - target)
            for w in words for endpoint in (0,1)
        )
        if gap == 1:
            assert upper < Fraction(2,121) + Fraction(56,10**7)
        else:
            assert upper < Fraction(301,10**7)
            assert 99 * (10**gap+1) * upper < 1
        print(f"j={start}, gap={gap}, tails={words}, certified E < {upper}")


if __name__ == "__main__":
    count = check_modular_criterion()
    print(f"{count} integer compatibility checks")
    check_actual_pairs()
