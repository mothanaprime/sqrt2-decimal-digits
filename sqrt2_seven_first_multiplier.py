"""Least positive k for which the fractional part of k*sqrt(2) starts with h sevens.

Use python3 sqrt2_seven_first_multiplier.py [h ...]. All comparisons are exact.
The default lengths are 1, 2, 3, 10, 100 and 1000. Coordinates (n,a,b)
also encode each answer as k=(a*q_n+b*q_(n-1))/9, where
(1+sqrt(2))**n = p_n+q_n*sqrt(2).
"""

import argparse
from math import isqrt


def pell_basis(scale):
    """Consecutive Pell units around the real scale, compared by parity."""
    n = 1
    p, q = 1, 1
    previous_p, previous_q = 1, 0
    # lambda**n = 2*p - (-1)**n * lambda**(-n), with 0<lambda**(-n)<1.
    while 2 * p < scale or (2 * p == scale and n % 2 == 0):
        previous_p, previous_q, p, q = p, q, p + 2 * q, p + q
        n += 1
    return n, p, q, previous_p, previous_q


def first_multiplier(h):
    if h < 1:
        raise ValueError("the requested prefix must be nonempty")
    scale = 10**h
    n, p, q, previous_p, previous_q = pell_basis(scale)
    det = p * previous_q - previous_p * q
    assert abs(det) == 1

    # Write Q=9k and P=9*floor(k*sqrt(2))+7. The target interval is
    # -7/T < Q*sqrt(2)-P < 2/T, T=10**h. The first convergent denominator
    # q_j>4T is <=12T and gives a 3/(2*q_j)-dense rotation grid. Thus the
    # least hit has k<=12T. For a hit write (P,Q)=a*v_n+b*v_(n-1).
    # Cramer's rule gives |a| < 7*q_(n-1)/T + 108*T/lambda**(n-1),
    # |b| < 7*q_n/T + 108*T/lambda**n. Since T<=lambda**n<lambda*T,
    # q_j <= (lambda**j+1)/(2*sqrt(2)) and T>=10, both are <300.
    # The unimodular matrix has inverse integral even modulo 9.
    a_residue = (7 * previous_q * det) % 9
    b_residue = (-7 * q * det) % 9
    radius = 300
    first_a = -radius + (a_residue + radius) % 9
    first_b = -radius + (b_residue + radius) % 9
    best = None
    for a in range(first_a, radius + 1, 9):
        for b in range(first_b, radius + 1, 9):
            big_q = a * q + b * previous_q
            if not 0 < big_q <= 108 * scale:
                continue
            k = big_q // 9
            if best is not None and k >= best[0]:
                continue
            big_p = a * p + b * previous_p
            lower = scale * big_p - 7
            if lower <= 0:
                continue
            if lower**2 < 2 * (scale * big_q)**2 < (scale * big_p + 2)**2:
                assert big_q % 9 == 0 and big_p % 9 == 7
                best = k, n, a, b
    if best is None:
        raise ArithmeticError("the proven search box contained no hit")
    k = best[0]
    assert isqrt(2 * (scale * k)**2) % scale == 7 * (scale - 1) // 9
    return best


def brute_first(h):
    scale = 10**h
    word = 7 * (scale - 1) // 9
    return next(k for k in range(1, 12 * scale + 1)
                if isqrt(2 * (k * scale)**2) % scale == word)


def decimal_text(value):
    """Print an arbitrarily long positive answer using bounded conversions."""
    chunks = []
    radix = 10**500
    while value >= radix:
        value, block = divmod(value, radix)
        chunks.append(str(block).zfill(500))
    return str(value) + "".join(reversed(chunks))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lengths", type=int, nargs="*", default=[1, 2, 3, 10, 100, 1000])
    lengths = parser.parse_args().lengths
    if any(h < 1 for h in lengths):
        parser.error("lengths must be positive")
    small = [brute_first(h) for h in range(1, 6)]
    assert small == [first_multiplier(h)[0] for h in range(1, 6)]
    print(f"Direct search for h=1..5: {small}")
    for h in lengths:
        k, n, a, b = first_multiplier(h)
        print(f"h={h} n={n} a={a} b={b}\nk={decimal_text(k)}")
