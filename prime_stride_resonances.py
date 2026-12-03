"""Certify short integer relations for (10**q - 1) * sqrt(2)."""

from argparse import ArgumentParser
from math import isqrt


def group_size(n):
    """Compute floor(n**(1/10)) with integer comparisons."""
    lo, hi = 1, 2
    while hi**10 <= n:
        lo, hi = hi, 2 * hi
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if mid**10 <= n:
            lo = mid
        else:
            hi = mid
    return lo


def prime_steps(n):
    horizon, batch = isqrt(n), group_size(n)
    return (q for q in range(horizon // (2 * batch) + 1, horizon // batch + 1)
            if q > 1 and all(q % d for d in range(2, isqrt(q) + 1)))


def floor_sum(count, modulus, step, offset):
    """Sum floor((step*i+offset)/modulus) over 0 <= i < count."""
    total = 0
    while True:
        turns, step = divmod(step, modulus)
        total += turns * count * (count - 1) // 2
        turns, offset = divmod(offset, modulus)
        total += turns * count
        height = step * count + offset
        if height < modulus:
            return total
        count, offset = divmod(height, modulus)
        modulus, step = step, modulus


def first_relation(q, n, limit, radius):
    """Enclose both floor sums; increasing precision eventually separates every boundary."""
    if limit == 0:
        return None
    if 2 * radius >= n:
        return 1
    f = 10**q - 1
    scale = n * (limit + 1)**2

    def count_hits(length):
        nonlocal scale, frac
        while True:
            upper_step = frac + 1
            shift = radius * (scale // n)
            def shifted_sum(step, offset):
                # Include the multipliers 1,...,length.
                return floor_sum(length, scale, step, step + offset)
            lower = shifted_sum(frac, shift) - shifted_sum(upper_step, -shift)
            upper = shifted_sum(upper_step, shift) - shifted_sum(frac, -shift)
            if lower == upper:
                return lower
            scale *= 100
            frac = isqrt(2 * (scale * f)**2) % scale

    frac = isqrt(2 * (scale * f)**2) % scale
    if count_hits(limit) == 0:
        return None
    lo, hi = 0, limit
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if count_hits(mid):
            hi = mid
        else:
            lo = mid
    return hi


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("k", type=int, nargs="+")
    parser.add_argument("--radius", type=int, default=16, help="numerator C in C/N")
    parser.add_argument("--divisor", type=int, help="test through floor(N/divisor); default sqrt(N)")
    args = parser.parse_args()
    if min(args.k) < 1 or args.radius < 1:
        parser.error("k and radius must be positive")
    if args.divisor is not None and args.divisor < 1:
        parser.error("divisor must be positive")
    for k in args.k:
        n = 10**k
        limit = n // args.divisor if args.divisor is not None else isqrt(n)
        steps = list(prime_steps(n))
        bad = [(q, s) for q in steps
               if (s := first_relation(q, n, limit, args.radius)) is not None]
        print(f"k={k}, C={args.radius}, S={limit}, checked={len(steps)}, good={len(steps)-len(bad)}, "
              f"first witnesses (q,s)={bad}")
