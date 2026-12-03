"""Exact decimal check for the common multiplier in cross-stride interpolation."""
import argparse
from math import isqrt, prod

import gmpy2
import numpy as np


def minimum_return(k, width=15):
    n = 10**k
    # D is the largest integer satisfying D^10 k^5 <= N^2.
    d = isqrt(int(gmpy2.iroot(n*n, 5)[0]) // k)
    multiplier = prod(10**e-1 for e in range(1, d+1))
    length = n+width-1
    scale = gmpy2.mpz(10)**length
    squared = 2*(multiplier*scale)**2
    root = gmpy2.isqrt(squared)
    assert root**2 <= squared < (root+1)**2
    fractional = (root % scale).digits(10).zfill(length)
    digits = np.frombuffer(fractional.encode("ascii"), dtype=np.uint8)-ord("0")
    # For word w the true circle distance lies between m and m+1 units,
    # where m=min(w,10^width-w-1), also at zero and across the midpoint.
    smallest = 10**width
    position = 0
    for start in range(0, n, 1 << 20):
        stop = min(n, start+(1 << 20))
        prefix = np.zeros(stop-start, dtype=np.int64)
        for shift in range(width):
            prefix *= 10
            prefix += digits[start+shift:stop+shift]
        distance = np.minimum(prefix, 10**width-1-prefix)
        local = int(np.argmin(distance))
        if distance[local] < smallest:
            smallest = int(distance[local])
            position = start+local
    return d, multiplier, position, smallest


def longest_shift_match(digits, limit):
    """Largest overlap length L with digits[j:j+L] == digits[j+p:j+p+L]."""
    raw = np.frombuffer(digits.encode("ascii"), dtype=np.uint8)
    best = (0, 0, 0)
    for period in range(1, min(limit+1, raw.size)):
        block = raw[:-period] == raw[period:]
        width = 1
        if not block.any():
            continue
        while block.size > width:
            double = block[:-width] & block[width:]
            if not double.any():
                break
            block = double
            width *= 2
        for start in np.flatnonzero(block):
            start = int(start)
            if start and raw[start-1] == raw[start-1+period]:
                continue
            size = width
            while start+size+period < raw.size and raw[start+size] == raw[start+size+period]:
                size += 1
            if size > best[0]:
                best = size, period, start
    return best


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("k", type=int, nargs="+")
    parser.add_argument("--period-limit", type=int, default=0,
                        help="also scan the original digits for repetitions at these shifts")
    args = parser.parse_args()
    if min(args.k) < 1 or max(args.k) > 8:
        parser.error("the in-memory digit scan supports scales 1 through 8")
    if args.period_limit < 0:
        parser.error("the largest period must be nonnegative")
    if args.period_limit:
        from prime_stride_counts import certified_sqrt2
        original = certified_sqrt2(10**max(args.k))
    for k in args.k:
        d, multiplier, position, lower = minimum_return(k)
        print(f"k={k} D={d} multiplier_digits={len(str(multiplier))} "
              f"position_in_lowest_interval={position} "
              f"minimum_in=[{lower},{lower+1}]*1e-15", flush=True)
        if args.period_limit:
            length, period, start = longest_shift_match(original[:10**k], args.period_limit)
            print(f"k={k} shifts_through={args.period_limit} largest_matched_length={length} "
                  f"witness_shift={period} zero_based_start={start}", flush=True)
