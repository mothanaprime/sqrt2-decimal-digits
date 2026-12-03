"""Count distinct coefficients in the fixed-h sqrt(2) return problem."""

import argparse
from collections import defaultdict

import gmpy2
import numpy as np

from inverse_power_coverage import fractional_prefix


def target_word(coefficient, places):
    scale = 10**places
    root = gmpy2.isqrt(2 * gmpy2.mpz(coefficient * scale)**2)
    return int((-root - 1) % scale)


def find_returns(prefix, digits, starts, n):
    h = n // 3
    depth = n + h
    width = min(7, depth - 2)
    bins = defaultdict(list)
    mask = np.zeros(10**width, dtype=np.bool_)
    guard = depth + 5
    target = {}
    for ell in range(1, 10**h):
        if ell % 10 == 0:
            continue
        base = target_word(ell, width)
        target[ell] = target_word(ell, guard)
        for offset in (-1, 0, 1):
            label = (base + offset) % len(mask)
            bins[label].append(ell)
            mask[label] = True
    hits = {}
    total = 0
    for start in range(0, starts, 500_000):
        stop = min(start + 500_000, starts)
        codes = np.zeros(stop-start, dtype=np.int32)
        for j in range(width):
            codes *= 10
            codes += digits[start+j:stop+j]
        for offset in np.flatnonzero(mask[codes]):
            pos = start + int(offset)
            initial = int(prefix[pos:pos+guard])
            for ell in bins[codes[offset]]:
                places = guard
                word, ref = initial, target[ell]
                while True:
                    mod = 10**places
                    gap = abs((word-ref+mod//2) % mod-mod//2)
                    threshold = 27*10**(places-depth)
                    if gap != threshold:
                        if gap < threshold:
                            hits.setdefault(ell, pos)
                            total += 1
                        break
                    places += 8
                    if pos + places > len(prefix):
                        raise ValueError("additional prefix digits needed at an endpoint")
                    word = int(prefix[pos:pos+places])
                    ref = target_word(ell, places)
    return hits, total


def verify(n, ell, pos):
    coef = gmpy2.mpz(10)**pos + ell
    radicand = 2*coef**2
    root = gmpy2.isqrt(radicand)
    nearest = root + int(4*radicand > (2*root+1)**2)
    scale = 10**(n+n//3)
    if not (scale*nearest-27)**2 < scale**2*radicand < (scale*nearest+27)**2:
        raise ArithmeticError("squared norm certificate failed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("widths", type=int, nargs="+")
    parser.add_argument("--starts", type=int, default=112_000_000)
    parser.add_argument("--examples", type=int, default=2)
    args = parser.parse_args()
    if min(args.widths) < 3 or args.starts < 1 or args.examples < 0:
        parser.error("use n >= 3, a positive number of starts, and nonnegative examples")
    largest = max(args.widths)
    prefix = fractional_prefix(0, args.starts+largest+largest//3+50)
    digits = np.frombuffer(prefix.encode("ascii"), dtype=np.uint8) - ord("0")
    for n in args.widths:
        hits, total = find_returns(prefix, digits, args.starts, n)
        examples = []
        for ell, pos in list(hits.items())[:args.examples]:
            verify(n, ell, pos)
            examples.append((10**(n//3)-ell, pos))
        print(f"n={n} h={n//3} coefficients={len(hits)} time_pairs={total}"
              f" (k,I)={examples}", flush=True)
