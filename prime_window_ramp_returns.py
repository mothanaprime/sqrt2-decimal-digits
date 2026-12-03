"""Enclose the least ||(10^s-1)^2 10^i sqrt(2)|| on a finite time and shift range."""
import argparse
from math import gcd, isqrt

import numpy as np

from prime_stride_counts import certified_sqrt2, stride_groups


def refined_distance(digits, i, s, precision):
    unit = 10**precision
    tails = [int(digits[j:j+precision]) for j in (i, i+s, i+2*s)]
    value = (tails[0]-2*tails[1]+tails[2]) % unit
    middle = min(value, unit-value)
    return max(0, middle-2), middle+2


def phase_at_witness(digits, i, s):
    repunit = 10**s-1
    coefficient = repunit**2
    width = 2*s+55
    unit = 10**width
    word = int(digits[i:i+width])
    low = (2*coefficient*word+unit)//(2*unit)
    high = (2*coefficient*(word+1)+unit)//(2*unit)
    if low != high:
        raise ArithmeticError("the rational phase needs more certified digits")
    signed_low = coefficient*word-low*unit
    signed_high = signed_low+coefficient
    absolute_low = 0 if signed_low <= 0 <= signed_high else min(abs(signed_low), abs(signed_high))
    absolute_high = max(abs(signed_low), abs(signed_high))
    denominator = coefficient//gcd(low, coefficient)
    lift = denominator//gcd(denominator, repunit)
    return denominator, lift, absolute_low, absolute_high, unit


def witness_parent_distance(digits, n, i, precision):
    r, primes = stride_groups(n, isqrt(n))
    unit = 10**precision
    source = int(digits[i:i+precision])
    count, smallest = 0, unit
    for q in primes:
        for t in range(1, r):
            end = i+q*t
            if end >= n:
                break
            residue = (int(digits[end:end+precision])-source) % unit
            smallest = min(smallest, residue, unit-residue)
            count += 1
    if not count:
        return count, None
    return count, (max(0, smallest-1), smallest+1)


def scan(k, shifts, digits):
    n = 10**k
    width, precision = k-1, 24
    unit = 10**width
    raw = np.frombuffer(digits.encode("ascii"), dtype=np.uint8)-48
    best, runner_up = None, None
    candidates = 0
    for start in range(0, n, 1 << 18):
        stop = min(n, start+(1 << 18))
        extended = min(n, stop+2*shifts)-start
        words = np.zeros(extended, dtype=np.int32)
        for offset in range(width):
            words *= 10
            words += raw[start+offset:start+offset+extended]
        for s in range(1, shifts+1):
            size = min(stop, n-2*s)-start
            if size <= 0:
                break
            diff = words[:size]+words[2*s:2*s+size]-2*words[s:s+size]
            centered = (diff+unit//2) % unit - unit//2
            for offset in np.flatnonzero(np.abs(centered) <= 3):
                i = start+int(offset)
                lo, hi = refined_distance(digits, i, s, precision)
                candidate = (lo, hi, i, s)
                if best is None or candidate < best:
                    runner_up, best = best, candidate
                elif runner_up is None or candidate < runner_up:
                    runner_up = candidate
                candidates += 1
    if best is None or best[1] >= 10**(precision-width):
        raise ArithmeticError("the coarse filter did not certify the global minimum")
    minimum_low, upper, i, s = best
    if runner_up is not None and upper >= runner_up[0]:
        raise ArithmeticError("more digits are needed to separate the two least distances")
    b, lift, direct_low, direct_high, direct_unit = phase_at_witness(digits, i, s)
    if not minimum_low*direct_unit <= direct_low*10**precision <= direct_high*10**precision <= upper*direct_unit:
        raise ArithmeticError("direct multiplication did not confirm the enclosure")
    pairs = sum(max(0, n-2*s) for s in range(1, shifts+1))
    parents, parent_distance = witness_parent_distance(digits, n, i, precision)
    print(f"k={k} shifts={shifts} pairs={pairs} refined={candidates} "
          f"minimum=[{minimum_low},{upper}]*1e-{precision} i={i} s={s} "
          f"denominator={b} lift={lift} parent_pairs={parents} "
          f"parent_minimum={parent_distance}*1e-{precision}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("k", type=int, nargs="+")
    parser.add_argument("--shifts", type=int, default=128)
    args = parser.parse_args()
    if min(args.k)<3 or max(args.k)>8 or not 1 <= args.shifts <= 512:
        parser.error("use scales 3 through 8 and 1 through 512 shifts")
    digits = certified_sqrt2(10**max(args.k)+2*args.shifts+55)
    for k in args.k:
        scan(k, args.shifts, digits)
