"""Exact short-lag counts on all candidate prime strides for sqrt(2).

Requires NumPy and gmpy2. Only one time block and its successor are sorted
at once. The decimal prefix comes from an exact integer square root.
"""
import argparse
from collections import Counter, defaultdict
from math import isqrt
from statistics import median

import gmpy2
import numpy as np

from short_lag_runs import label_period, tail_order


def certified_sqrt2(length):
    scale = gmpy2.mpz(10) ** length
    radicand = 2 * scale**2
    root = gmpy2.isqrt(radicand)
    if not root**2 <= radicand < (root + 1)**2:
        raise ArithmeticError("integer square-root certificate failed")
    return (root - scale).digits(10).zfill(length)


def stride_groups(size, horizon):
    lo, hi = 1, horizon + 1
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**10 <= size:
            lo = mid
        else:
            hi = mid
    r = lo
    primes = [q for q in range(horizon // (2*r) + 1, horizon // r + 1)
              if q >= 2 and all(q % h for h in range(2, isqrt(q) + 1))]
    return r, primes


def close_pairs(digits, k, horizon):
    size, width = 10**k, k + 7
    if width > 18 or len(digits) < size + width - 1:
        raise ValueError("width must fit int64 and the decimal prefix must cover all tails")
    period, radius = 10**width, 10**(width - k)
    for start in range(0, size, horizon):
        stop = min(start + 2*horizon - 1, size)
        chunk = np.frombuffer(digits[start:stop + width - 1].encode("ascii"),
                              dtype=np.uint8) - ord("0")
        count = stop - start
        coords = np.zeros(count, dtype=np.int64)
        for offset in range(width):
            coords *= 10
            coords += chunk[offset:offset + count]
        order = np.argsort(coords, kind="stable")
        sorted_coords = coords[order]
        circle = np.concatenate((sorted_coords, sorted_coords + period))
        for step in range(1, count):
            gaps = circle[step:step + count] - sorted_coords
            left = np.flatnonzero(gaps <= radius)
            if not left.size:
                break
            for u, v in zip(order[left], order[(left + step) % count]):
                i, j = sorted((int(u), int(v)))
                if i >= horizon or j-i >= horizon:
                    continue
                raw = int(coords[j]) - int(coords[i])
                delta = (raw + period//2) % period - period//2
                sign = 1 if delta > 0 else -1
                if delta == 0 or abs(delta) == radius:
                    direction = tail_order(digits, start+i+width, start+j+width)
                    if delta == 0:
                        sign = direction
                    elif direction == sign:
                        continue
                yield start+i, j-i, sign, (raw-delta)//period


def summarize(k, digits):
    size = 10**k
    horizon = isqrt(size)
    r, primes = stride_groups(size, horizon)
    owners = defaultdict(list)
    new_factors = {}
    for q in primes:
        new_factors[q] = (gmpy2.mpz(10)**q - 1)//9
        for t in range(1, r):
            owners[q*t].append(q)
    moduli = {d: gmpy2.mpz(10)**d - 1 for d in owners}
    all_lags = Counter()
    by_lag = defaultdict(list)
    cancelled = Counter()
    for i, d, sign, winding in close_pairs(digits, k, horizon):
        all_lags[d] += 1
        if d not in owners:
            continue
        word = digits[i:i+d]
        primitive = label_period(word, winding) == d
        numerator = gmpy2.mpz(word, 10) + winding
        unit_ten = (i == 0 or gmpy2.gcd(
            ord(digits[i+d-1]) - ord(digits[i-1]) + winding, 10) == 1)
        reduced = unit_ten and gmpy2.gcd(numerator, moduli[d]) == 1
        by_lag[d].append((i, sign, primitive, reduced, winding))
        for q in owners[d]:
            cancelled[q] += gmpy2.gcd(numerator, new_factors[q]) > 1

    shallow = Counter()
    isolated = isolated_reduced = 0
    reduced_rows = []
    longest = 0
    for d, events in by_lag.items():
        events.sort()
        left = 0
        while left < len(events):
            end = left + 1
            while (end < len(events) and events[end][0] == events[end-1][0] + 1
                   and events[end][1] == events[left][1]):
                end += 1
            length = end - left + k - 1
            longest = max(longest, length)
            if end == left + 1:
                isolated += len(owners[d])
                if events[left][3]:
                    isolated_reduced += len(owners[d])
                    for q in owners[d]:
                        reduced_rows.append((events[left][0], d, q, events[left][4]))
            if length < 6*k:
                shallow[d] += sum(event[2] for event in events[left:end])
            left = end
    totals = {q: sum(all_lags[q*t] for t in range(1, r)) for q in primes}
    best = min(primes, key=lambda q: (totals[q], q))
    print(f"k={k} N={size} H={horizon} r={r} primes={len(primes)} "
          f"all_lag_hits={sum(all_lags.values())}")
    print(f"group_totals min/median/max={totals[best]}/{median(totals.values())}/{max(totals.values())} "
          f"best_q={best} best_counts={[all_lags[best*t] for t in range(1,r)]}")
    print(f"all_group_hits={sum(totals.values())} "
          f"shallow_primitive={sum(shallow[d]*len(owners[d]) for d in by_lag)} "
          f"max_group_digit_run={longest} with_new_factor_cancelled={sum(cancelled.values())} "
          f"isolated={isolated} isolated_fully_reduced={isolated_reduced}")
    return reduced_rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("k", nargs="+", type=int)
    args = parser.parse_args()
    if not all(4 <= k <= 11 for k in args.k):
        parser.error("supported word lengths are 4 through 11")
    digits = certified_sqrt2(10**max(args.k) + max(args.k) + 22)
    for k in args.k:
        summarize(k, digits)
