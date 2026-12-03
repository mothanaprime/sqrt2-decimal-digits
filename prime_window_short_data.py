"""Count common-start witnesses and actual short-lag returns for sqrt(2)."""

import argparse
import re
from collections import Counter, defaultdict
from itertools import combinations
from math import isqrt
from pathlib import Path

import gmpy2
import numpy as np

from prime_stride_counts import certified_sqrt2, close_pairs, stride_groups
from short_lag_runs import run_profile, tail_order


def verified_prefix(length, cache):
    if cache is None:
        return certified_sqrt2(length)
    with cache.open("rb") as stream:
        digits = stream.read(length)
    if len(digits) != length or not digits.isdigit():
        raise ValueError(f"expected at least {length} decimal digits in {cache}")
    scaled = gmpy2.mpz(b"1" + digits)
    radicand = 2 * gmpy2.mpz(10) ** (2 * length)
    if not scaled**2 <= radicand < (scaled + 1)**2:
        raise ArithmeticError("cached digits fail the integer square-root inequalities")
    return digits.decode("ascii")


def numerator_odd(digits, i, d, winding):
    left = int(digits[i - 1]) if i else 1
    right = int(digits[i + d - 1])
    return (right - left + winding) % 2 == 1


def below_decimal_radius(digits, i, s, u):
    """Strict circular distance below 10**(-u), including carry and wrap."""
    j = i + s
    if j + u > len(digits):
        raise ArithmeticError("more certified digits are needed for this precision")
    period = 10**u
    raw = int(digits[j:j+u]) - int(digits[i:i+u])
    delta = (raw + period//2) % period - period//2
    if delta == 0:
        return True
    if abs(delta) > 1:
        return False
    return tail_order(digits, i+u, j+u) == -delta


def seed_positions(k, seed, cap, digits):
    """Scan a 10**k prefix at a possibly coarser 10**(-seed) radius."""
    size, width = 10**k, 10**seed
    horizon = max(cap+1, isqrt(width))
    for start in range(0, size, width):
        stop = start + width
        chunk = digits[start:stop+seed+22]
        for local, s, _, _ in close_pairs(chunk, seed, horizon):
            if s <= cap:
                yield start+local, s
        # Earlier endpoint in this chunk, later endpoint in any subsequent
        # chunk. Each crossing belongs to the chunk of its earlier endpoint.
        for i in range(max(start, stop-cap), stop):
            for s in range(stop-i, min(cap, size-i-1)+1):
                if below_decimal_radius(digits, i, s, seed):
                    yield i, s


def depth_profile(k, digits, cap=64):
    """For each lag return (deepest exponent, first start, number tied)."""
    size = 10**k
    pending = set(range(1, cap+1))
    results = {}
    k_hits = Counter()
    for seed in range(k-1, 0, -1):
        for i, s in seed_positions(k, seed, cap, digits):
            if s not in pending:
                continue
            if not below_decimal_radius(digits, i, s, seed):
                raise ArithmeticError(f"enumerator returned a false hit at {(i, s, seed)}")
            u = seed
            while below_decimal_radius(digits, i, s, u+1):
                u += 1
            if u >= k:
                k_hits[s] += 1
            if s not in results or u > results[s][0]:
                results[s] = u, i, 1
            elif u == results[s][0]:
                _, first, count = results[s]
                results[s] = u, min(first, i), count+1
        pending.difference_update(results)
        if not pending:
            break
    for s in pending:
        results[s] = 0, 0, size-s
    return results, sum(k_hits.values())


def check_depths_on_grid(k, digits, expected, expected_total):
    """Cross-check every lag and start using independent 18-digit intervals."""
    size, width, period = 10**k, 18, 10**18
    cap = max(expected)
    seed = min(k, *(depth for depth, _, _ in expected.values()))
    radius = 10**(width-seed)
    found, total = {}, 0
    for start in range(0, size, 250000):
        stop = min(start+250000, size)
        end = min(stop+cap, size)
        block = np.frombuffer(digits[start:end+width-1].encode("ascii"), dtype=np.uint8) - 48
        coords = np.zeros(end-start, dtype=np.int64)
        for j in range(width):
            coords *= 10
            coords += block[j:j+coords.size]
        for s in range(1, cap+1):
            count = max(0, min(stop-start, end-start-s))
            gap = np.abs(coords[s:s+count] - coords[:count])
            for offset in np.flatnonzero((gap <= radius) | (gap >= period-radius)):
                i = start+int(offset)
                raw = int(gap[offset])
                m, w = min(raw, period-raw), width
                # The exact distance times 10**w is strictly within 1 of m.
                # Refine only if this interval straddles a decimal threshold.
                while m == 0 or m == 10**(len(str(m))-1):
                    w += 4
                    if i+s+w > len(digits):
                        raise ArithmeticError("additional certified digits needed for grid check")
                    raw = abs(int(digits[i+s:i+s+w])-int(digits[i:i+w]))
                    m = min(raw, 10**w-raw)
                u = w-len(str(m))
                total += u >= k
                best, first, ties = found.get(s, (-1, i, 0))
                if u > best:
                    found[s] = u, i, 1
                elif u == best:
                    found[s] = u, min(i, first), ties+1
    if found != expected or total != expected_total:
        raise ArithmeticError("full grid check disagrees with block sorting")


def report_depths(k, digits, check_grid=False, cap=64):
    results, total = depth_profile(k, digits, cap=cap)
    if check_grid:
        check_depths_on_grid(k, digits, results, total)
        print(f"k={k} independent_grid_check=all_{cap}_lags", flush=True)
    u = max(row[0] for row in results.values())
    winners = [(i, s, count) for s, (depth, i, count) in results.items() if depth == u]
    first_i, first_s, _ = min(winners)
    d = isqrt(isqrt(10**k))
    # (sqrt(8) D**(3/16))**16 = 8**8 D**3; no floating rounding.
    largest_period = 0
    while (largest_period+1)**16 <= 8**8 * d**3:
        largest_period += 1
    print(f"k={k} deepest_u={u} first_i={first_i} first_s={first_s} "
          f"ties={sum(n for _, _, n in winners)} k_hits={total} "
          f"period_floor={largest_period}", flush=True)
    for s, (depth, i, count) in sorted(results.items()):
        print(f"  s={s} u={depth} first_i={i} ties={count}")


def measure(k, digits, check_bins=False):
    size = 10**k
    horizon = isqrt(size)
    r, primes = stride_groups(size, horizon)
    owners = {}
    for q in primes:
        for t in range(1, r):
            d = q*t
            if d in owners:
                raise ArithmeticError("a candidate lag was assigned twice")
            owners[d] = q

    lag_counts = Counter()
    even_lag_counts = Counter()
    hits = {}
    at_start = defaultdict(list)
    unrestricted = defaultdict(list)
    candidate_count = odd_count = 0
    for i, d, sign, winding in close_pairs(digits, k, horizon):
        key = i, d
        if key in hits:
            raise ArithmeticError(f"duplicate actual hit at {key}")
        odd = numerator_odd(digits, i, d, winding)
        hits[key] = odd
        unrestricted[i, sign].append((d, odd))
        lag_counts[d] += 1
        if not odd:
            even_lag_counts[d] += 1
        if d in owners:
            candidate_count += 1
            odd_count += odd
            at_start[i, sign].append((d, odd))

    def witness_counts(buckets):
        witnesses = Counter()
        odd_witnesses = Counter()
        short_edges = set()
        odd_short_edges = set()
        for (i, _), rows in buckets.items():
            for (d, odd1), (e, odd2) in combinations(sorted(rows), 2):
                h = e - d
                key = i+d, h
                if key not in hits or hits[key] != (odd1 != odd2):
                    raise ArithmeticError(f"missing hit or incorrect parity at {key}")
                witnesses[h] += 1
                short_edges.add(key)
                if odd1 and odd2:
                    odd_witnesses[h] += 1
                    odd_short_edges.add(key)
        return witnesses, odd_witnesses, short_edges, odd_short_edges

    witnesses, odd_witnesses, short_edges, odd_short_edges = witness_counts(at_start)
    all_witnesses, all_odd, _, _ = witness_counts(unrestricted)

    if check_bins:
        profile = run_profile(k, horizon, k+7, digits)
        if lag_counts != profile.lag_hits:
            raise ArithmeticError("sliding-bin lag counts disagree with block sorting")
        print(f"k={k} sliding_bin_check=all_{horizon-1}_lags", flush=True)

    print(f"k={k} N={size} H={horizon} r={r} q={len(primes)} "
          f"candidate_lags={len(owners)} edges={candidate_count} odd_edges={odd_count} "
          f"unrestricted_witnesses={sum(all_witnesses.values())} "
          f"unrestricted_odd_pairs={sum(all_odd.values())}",
          flush=True)
    for cap in (16, 64, horizon - 1):
        lags = range(1, cap+1)
        best = max(lags, key=lag_counts.__getitem__)
        ties = [h for h in lags if lag_counts[h] == lag_counts[best]]
        print(f"  h<={cap} hits={sum(lag_counts[h] for h in lags)} "
              f"even_hits={sum(even_lag_counts[h] for h in lags)} "
              f"max={lag_counts[best]} first_max_h={best} max_ties={len(ties)} "
              f"witnesses={sum(witnesses[h] for h in lags)} "
              f"odd_pair_witnesses={sum(odd_witnesses[h] for h in lags)} "
              f"distinct_short_edges={sum(h <= cap for _, h in short_edges)} "
              f"distinct_odd_short_edges={sum(h <= cap for _, h in odd_short_edges)}",
              flush=True)


def balanced_word(word):
    """Check the factor counts of the larger digit in a binary word."""
    high = max(word)
    sums = [0]
    for digit in word:
        sums.append(sums[-1] + (digit == high))
    for length in range(1, len(word)):
        counts = [sums[i+length] - sums[i] for i in range(len(word)-length+1)]
        if max(counts) - min(counts) > 1:
            return False
    return True


def adjacent_spans(digits):
    """Longest spans over adjacent digits, with and without a balance requirement."""
    start = last_run = 0
    pair = prev = -1
    longest = balanced = (0, 0)  # length, earliest starting offset
    for i, digit in enumerate(digits):
        if digit != prev:
            if abs(digit-prev) == 1:
                new_pair = min(digit, prev)
                if new_pair != pair:
                    start = last_run
                pair = new_pair
            else:
                start, pair = i, -1
            last_run, prev = i, digit
        length = i+1-start
        if length > longest[0]:
            longest = length, start
        if length > balanced[0]:
            for n in range(length, balanced[0], -1):
                j = i+1-n
                if balanced_word(digits[j:i+1]):
                    balanced = n, j
                    break
    return longest, balanced


def balanced_by_direct_counts(word):
    high = bytes([max(word)])
    for length in range(1, len(word)):
        counts = [word[j:j+length].count(high) for j in range(len(word)-length+1)]
        if max(counts) - min(counts) > 1:
            return False
    return True


def regex_adjacent_spans(digits, lower):
    """Independently enumerate long maximal matches for all nine alphabets."""
    longest = balanced = (0, 0)
    for digit in range(9):
        pattern = rb"[%d%d]{%d,}" % (digit, digit+1, lower)
        for match in re.finditer(pattern, digits):
            left, end = match.span()
            if end-left > longest[0] or (end-left == longest[0] and left < longest[1]):
                longest = end-left, left
            for n in range(end-left, max(lower, balanced[0])-1, -1):
                for j in range(left, end-n+1):
                    if balanced_by_direct_counts(digits[j:j+n]):
                        if n > balanced[0] or (n == balanced[0] and j < balanced[1]):
                            balanced = n, j
    return longest, balanced


def report_adjacent(k, digits):
    prefix = digits[:10**k].encode("ascii")
    results = adjacent_spans(prefix)
    if regex_adjacent_spans(prefix, results[1][0]) != results:
        raise ArithmeticError("adjacent-digit scan and regular-expression search disagree")
    for name, (length, start) in zip(("adjacent", "balanced"), results):
        word = prefix[start:start+length].decode("ascii")
        print(f"k={k} kind={name} length={length} first_i={start} word={word}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("k", type=int, nargs="+")
    parser.add_argument("--digits", type=Path,
                        help="raw fractional digits to verify instead of generating them")
    parser.add_argument("--check-bins-through", type=int, default=0, metavar="K",
                        help="check each lag at scales k <= K with a second enumeration")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--depths", action="store_true",
                      help="compute each individual maximum and their collective maximum")
    mode.add_argument("--adjacent", action="store_true",
                      help="find the longest adjacent-digit spans, including the balanced case")
    parser.add_argument("--depth-cap", type=int, default=64, metavar="S",
                        help="largest lag for the precision census (default 64)")
    args = parser.parse_args()
    if not all(4 <= k <= 11 for k in args.k):
        parser.error("the enumerator supports scales 4 through 11")
    if not 1 <= args.depth_cap < 10**min(args.k):
        parser.error("the lag cap must be positive and smaller than the prefix")
    digits = verified_prefix(10**max(args.k) + max(args.k) + 22, args.digits)
    for k in args.k:
        if args.adjacent:
            report_adjacent(k, digits)
        elif args.depths:
            report_depths(k, digits, check_grid=(k <= args.check_bins_through), cap=args.depth_cap)
        else:
            measure(k, digits, check_bins=(k <= args.check_bins_through))
