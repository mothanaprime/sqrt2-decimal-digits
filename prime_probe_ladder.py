"""Check short returns using two decimal digits at each power-of-ten offset."""

import argparse
from collections import Counter
from math import isqrt
from statistics import fmean, median

from prime_probe_overlap import distance, primes, tails


def two_digit_words(tail_floors, multiplier, scale):
    words = []
    for value in tail_floors:
        residue = (multiplier * value) % scale
        start, remainder = divmod(100 * residue, scale)
        if remainder + 100 * multiplier > scale:
            raise ArithmeticError("Increase precision near a two-digit word boundary")
        words.append(start)
    return words


def count_close_words(word_lists):
    """For each endpoint, intersect the possible earlier endpoints for all lists."""
    neighborhoods = []
    for words in word_lists:
        bins = [0] * 100
        for i, word in enumerate(words):
            bins[word] |= 1 << i
        masks = [sum(bins[(word + d) % 100] for d in range(-3, 4)) for word in range(100)]
        neighborhoods.append(masks)
    count = 0
    for i, word_tuple in enumerate(zip(*word_lists)):
        earlier = (1 << i) - 1
        for masks, word in zip(neighborhoods, word_tuple):
            earlier &= masks[word]
        count += bin(earlier).count("1")
    return count


def full_tables(sample):
    print("N raw3 lower_mean coarse_observed_mean upper_mean observed_min observed_max")
    for k in (2, 3):
        n = 10**k
        length = n // 100
        offsets = [0] + [10**s for s in range(k - 1)]
        scale = 10 ** (k + 22)
        tail_floors = tails(n, scale)
        lower = 0
        upper = 0
        raw = 0
        radius = 3 * scale // n
        for i, value in enumerate(tail_floors):
            for j in range(i):
                gap = distance(value - tail_floors[j], scale)
                if abs(gap - radius) <= 1:
                    raise ArithmeticError("Increase precision near an original-list boundary")
                raw += int(gap < radius)
                lower += max(0, 6 * scale // 100 - length * gap)
                upper += max(0, 8 * scale // 100 - length * gap)
        counts = []
        for p in sample:
            words = [two_digit_words(tail_floors, p + shift, scale) for shift in offsets]
            counts.append(count_close_words(words))
        print(n, raw, f"{lower / scale:.7f}", f"{fmean(counts):.7f}", f"{upper / scale:.7f}",
              min(counts), max(counts))


def candidate_tables(k, digits, n, r, steps):
    """Keep every row that can pass the two-digit test, including wraparound."""
    import numpy as np

    width = k + 7
    if width > 18:
        raise ValueError("The vectorized first pass needs k <= 11")
    scale = 10**width
    cutoff = 8 * scale // n
    chars = np.frombuffer(digits.encode("ascii"), dtype=np.uint8) - ord("0")
    coords = np.zeros(n, dtype=np.int64)
    for offset in range(width):
        coords *= 10
        coords += chars[offset : offset + n]

    # Every first-pass coordinate is truncated by < 1/scale. Thus a truly
    # admissible pair survives this enlarged cutoff, even at the circle seam.
    precise_width = k + 22
    precise_scale = 10**precise_width
    endpoint_values = {}
    rows = []
    raw_counts = [0] * len(steps)

    def exact_coord(i):
        if i not in endpoint_values:
            endpoint_values[i] = int(digits[i : i + precise_width])
        return endpoint_values[i]

    for owner, q in enumerate(steps):
        for t in range(1, r):
            d = q * t
            raw = np.abs(coords[d:] - coords[:-d])
            candidates = np.flatnonzero((raw <= cutoff + 1) | (raw >= scale - cutoff - 1))
            for i in candidates.tolist():
                j = i + d
                gap = distance(exact_coord(i) - exact_coord(j), precise_scale)
                lower = 3 * precise_scale // n
                upper = 8 * precise_scale // n
                if min(abs(gap - lower), abs(gap - upper)) <= 1:
                    raise ArithmeticError("Increase the precision near an original short-arc boundary")
                if gap < upper:
                    rows.append((owner, i, j))
                    raw_counts[owner] += int(gap < lower)
    return rows, raw_counts, endpoint_values, precise_scale


def stratified_primes(lower, upper, count):
    """Use the first prime after each left endpoint of equal-width strata."""
    if count < 1 or upper <= lower:
        raise ValueError("Invalid stratified-prime interval")
    trial_primes = primes(1, isqrt(upper))
    result = []
    for j in range(count):
        start = lower + j * (upper - lower) // count
        stop = lower + (j + 1) * (upper - lower) // count
        for candidate in range(max(2, start + 1), stop + 1):
            if all(candidate == q or candidate % q for q in trial_primes):
                result.append(candidate)
                break
        else:
            raise ValueError("A stratum has no prime")
    return result


def verify_complete_tables(k, r, steps, prime, expected):
    """Independently check every admissible pair using exact digits of each multiple."""
    import gmpy2
    import numpy as np

    n = 10**k
    scale = gmpy2.mpz(10) ** (n + 1)
    offsets = [0] + [10**s for s in range(k - 1)]
    word_lists = []
    for shift in offsets:
        radicand = 2 * ((prime + shift) * scale) ** 2
        root = gmpy2.isqrt(radicand)
        if not root**2 <= radicand < (root + 1)**2:
            raise ArithmeticError("Integer square-root certificate failed for a probe")
        digits = (root % scale).digits(10).zfill(n + 1)
        chars = np.frombuffer(digits.encode("ascii"), dtype=np.uint8) - ord("0")
        word_lists.append((10 * chars[:-1] + chars[1:]).astype(np.int16))
    for q, target in zip(steps, expected):
        total = 0
        for t in range(1, r):
            d = q * t
            keep = np.ones(n-d, dtype=np.bool_)
            for words in word_lists:
                gap = np.abs(words[d:] - words[:-d])
                keep &= (gap <= 3) | (gap >= 97)
            total += int(np.count_nonzero(keep))
        if total != target:
            raise ArithmeticError(f"Brute-force count disagrees at k={k}, p={prime}, q={q}")


def probe_step_counts(k, sample, verbose, verify=False):
    import numpy as np
    from prime_stride_counts import certified_sqrt2, stride_groups

    n = 10**k
    r, steps = stride_groups(n, isqrt(n))
    if r < 2 or not steps:
        raise ValueError("This scale has an empty step family")
    digits = certified_sqrt2(n + k + 22)
    rows, raw_counts, values, scale = candidate_tables(k, digits, n, r, steps)
    endpoints = sorted({i for _, left, right in rows for i in (left, right)})
    index = {i: position for position, i in enumerate(endpoints)}
    tail_floors = [values[i] for i in endpoints]
    left = np.array([index[i] for _, i, _ in rows], dtype=np.intp)
    right = np.array([index[j] for _, _, j in rows], dtype=np.intp)
    owners = np.array([owner for owner, _, _ in rows], dtype=np.intp)
    offsets = [0] + [10**s for s in range(k - 1)]
    counts = []
    for p in sample:
        close = np.ones(len(rows), dtype=np.bool_)
        for shift in offsets:
            words = np.array(two_digit_words(tail_floors, p + shift, scale), dtype=np.int16)
            gaps = np.abs(words[left] - words[right])
            close &= (gaps <= 3) | (gaps >= 97)
        counts.append(np.bincount(owners[close], minlength=len(steps)).tolist())

    minima = [min(row) for row in counts]
    # Predeclare a tie rule that never looks at sqrt(2)'s original short-arc counts.
    selected = [row.index(minimum) for row, minimum in zip(counts, minima)]
    selected_raw = [raw_counts[owner] for owner in selected]
    zero_counts = [sum(row[owner] == 0 for row in counts) for owner in range(len(steps))]
    best_fixed = zero_counts.index(max(zero_counts))
    best_raw = raw_counts.index(min(raw_counts))
    if verify:
        tested = sorted({0, len(sample) // 2, len(sample) - 1})
        for number in tested:
            verify_complete_tables(k, r, steps, sample[number], counts[number])
        print("all-row independent square-root verifications", [sample[j] for j in tested])
    print("probe_range", sample[0], sample[-1])
    print("N", n, "r", r, "q_count", len(steps), "all_D8", len(rows), "all_D3", sum(raw_counts))
    print("probes", len(sample), "min_K_hist", sorted(Counter(minima).items()))
    print("number_of_zero_q_per_probe", min(sum(v == 0 for v in row) for row in counts),
          median(sum(v == 0 for v in row) for row in counts),
          max(sum(v == 0 for v in row) for row in counts))
    print("selected_q_hist", sorted(Counter(steps[owner] for owner in selected).items()))
    print("selected_D3_hist", sorted(Counter(selected_raw).items()))
    if zero_counts[best_fixed]:
        print("best_fixed_q", steps[best_fixed], "zero_probes", zero_counts[best_fixed],
              "D3", raw_counts[best_fixed])
    else:
        print("no fixed q has a zero probe")
    print("least_D3_q", steps[best_raw], "D3", raw_counts[best_raw],
          "zero_probes", zero_counts[best_raw])
    if verbose:
        print("q D8 D3 zero_probes selected_probes")
        for index_q, q in enumerate(steps):
            print(q, int(np.count_nonzero(owners == index_q)), raw_counts[index_q],
                  zero_counts[index_q], selected.count(index_q))
    return steps, rows, raw_counts, counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--steps", nargs="+", type=int, metavar="K",
                        help="evaluate the original candidate prime-step tables at N=10^K")
    parser.add_argument("--lower", type=int, default=2000)
    parser.add_argument("--upper", type=int, default=4000)
    parser.add_argument("--stratified", type=int, nargs=3, metavar=("LOW_N", "HIGH_N", "COUNT"),
                        help="first prime of each stratum in (LOW_N*N,HIGH_N*N]")
    parser.add_argument("--verify", action="store_true",
                        help="recompute every q-row on three probes without the short-arc filter")
    parser.add_argument("--by-step", action="store_true", help="print every candidate step")
    args = parser.parse_args()
    if args.upper < 2:
        parser.error("The interval must contain a prime")
    sample = primes(args.lower, args.upper)
    if not sample:
        parser.error("The interval must contain a prime")
    if args.steps is None:
        if args.stratified or args.verify:
            parser.error("--stratified and --verify require --steps")
        full_tables(sample)
    else:
        for k in args.steps:
            if args.stratified:
                low, high, count = args.stratified
                sample = stratified_primes(low * 10**k, high * 10**k, count)
            probe_step_counts(k, sample, args.by_step, args.verify)


if __name__ == "__main__":
    main()
