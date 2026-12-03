"""Exact circle counts for one and two overlapping one-sided square tests."""

from collections import Counter, defaultdict
from functools import lru_cache
from math import isqrt

from doubled_prefix_backward_sieve import norm_candidate, real_block


ALLOWED = tuple(v for v in range(100) if 7 not in divmod(v, 10))
STARTS = [v for v in ALLOWED if v - 1 not in ALLOWED]
ENDS = [v + 1 for v in ALLOWED if v + 1 not in ALLOWED]
RUNS = tuple(zip(STARTS, ENDS))
BOUNDARIES = tuple(sorted(set(ALLOWED) | {v + 1 for v in ALLOWED}))


def words_at_phase(phase, num, den):
    return [v for v in ALLOWED
            if (phase + num * (v + 1)) // den > (phase + num * v) // den]


def maximum_second_row(first_words, num, den):
    count = 0
    events = defaultdict(int)
    for v in first_words:
        for start, end in RUNS:
            left, right = 100 * v + start, 100 * v + end
            count += num * right // den - num * left // den
            events[-num * left % den] -= 1
            events[-num * right % den] += 1
    best = count
    for phase, increment in sorted(events.items()):
        if phase:  # floors at zero already include its jumps
            count += increment
            best = max(best, count)
    return best


def circle_certificates():
    endpoints = STARTS + ENDS
    assert len({28 * v % 99 for v in endpoints}) == len(endpoints) == 22
    histogram = Counter(len(words_at_phase(phase, 28, 99)) for phase in range(99))
    assert histogram == {22: 31, 23: 48, 24: 18, 25: 2}
    den = 10**16
    num = isqrt(2 * (den // 5)**2)
    min_gap, at = min((min(num * d % den, -num * d % den), d)
                      for d in range(1, 10001))
    assert min_gap > den // 20000  # larger than 0.00005
    phases = sorted({-num * v % den for v in BOUNDARIES})
    maxima = {}
    for phase in phases:
        words = words_at_phase(phase, num, den)
        maxima[len(words)] = max(maxima.get(len(words), 0),
                                 maximum_second_row(words, num, den))
    assert len(phases) == 92 and maxima == {22: 519, 23: 544, 24: 566, 25: 588}
    print("99-cell histogram:", dict(sorted(histogram.items())))
    print("92-cell two-row maxima:", dict(sorted(maxima.items())))
    print("Minimum gap numerator, denominator, index:", min_gap, den, at)


def candidates(base, scale_squared):
    floors = {v: norm_candidate(100 * base + v, scale_squared) - 1
              for v in BOUNDARIES}
    return [v for v in ALLOWED if floors[v + 1] > floors[v]]


def exact_count(base, scale_squared):
    return sum(norm_candidate(100 * base + end, scale_squared)
               - norm_candidate(100 * base + start, scale_squared)
               for start, end in RUNS)


def small_scales():
    # The one-row maxima below are checked even when a two-row branch is pruned.
    maxima = []
    for m in range(1, 7):
        q = 10**m
        scale_squared = (10 * q)**2
        next_scale_squared = 100 * scale_squared

        @lru_cache(maxsize=None)
        def count_child(base):
            return exact_count(base, next_scale_squared)

        single = double = 0
        witness = 0
        for base in range(q // 10):
            count = exact_count(base, scale_squared)
            single = max(single, count)
            if count * 25 <= double:
                continue
            words = candidates(base, scale_squared)
            total = sum(count_child((100 * base + v) % q) for v in words)
            if total > double:
                double, witness = total, base
        print(f"m={m}: max one={single}, max two={double}, two-row base={witness}")
        maxima.append((single, double))
        count_child.cache_clear()
    assert maxima == [(21, 479), (23, 530), (24, 562),
                      (25, 587), (25, 587), (25, 588)]


def witness_counts(m, base):
    q = 10**m
    scale_squared = (10 * q)**2
    first = candidates(base, scale_squared)
    second = sum(exact_count((100 * base + v) % q, 100 * scale_squared)
                 for v in first)
    return len(first), second


def fixed_residue_checks():
    for m in (1, 2, 3, 4, 7, 27, 100, 300):
        q = 10**m
        scale_squared = (10 * q)**2
        prefix, block = real_block(m)
        base = block - block % 100
        residue = (2 * q**2 - prefix**2) % 29
        passed = []
        for b in range(base, base + 100):
            k = norm_candidate(b, scale_squared)
            if k < norm_candidate(b + 1, scale_squared) and k % 29 == residue:
                passed.append(b - base)
        assert passed == [block % 100]
    print("Specified residue mod 29 selected exactly the real pair at eight scales.")


if __name__ == "__main__":
    circle_certificates()
    small_scales()
    witness = "42134015319"
    for m in range(1, 6):
        b = int(witness[m:2 * m + 1])
        scale_squared = 10**(2 * m + 2)
        assert norm_candidate(b + 1, scale_squared) > norm_candidate(b, scale_squared)
    assert witness_counts(6, 15319) == (25, 588)
    _, actual_block = real_block(91)
    assert actual_block % 100 == 50
    assert witness_counts(91, actual_block // 100) == (25, 587)
    print("42134015319 passed its first five rows, then attained 25/588.")
    print("Real row 91 attained 25/587.")
    fixed_residue_checks()
