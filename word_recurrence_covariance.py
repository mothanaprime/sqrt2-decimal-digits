"""Exact finite checks of the three-word recurrence statistic."""
from fractions import Fraction
from math import isqrt


def totals(base, positions, precision, length, word, source, shifted, scale):
    bins = base**precision
    target_width = base**(precision - length)
    source_hits = [0] * precision
    shifted_hits = [0] * precision
    sizes = [0] * precision
    for i in range(positions):
        phase = i % precision
        sizes[phase] += 1
        source_hits[phase] += source * bins // scale == 0
        label = shifted * bins // scale
        shifted_hits[phase] += word * target_width < label < (word + 1) * target_width
        source = source * base % scale
        shifted = shifted * base % scale
    # Common denominator bins for the statistic in the note.
    width = target_width - 1
    return (sum((bins * a - n) * (bins * b - n * width)
                for a, b, n in zip(source_hits, shifted_hits, sizes))
            + positions * width)


def kernel_sum(base, positions, precision, length, word, x, scale):
    bins = base**precision
    left = scale * word // base**length
    right = scale * (word + 1) // base**length
    delta = scale // bins
    total = 0
    for _ in range(positions):
        total += max(0, min(delta, right - x) - max(0, left + delta - x))
        x = base * x % scale
    return Fraction(total, delta)


def exact_grids():
    cases = 0
    for base, n, m, h in [(2, 5, 2, 1), (3, 4, 2, 1), (2, 5, 3, 2)]:
        scale = base**(n + m)
        for x in [0, 1, scale // 2, scale - 1, scale // 3, scale // 7, 13]:
            for word in range(base**h):
                averaged = Fraction(sum(totals(base, n, m, h, word, u, (u + x) % scale, scale)
                                        for u in range(scale)), scale * base**m)
                assert averaged == kernel_sum(base, n, m, h, word, x, scale)
                cases += 1
    return cases


def decimal_example():
    n, m, word = 100, 2, 7
    scale = 10**(n + m + 14)
    primes = [p for p in range(20001, 40001) if all(p % d for d in range(2, isqrt(p) + 1))]
    total = 0
    for p in primes:
        first = isqrt(2 * (p * scale)**2) % scale
        second = isqrt(2 * ((p + 1) * scale)**2) % scale
        total += totals(10, n, m, 1, word, first, second, scale)
    x = isqrt(2 * scale**2) % scale
    ideal = kernel_sum(10, n, m, 1, word, x, scale)
    actual = str(x).zfill(n + m + 14)[:n].count(str(word))
    return len(primes), float(Fraction(total, len(primes) * 10**m)), float(ideal), actual


if __name__ == "__main__":
    print("Exact finite-grid identities:", exact_grids())
    print("Decimal sample (primes, statistic, ideal, actual digit count):", decimal_example())
