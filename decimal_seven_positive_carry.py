"""Exact finite checks for the positive-digit seven carry bound; standard library only."""

from fractions import Fraction
from itertools import combinations_with_replacement
from math import sqrt


def weight5(digit):
    return 5 * digit + (36 if 1 <= digit <= 3 else 9 if digit == 7 else 0)


def potential5(carry):
    return (288, 18, 18, 0, 198, 108, 90, 0)[carry] if carry < 8 else 288


def costs(alphabet):
    # Each unordered pair of distinct positions has two ordered contributions.
    return [(a * b, 2 * (weight5(a) * weight5(b) - 25 * a * b))
            for a, b in combinations_with_replacement(alphabet, 2)]


def minimum_gains(terms, limit):
    """Minimum extra coefficient, scaled by 25, for every unordered sum q."""
    gains = [0] + [None] * limit
    for q in range(1, limit + 1):
        choices = [gains[q - value] + gain for value, gain in terms
                   if value <= q and gains[q - value] is not None]
        if choices:
            gains[q] = min(choices)
    return gains


def enumerate_large_products(terms, limit):
    # Every term is at least 16, so exhaustive multisets through size four suffice at 69.
    minima = [None] * (limit + 1)
    for size in range(limit // min(value for value, _ in terms) + 1):
        for multiset in combinations_with_replacement(terms, size):
            total = sum(value for value, _ in multiset)
            if total > limit:
                continue
            gain = sum(cost for _, cost in multiset)
            if minima[total] is None or gain < minima[total]:
                minima[total] = gain
    return minima


def certificate(gains):
    summary = []
    losses = []
    for s in range(1, 8):
        margins = []
        for t in range(1, 10 * s + 1):
            q = 10 * s - t
            if gains[q] is None:
                continue
            base = 25 * (18 * s - 72) + 5 * (potential5(t) - potential5(s))
            if base < 0:
                losses.append((s, t, q, Fraction(-base, 25)))
            margins.append(Fraction(base + gains[q], 25))
        assert min(margins) >= 0
        summary.append((len(margins), min(margins)))
    return summary, losses


def main():
    terms = costs(range(4, 10))
    gains = minimum_gains(terms, 69)
    assert gains == enumerate_large_products(terms, 69)
    summary, losses = certificate(gains)
    assert losses == [(3, 2, 28, Fraction(72, 5)), (4, 5, 35, Fraction(18))]
    assert sum(count for count, _ in summary) == 103
    full, _ = certificate(minimum_gains(costs(range(1, 10)), 69))
    assert sum(count for count, _ in full) == 280
    for a in range(1, 4):
        for b in range(1, 10):
            assert 2 * (weight5(a) * weight5(b) - 25 * a * b) >= 25 * Fraction(288, 5)
    cycle = [(2, 4, 4, 4), (4, 5, 5, 7), (5, 2, 6, 8)]
    for s, t, a, b in cycle:
        assert 10 * s - t == a * b
        assert (25 * (18 * s - 72) + 2 * (weight5(a) * weight5(b) - 25 * a * b)
                + 5 * (potential5(t) - potential5(s))) == 0
    c0 = Fraction(43966056087446806, 20147838920734525)
    # sqrt(36*C0) > sqrt(75) + (9/5)*0.1128, checked without irrational arithmetic.
    shift = Fraction(9, 5) * Fraction(1128, 10000)
    difference = 36 * c0 - 75 - shift**2
    assert difference > 0 and difference**2 > 4 * 75 * shift**2
    print("Large digits: (reachable transitions, minimum margin) for s=1,...,7")
    print([(count, str(margin)) for count, margin in summary])
    print("All digits:", sum(count for count, _ in full), "transitions")
    print("36 C0 =", float(36 * c0))
    print("K=75, lower coefficient =", (sqrt(36 * c0) - sqrt(75)) * 5 / 9)


if __name__ == "__main__":
    main()
