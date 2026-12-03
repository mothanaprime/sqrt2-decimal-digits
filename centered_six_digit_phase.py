"""Exact arithmetic for the signed decimal coefficients around the digit 6."""

from fractions import Fraction as Q
from itertools import product
from math import sqrt


def directed_cost(coefficient, phase):
    """Sum the directed circle distances at successive decimal scales."""
    denominator = 10
    cost = Q(0)
    while Q(abs(coefficient), denominator) >= min(phase, 1 - phase):
        residue = Q(coefficient % denominator, denominator)
        cost += min(residue / phase, (1 - residue) / (1 - phase))
        denominator *= 10
    slope = 1 / (phase if coefficient >= 0 else 1 - phase)
    return cost + Q(10 * abs(coefficient), 9 * denominator) * slope


def primitive(k, a, b):
    phase = Q(2 * k % 3, 3)
    return directed_cost(6 * k * (a - 6) * (b - 6), phase)


def mixed(a, b):
    return sum(w * primitive(k, a, b) for k, w in
               [(1, Q(1, 4)), (5, Q(2, 3)), (25, Q(1, 12))])


def main():
    others = [i for i in range(10) if i not in (6, 7)]
    assert max(mixed(a, b) for a, b in product(others, repeat=2)) == Q(61, 40)
    assert max(mixed(7, a) for a in others) == Q(423, 400)
    assert mixed(7, 7) == 1
    assert Q(423, 400)**2 < Q(61, 40)
    assert max(primitive(5, a, b) for a, b in product(range(10), repeat=2)) == Q(177, 100)
    assert primitive(5, 5, 5) == primitive(5, 7, 7) == 1
    assert primitive(5, 5, 7) == Q(1, 2)
    assert all(primitive(k, 7, 7) == 1 for k in (1, 5, 25))
    c0 = Q(43966056087446806, 20147838920734525)
    gap = Q(2423, 10000)
    margin = c0 - Q(61, 40) - gap**2
    assert margin > 0 and margin**2 > 4 * Q(61, 40) * gap**2
    print("Maximum mixed costs:", Q(61, 40), Q(423, 400), 1)
    print("Single k=5 costs on -1,+1:", 1, Q(1, 2), 1)
    print("Conditional coefficients:", sqrt(c0) - sqrt(Q(61, 40)), (sqrt(5) - 1) / 2)
    print("Rows for individual non-6, non-7 weights")
    for a in others:
        row_max = max(mixed(a, b) for b in others)
        assert mixed(7, a)**2 <= row_max
        print(a, row_max)


if __name__ == "__main__":
    main()
