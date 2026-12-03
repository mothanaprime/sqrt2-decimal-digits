"""Exact checks for fixed-sum and additive-energy bounds of missing-seven multipliers."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import sqrt

DIGITS = tuple(i for i in range(10) if i != 7)
PAIR_SUMS = Counter(a + b for a in DIGITS for b in DIGITS)
MATRICES = tuple(
    tuple(tuple(PAIR_SUMS[k + 10 * i - j] for i in range(2)) for j in range(2))
    for k in range(10)
)


def vertices(t):
    sq = t*t
    return ((26*t, t*(sq-50)), (4*sq-70, 4*sq-96), (2*sq+56, 4*sq-70))


def image(matrix, vector):
    return tuple(sum(a*b for a, b in zip(row, vector)) for row in matrix)


def certificate():
    lo, hi = F(855776, 100000), F(855777, 100000)
    assert 0 < lo**2 - 37 < hi**2 - 37
    assert (lo**2 - 37)**2 < 1313 < (hi**2 - 37)**2
    lower, upper = vertices(lo), vertices(hi)
    strict = 0
    for k, matrix in enumerate(MATRICES):
        for i in range(3):
            if (k, i) in ((4, 0), (4, 2), (5, 0)):
                continue  # These three equalities follow from rho^4=74 rho^2-56.
            target = (0, 0) if k == 4 else (2, 2) if k == 5 else (0, 2)
            value = image(matrix, upper[i])
            for j in range(2):
                assert 2*value[j] < lo*(lower[target[0]][j] + lower[target[1]][j])
                strict += 1
    print("strict rational coordinate comparisons:", strict)


def representation_counts(r):
    """row[j] counts pairs with this low suffix sum and outgoing carry j."""
    rows = [(1, 0)]
    for _ in range(r):
        rows = [(x*M[0][0] + y*M[1][0], x*M[0][1] + y*M[1][1])
                for M in MATRICES for x, y in rows]
    return [x for x, _ in rows] + [y for _, y in rows]


def energy_matrix():
    return [[sum(na*nb for a, na in PAIR_SUMS.items() for b, nb in PAIR_SUMS.items()
                 if a-b+j == 10*i) for i in (-1,0,1)] for j in (-1,0,1)]


def main():
    certificate()
    matrix = energy_matrix()
    assert matrix == [[146,430,80], [108,441,108], [80,430,146]]
    energy_row = [0, 1, 0]
    print("width max_pairs example_sum alternating_sum_counts energy")
    for width in range(1, 6):
        counts = representation_counts(width)
        if width <= 3:
            allowed = [int("".join(map(str, word))) for word in product(DIGITS, repeat=width)]
            brute = Counter(a+b for a in allowed for b in allowed)
            assert all(brute[s] == count for s, count in enumerate(counts))
        energy_row = [sum(energy_row[j]*matrix[j][i] for j in range(3)) for i in range(3)]
        assert sum(x*x for x in counts) == energy_row[1]
        best = max(counts)
        alternating = int(("54" * width)[:width])
        print(width, best, counts.index(best), counts[alternating], energy_row[1])
    rho = sqrt(37 + sqrt(1313))
    energy = (667 + sqrt(417745))/2
    print("growth constants:", rho, energy)


if __name__ == "__main__":
    main()
