"""Exact certificate for the finite Fourier weight in binary-fourier-convolution-weight.md."""

from fractions import Fraction
from math import comb


COSINE = [
    100010, 192152, 170338, 139052, 104170, 71400, 44957, 26825,
    16729, 12726, 12133, 12467, 12082, 10405, 7739, 4835, 2418, 876, 175,
]
SINE_BOUND = 251135


def bernstein_controls(chebyshev):
    """Convert sum a_n T_n(2u-1) to Bernstein controls on 0 <= u <= 1."""
    degree = len(chebyshev) - 1
    previous = [1] + [0] * degree
    current = [-1, 2] + [0] * (degree - 1)
    powers = [chebyshev[0]] + [0] * degree
    for coefficient in chebyshev[1:]:
        powers = [p + coefficient * t for p, t in zip(powers, current)]
        next_term = [4 * shifted - 2 * same - old
                     for shifted, same, old in zip([0] + current, current, previous)]
        previous, current = current, next_term
    return [sum(Fraction(powers[i] * comb(k, i), comb(degree, i)) for i in range(k + 1))
            for k in range(degree + 1)]


def certify_positive(controls, depth=0):
    """Use midpoint Bernstein subdivision; return the number of leaves and deepest leaf."""
    if min(controls) >= 0:
        return 1, depth
    if depth == 7:
        raise ArithmeticError("negative Bernstein control at the specified depth")
    rows = [controls]
    while len(rows[-1]) > 1:
        row = rows[-1]
        rows.append([(x + y) / 2 for x, y in zip(row, row[1:])])
    left = certify_positive([row[0] for row in rows], depth + 1)
    right = certify_positive([row[-1] for row in reversed(rows)], depth + 1)
    return left[0] + right[0], max(left[1], right[1])


def main():
    sine_margin = [SINE_BOUND] + [
        (-1) ** ((n + 1) // 2) * a if n % 2 else 0 for n, a in enumerate(COSINE[1:], 1)
    ]
    for label, coefficients in [("cosine weight", COSINE), ("sine margin", sine_margin)]:
        leaves, depth = certify_positive(bernstein_controls(coefficients))
        print(f"{label}: {leaves} intervals, maximum depth {depth}")
    # The classical upper bound pi < 355/113 gives a rational lower integral.
    lower_integral = Fraction(113, 355) * sum(
        Fraction(2 * COSINE[n], n) for n in range(1, len(COSINE), 2)
    )
    denominator = SINE_BOUND + sum(COSINE[::2])
    constant = 2 + 2 * (lower_integral - COSINE[0]) / denominator
    assert constant == Fraction(4757987421828, 2180469296005)
    print(f"squared count constant {constant} = {float(constant):.12f}")


if __name__ == "__main__":
    main()
