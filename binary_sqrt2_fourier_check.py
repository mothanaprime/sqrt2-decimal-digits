"""Check the two trigonometric inequalities in binary-sqrt2-fourier-liminf.md."""

from fractions import Fraction
from math import comb, gcd


COSINE = (
    139250, 267503, 236952, 192999, 143950, 97959, 61060, 36052, 22467,
    17448, 17104, 17862, 17393, 14922, 10953, 6634, 3074, 871, 0, 0,
    301, 503, 475, 296, 107, 0, -20, 0, 17, 15, 6,
)
SINE_ODD = (
    267503, 192999, 97959, 36052, 17448, 17862, 14922, 6634,
    871, 0, 503, 296, 0, 0, -15,
)
SINE_BOUND = 346940


def bernstein_on_unit_interval(chebyshev):
    """Convert sum c_j T_j(2t-1) to equally scaled integer Bernstein coefficients."""
    degree = len(chebyshev) - 1
    previous = [0] * (degree + 1)
    current = [1] + [0] * degree
    power = [0] * (degree + 1)
    for j, coefficient in enumerate(chebyshev):
        for i in range(j + 1):
            power[i] += coefficient * current[i]
        if j == 0:
            following = [-1, 2] + [0] * (degree - 1)
        else:
            following = [
                (4 * current[i - 1] if i else 0) - 2 * current[i] - previous[i]
                for i in range(degree + 1)
            ]
        previous, current = current, following

    denominators = [comb(degree, j) for j in range(degree + 1)]
    scale = 1
    for denominator in denominators:
        scale *= denominator // gcd(scale, denominator)
    return [
        sum(power[j] * comb(k, j) * (scale // denominators[j]) for j in range(k + 1))
        for k in range(degree + 1)
    ]


def certify(coefficients, depth=0):
    """Check nonnegativity by exact dyadic subdivision. Return leaf count and max depth."""
    if min(coefficients) >= 0:
        return 1, depth
    if depth >= 24 or min(coefficients[0], coefficients[-1]) < 0:
        raise ValueError("nonnegativity could not be certified")
    degree = len(coefficients) - 1
    left, right = [], []
    row = coefficients
    for shift in range(degree, -1, -1):
        left.append(row[0] << shift)
        right.append(row[-1] << shift)
        row = [x + y for x, y in zip(row, row[1:])]
    count1, depth1 = certify(left, depth + 1)
    count2, depth2 = certify(right[::-1], depth + 1)
    return count1 + count2, max(depth1, depth2)


def main():
    odd_indices = range(1, len(COSINE), 2)
    if len(SINE_ODD) != len(odd_indices) or any(
        abs(b) > COSINE[j] for j, b in zip(odd_indices, SINE_ODD)
    ):
        raise ValueError("odd-frequency coefficient constraint failed")
    sine = [0] * len(COSINE)
    for i, b in enumerate(SINE_ODD):
        sine[2 * i + 1] = (-1) ** i * b
    polynomials = {
        "cosine": COSINE,
        "upper sine bound": [SINE_BOUND] + [-v for v in sine[1:]],
        "lower sine bound": [SINE_BOUND] + sine[1:],
    }
    for name, polynomial in polynomials.items():
        leaves, depth = certify(bernstein_on_unit_interval(polynomial))
        print(f"{name}: {leaves} leaves, depth {depth}")

    odd_sum = sum(Fraction(b, j) for j, b in zip(odd_indices, SINE_ODD))
    if odd_sum <= 0:
        raise ValueError("the upper bound for pi requires positive odd sum")
    numerator = 2 * Fraction(113, 355) * odd_sum - COSINE[0]
    denominator = COSINE[0] + sum(max(0, a) for a in COSINE[2::2]) + SINE_BOUND
    lower_bound = 2 * (1 + numerator / denominator)
    if lower_bound <= Fraction(21821, 10000):
        raise ValueError("the stated lower bound was not reached")
    print(f"binary lower bound > {lower_bound} > 2.1821")
    even_cost = sum(
        (j + 2) * max(COSINE[j], 0) for j in range(2, len(COSINE), 2)
    )
    sine_energy = sum((j * b) ** 2 for j, b in zip(odd_indices, SINE_ODD))
    room = 5 * denominator - even_cost - SINE_BOUND
    # pi/(2 sqrt(2)) < 9/8. Square the remaining positive quantities.
    if room <= 0 or 81 * sine_energy >= 64 * room**2:
        raise ValueError("the finite-prefix error budget was exceeded")
    print(f"even cost = {even_cost}, sine energy = {sine_energy}, error factor < 5")


if __name__ == "__main__":
    main()
