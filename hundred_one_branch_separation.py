"""Check separation of the recurrent four-digit words and their rational phases."""

from fractions import Fraction
from itertools import combinations


def hitting_rows(word):
    return {r for r in range(101) if "7" in f"{(10000 * r + word) // 101:04d}"}


def main():
    # A nonempty proper subset of Z/101 has no nonzero translation symmetry.
    # A self-loop can therefore arise only when word = 101*s.
    candidates = {}
    for s in range(100):
        rows = hitting_rows(101 * s)
        if len(rows) <= 31:
            candidates[s] = rows

    pairs = 0
    minimum = 101
    for s, t in combinations(candidates, 2):
        left, right = candidates[s], candidates[t]
        for offset in range(101):
            size = len(left | {(r + offset) % 101 for r in right})
            minimum = min(minimum, size)
            pairs += 1
    sharp = len(candidates[44] | candidates[45])
    assert (len(candidates), pairs, minimum, sharp) == (20, 19190, 32, 32)

    distances = []
    for s in candidates:
        phase = Fraction(s, 99)
        p, q = phase.numerator, phase.denominator
        assert q > 1 and 9999 % q == 0
        distances.append(Fraction(min(p**2 % q, (-p**2) % q), q))
    assert min(distances) == Fraction(2, 9)
    assert 142**2 < 20402 < 143**2
    assert 99 * (2 * 143 + 1) < 28500
    assert Fraction(28500, 10000 * 9999) < Fraction(1, 1000)
    assert 1 + Fraction(99, 9999) < Fraction(101, 100)
    assert 1 + Fraction(198, 9999) == Fraction(103, 101)
    assert Fraction(2, 9) / Fraction(103, 202) == Fraction(404, 927)
    print("loop parameters:", *candidates)
    print("translated pairs:", pairs, "minimum union:", minimum)
    print("minimum rational phase distance:", min(distances))


if __name__ == "__main__":
    main()
