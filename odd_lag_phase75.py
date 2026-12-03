"""Exact finite-state and gap checks for the phase 75/99, for odd d >= 5.

The residue is taken modulo 33 (75/99 = 25/33). The default run also
enumerates every exact preimage at d=3 and d=5 with integer long division.
"""

from collections import Counter
from fractions import Fraction


MOD = 33
STATES = range(MOD)
LEFT_WORD = (20, "8767")
RIGHT_WORD = (22, "7967")
OTHER_WORDS = {(22, word) for word in ("7878", "7879", "7887")}


def column(parity, u, digit):
    """Return the ten simultaneous quotient digits, rows 0 through 9."""
    p = (25, 19)[parity]
    result = []
    for lag_pair in range(5):
        shift = 9 * p * lag_pair
        even = (u + shift) % MOD
        odd = (p - 1 - u - shift) % MOD
        result.extend(((10 * even + digit) // MOD,
                       (10 * odd + 9 - digit) // MOD))
    return result


def transitions(parity):
    by_state = [[] for _ in STATES]
    for u in STATES:
        for digit in range(10):
            rows = column(parity, u, digit)
            if 7 not in rows[:9]:
                by_state[u].append(((10 * u + digit) % MOD, digit, rows[9]))
    return by_state


def matrix(edges):
    return [[sum(v == target for v, _, _ in choices) for target in STATES]
            for choices in edges]


def multiply(left, right):
    """Count paths, identifying every count at least 2 with 2."""
    columns = list(zip(*right))
    return [[min(2, sum(a * b for a, b in zip(row, col))) for col in columns]
            for row in left]


def classify(edges, tail):
    counts = Counter()
    for k in STATES:
        paths = [(k, "")]
        for j in range(4):
            paths = [(v, word + str(output)) for u, word in paths
                     for v, _, output in edges[j % 2][u]]
        for u, word in paths:
            end = (24 - k) % MOD
            if tail[u][end]:
                counts[k, word] = min(2, counts[k, word] + tail[u][end])
    return counts


def check_all_odd_lengths():
    edges = (transitions(0), transitions(1))
    even, odd = map(matrix, edges)
    identity = [[int(i == j) for j in STATES] for i in STATES]
    two = multiply(even, odd)
    four = multiply(two, two)
    assert four == multiply(four, two)
    assert [sum(map(sum, power)) for power in (identity, two, four)] == [33, 98, 126]
    for j, power in enumerate((identity, two, four)):
        counts = classify(edges, multiply(power, even))
        expected = dict.fromkeys({LEFT_WORD, RIGHT_WORD} | OTHER_WORDS, 1)
        if j:
            expected[22, "7878"] = 2
        assert counts == expected
        print(f"d={5 + 2*j}{' and all subsequent odd d' if j == 2 else ''}:"
              f" {sorted(counts.items())}")

    # The two explicit words below can add any number of pairs of 6s.
    assert (26, 6, column(1, 2, 6)[9]) in edges[1][2]
    assert (2, 6, column(0, 26, 6)[9]) in edges[0][26]


def normalized_gaps(numerator, d):
    """Left/right distances from the phase, normalized by A**8."""
    a = 10**d
    denominator = MOD * (a + 1)
    remainder = numerator
    for r in range(1, 22*d + 1):
        digit, remainder = divmod(10 * remainder, denominator)
        if digit == 7:
            scale = MOD * 10**r
            return (Fraction(remainder * a**8, scale),
                    Fraction((denominator - remainder) * a**8, scale), r)
    raise AssertionError("No 7 in one full period")


def formulas(a):
    return ((Fraction(335*a - 3065, 49500*a), Fraction(160*a + 3560, 49500*a)),
            (Fraction(2395*a + 2675, 24750*a), Fraction(80*a - 200, 24750*a)))


def check_witnesses(d):
    a = 10**d
    rational_pairs = formulas(a)
    sources = ((20, "0" + "6"*(d-2) + "8"), (22, "70" + "6"*(d-2)))
    for i, (k, word) in enumerate(sources):
        numerator = k * (a + 1) + int(word) + 1
        assert numerator % MOD == 25
        left, right, r = normalized_gaps(numerator, d)
        assert (left, right) == rational_pairs[i] and r == 9*d + 2-i
    print(f"d={d}: both explicit witnesses agree with all four endpoint formulas")


def brute_force(d):
    a = 10**d
    expected = formulas(a)
    best_left = best_right = longest = 0
    for t in range(a + 1):
        left, right, r = normalized_gaps(MOD*t + 25, d)
        if t == 0 or left < best_left:
            best_left = left
        if t == 0 or right < best_right:
            best_right = right
        longest = max(longest, r)
    assert (best_left, best_right, longest) == (expected[0][0], expected[1][1], 9*d+2)
    print(f"d={d}: all {a+1} preimages, left={best_left}, right={best_right},"
          f" latest first 7={longest}")


if __name__ == "__main__":
    check_all_odd_lengths()
    for length in (3, 5, 7, 19, 51):
        check_witnesses(length)
    for length in (3, 5):
        brute_force(length)
