"""Check folded sampling on [A, 9A), including integer rounding at the seam."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import isclose, isqrt, log, log1p


def bernoulli_grid():
    # The 16 points contain every preimage under up to four doublings.
    size = 16
    checks = 0
    for half in product(range(2), repeat=size // 2):
        bits = half + tuple(1 - bit for bit in half)
        for k in range(1, 5):
            words = Counter(tuple(bits[(j << t) % size] for t in range(k))
                            for j in range(size))
            assert len(words) == 2**k and set(words.values()) == {size // 2**k}
            # Given the final grid node, every possible past occurs exactly once.
            for end in range(0, size, 2**k):
                pasts = {tuple(bits[(j << t) % size] for t in range(k))
                         for j in range(size) if (j << k) % size == end}
                assert len(pasts) == 2**k
            checks += 1
    return checks


def step(m, a):
    return m * m // (9 * a if m >= 3 * a else a)


def check_missing_zero_word():
    checks = 0
    for a in range(1, 33):
        for k in range(1, 8):
            changed = (4 * a + 2**k - 1) // 2**k
            def is_zero(n):
                return a + changed <= n < 3 * a

            bad_at_upper = sum(is_zero(n) == is_zero(n // 3)
                               for n in range(3 * a, 9 * a))
            assert bad_at_upper == 3 * changed
            for n in range(a, 9 * a):
                forward = lower = n
                forward_all_zero = inverse_all_zero = True
                for _ in range(k):
                    forward_all_zero &= is_zero(forward)
                    forward = step(forward, a)
                    # Every upper child has label 9, so this is the only candidate.
                    lower = isqrt(a * lower)
                    inverse_all_zero &= is_zero(lower)
                assert not forward_all_zero and not inverse_all_zero
                checks += 1
    return checks


def exact_orbit(n, a, k):
    """Unrounded locations as rationals, evaluated directly from integer n."""
    for t in range(k):
        power = 2**t
        numerator = n**power
        denominator = a**power
        while numerator >= 9 * denominator:
            denominator *= 9
        yield Fraction(a * numerator, denominator)


def sqrt_digits(a):
    # Index m labels the (m+1)-st digit after the decimal point.
    length = 9 * a
    scale = 10**length
    square = 2 * scale**2
    truncation = isqrt(square)
    assert truncation**2 <= square < (truncation + 1)**2
    return [int(c) for c in str(truncation % scale).zfill(length)]


def seam_digits(a):
    # Both ends of the lower half and its penultimate cell are exercised.
    d = [0] * (9 * a)
    for m in range(a, 3 * a):
        d[m] = 9 * int(m == a or 2 * a <= m < 3 * a - 1)
    for m in range(3 * a, 9 * a):
        d[m] = 9 - d[m // 3]
    return d


def check_integer_phase_table(digits, a, k):
    """Use distinct integer locations and exact doubling on a power-of-two grid."""
    levels = a.bit_length() - 1
    size = 1 << levels
    assert size % 2**k == 0
    radicand = a**size
    nodes = []
    for _ in range(size):
        root = radicand
        for _ in range(levels):
            root = isqrt(root)
        nodes.append(root)
        radicand *= 9
    assert nodes[0] == a and nodes[size // 2] == 3 * a
    assert all(x < y for x, y in zip(nodes, nodes[1:]))
    assert [x // 3 for x in nodes[size // 2:]] == nodes[:size // 2]
    actual = [digits[m] for m in nodes]
    lower = [9 * int(d >= 5) for d in actual[:size // 2]]
    ideal = lower + [9 - d for d in lower]
    bad = sum(d != label for d, label in zip(actual, ideal))
    def counts_for(labels):
        counts = Counter(tuple(labels[(s << t) % size] for t in range(k))
                         for s in range(size))
        return [counts[w] for w in product((0, 9), repeat=k)]

    ideal_counts = counts_for(ideal)
    actual_counts = counts_for(actual)
    assert all(n == size // 2**k for n in ideal_counts)
    assert all(abs(n - size // 2**k) <= k * bad for n in actual_counts)
    print(f'  integer phase grid: {size} nodes, {bad} changed labels; counts {actual_counts}')


def compare(label, digits, a, k):
    targets = list(product((0, 9), repeat=k))
    ideal_count, rounded_count, weight = Counter(), Counter(), Counter()
    changed_location = changed_word = 0
    jumps = sum(digits[m] != digits[m - 1] for m in range(a + 1, 9 * a))
    jumps += digits[a] != digits[9 * a - 1]
    max_ratio = [Fraction(a + 1, a) ** (2**i - 1) for i in range(k)]
    assert step(a, a) == step(3 * a, a) == a
    assert step(3 * a - 1, a) > step(3 * a + 1, a)
    for n in range(a, 9 * a):
        m = n
        ideal_word, rounded_word = [], []
        same_locations = True
        for i, location in enumerate(exact_orbit(n, a, k)):
            direct = location.numerator // location.denominator
            assert a <= direct < 9 * a and a <= m < 9 * a
            # Rounding always moves backwards on the multiplicative circle.
            ratio = location / m
            if ratio < 1:
                ratio *= 9
            assert 1 <= ratio <= max_ratio[i], (a, n, i, m, location)
            same_locations &= direct == m
            ideal_word.append(digits[direct])
            rounded_word.append(digits[m])
            m = step(m, a)
        u, v = tuple(ideal_word), tuple(rounded_word)
        ideal_count[u] += 1
        rounded_count[v] += 1
        weight[v] += log1p(1 / n) / log(9)
        changed_location += not same_locations
        changed_word += u != v
    assert sum(ideal_count.values()) == sum(rounded_count.values()) == 8 * a
    assert isclose(sum(weight.values()), 1)
    print(f'{label}: A={a}, k={k}; endpoint words in lexicographic order (0,9)')
    print('  one-shot  ', [ideal_count[w] for w in targets])
    print('  iterative ', [rounded_count[w] for w in targets])
    print('  other words (one-shot, iterative):',
          8 * a - sum(ideal_count[w] for w in targets),
          8 * a - sum(rounded_count[w] for w in targets))
    print('  starts with any changed location / digit word:', changed_location, changed_word)
    if label == 'antiperiodic':
        max_error = max(abs(weight[w] - 2**-k) for w in targets)
        # Per-word coupling, with the ideal past specifying one inverse branch.
        assert max_error <= 4 * k * jumps / (a * log(9))
        print(f'  maximum absolute log-weight error from 2^-k: {max_error:.8f}')
    else:
        for name, counts in (('one-shot', ideal_count), ('iterative', rounded_count)):
            halves = Counter()
            for w, total in counts.items():
                halves[tuple(9 * int(d >= 5) for d in w)] += total
            print(f'  {name} lower/upper-half words:', [halves[w] for w in targets])
    check_integer_phase_table(digits, a, k)


if __name__ == '__main__':
    print('exact antiperiodic grid checks:', bernoulli_grid())
    print('starts tested in the missing-zero-word construction:', check_missing_zero_word())
    compare('antiperiodic', seam_digits(1024), 1024, 4)
    compare('sqrt(2)', sqrt_digits(191), 191, 3)
