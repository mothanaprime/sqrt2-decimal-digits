"""Compare reflected-word window avoidance with its large-word scaling law.

Run without arguments for the finite enumeration checks and representative examples.
Use --word 0909 --gap 5000 to evaluate a chosen word and completion gap.
"""

import argparse
from decimal import Decimal as D, localcontext
from fractions import Fraction
from itertools import product


def complementary(word, base):
    return tuple(base - 1 - d for d in word)


def transitions(word, base):
    if not word or not all(0 <= d < base for d in word) or base < 2:
        raise ValueError("expected a nonempty word over the specified alphabet")
    other = complementary(word, base)
    if word == other:
        raise ValueError("two distinct colours are required")
    h = len(word)
    states = sorted({w[:j] for w in (word, other) for j in range(h)}, key=lambda x: (len(x), x))
    index = {state: i for i, state in enumerate(states)}

    def suffix(sequence):
        return next(index[sequence[len(sequence)-n:]] for n in range(min(len(sequence), h-1), -1, -1)
                    if sequence[len(sequence)-n:] in index)

    matrix = [[0]*len(states) for _ in states]
    same, opposite = [0]*len(states), [0]*len(states)
    for i, state in enumerate(states):
        for digit in range(base):
            s = state + (digit,)
            if s[-h:] == word:
                same[i] += 1
            elif s[-h:] == other:
                opposite[i] += 1
            else:
                matrix[i][suffix(s)] += 1
    return matrix, same, opposite, suffix(word)


def row_times(row, matrix):
    return [sum(a*b for a, b in zip(row, column)) for column in zip(*matrix)]


def advance(row, matrix, steps):
    while steps:
        if steps % 2:
            row = row_times(row, matrix)
        steps //= 2
        if steps:
            matrix = [row_times(v, matrix) for v in matrix]
    return row


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def responses(matrix, same, opposite, radius):
    """Solve the two resolvent systems and an M-matrix positivity test together."""
    n = len(matrix)
    zero = radius - radius
    rows = [[(radius if i == j else zero) - matrix[i][j] for j in range(n)]
            + [zero+same[i], zero+opposite[i], zero+1] for i in range(n)]
    for j in range(n):
        pivot = max(range(j, n), key=lambda i: abs(rows[i][j]))
        if not rows[pivot][j]:
            return None
        rows[j], rows[pivot] = rows[pivot], rows[j]
        divisor = rows[j][j]
        rows[j] = [a / divisor for a in rows[j]]
        for i in range(n):
            if i != j and rows[i][j]:
                multiplier = rows[i][j]
                rows[i] = [a-multiplier*b for a, b in zip(rows[i], rows[j])]
    # For P >= 0, a positive solution of (R I-P)y = 1 exists exactly when
    # R exceeds the no-marker spectral radius. This selects the Perron branch.
    if any(row[-1] <= 0 for row in rows):
        return None
    return [row[-3] for row in rows], [row[-2] for row in rows]


def bracket(word, gap, base=10, places=12):
    if gap < 1:
        raise ValueError("completion gap must be positive")
    word = tuple(word)
    matrix, same, opposite, end = transitions(word, base)
    if gap == 1:
        return Fraction(base), Fraction(base)
    if base == 2 and len(word) == 1:
        return Fraction(1), Fraction(1)
    e = [int(i == end) for i in range(len(matrix))]
    tail = advance(e, matrix, gap-1)

    def below(x):
        response = responses(matrix, same, opposite, x)
        if response is None:
            return True
        a, b = response
        # Multiply by x^(gap-1) to avoid dividing a huge exact integer.
        return (1-a[end])*x**(gap-1) < dot(tail, b)

    scale = 10**places
    with localcontext() as ctx:
        ctx.prec = places + 30
        lo, hi = D(1), D(base)
        for _ in range(4*(places+4)):
            mid = (lo+hi)/2
            if below(mid):
                lo = mid
            else:
                hi = mid
        num = int((lo+hi)*scale/2)
    # Certify both signs with rational elimination and integer matrix powers.
    left, right = Fraction(num-1, scale), Fraction(num+2, scale)
    if not below(left) or below(right):
        raise ArithmeticError("failed to certify the proposed rational bracket")
    return left, right


def literal_count(word, base, gap, n):
    other, h = complementary(word, base), len(word)
    count = 0
    for tail in product(range(base), repeat=n):
        string = word + tail
        hits = [(i, string[i:i+h]) for i in range(n+1) if string[i:i+h] in (word, other)]
        count += all(a == b or j-i >= gap for (i, a), (j, b) in zip(hits, hits[1:]))
    return count


def renewal_counts(word, base, gap, n):
    matrix, same, opposite, end = transitions(word, base)
    row = [int(i == end) for i in range(len(matrix))]
    counts, first = [1], []
    for h in range(1, n+1):
        first.append(dot(row, same) + (dot(row, opposite) if h >= gap else 0))
        row = row_times(row, matrix)
        counts.append(sum(row) + dot(first, counts[::-1]))
    return counts


def prediction(word, base, gap):
    h, other = len(word), complementary(word, base)
    def correlation(target):
        return sum(D(base)**(-s) for s in range(h) if word[s:] == target[:h-s])
    c, d = correlation(word), correlation(other)
    lo, hi = D(0), 1/c
    for _ in range(110):
        u = (lo+hi)/2
        diff = 1/c - u - (c-d)/(c*(c+d)) * (-(2/(c+d)-u)*gap/base**h).exp()
        if diff > 0:
            lo = u
        else:
            hi = u
    return c, d, (lo+hi)/2


def checks():
    for base in (2, 3):
        for h in (1, 2, 3):
            for word in product(range(base), repeat=h):
                if word == complementary(word, base):
                    continue
                matrix, a, b, end = transitions(word, base)
                one, two = responses(matrix, a, b, Fraction(base))
                assert one[end] + two[end] == 1
                for gap in (1, 2, 4):
                    counts = renewal_counts(word, base, gap, 6)
                    assert counts == [literal_count(word, base, gap, n) for n in range(7)]
                    if gap == 1:
                        assert counts[-1] == base**6
    for gap in (1, 2, 7, 20):
        lo, hi = bracket((7,), gap)
        def old(x):
            return x**(gap-1)*(x-9) - 8**(gap-1)
        assert old(lo) <= 0 <= old(hi)


def show(digits, gap, base):
    word = tuple(map(int, digits))
    lo, hi = bracket(word, gap, base)
    mid = (lo+hi)/2
    radius = D(mid.numerator)/mid.denominator
    observed = base**len(word)*(D(base)/radius).ln()
    _, _, pred = prediction(word, base, gap)
    print(f"{digits:<5} {gap:6} {radius:26.12f} {observed:17.9f} {pred:15.9f}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--word", help="digit string, retaining leading zeros")
    parser.add_argument("--gap", type=int, help="minimum permitted distance between opposite completions")
    parser.add_argument("--base", type=int, default=10, choices=range(2, 11))
    args = parser.parse_args()
    if (args.word is None) != (args.gap is None):
        parser.error("--word and --gap must be given together")
    if args.word is not None and (not args.word.isascii() or not args.word.isdigit()
                                  or any(int(d) >= args.base for d in args.word)
                                  or args.gap < 1):
        parser.error("the word must use base digits and the gap must be positive")
    if args.word is None and args.base != 10:
        parser.error("use --word and --gap with an alternate base")
    if args.word and tuple(map(int, args.word)) == complementary(tuple(map(int, args.word)), args.base):
        parser.error("the word and its complement must be distinct")
    with localcontext() as ctx:
        ctx.prec = 45
        print("word     gap       R (bracket width <= 3e-12)    b^h log(b/R)     predicted U")
        if args.word is not None:
            show(args.word, args.gap, args.base)
        else:
            checks()
            for digits in ("12", "09", "77", "123", "090", "777", "1234", "0909", "7777"):
                show(digits, 10**len(digits), 10)
            for gap in (250, 4000):
                show("090", gap, 10)
