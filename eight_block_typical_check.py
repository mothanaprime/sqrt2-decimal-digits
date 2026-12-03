"""Exact column counts and constructive checks for eight target blocks."""

from collections import Counter
from itertools import combinations_with_replacement
from math import factorial
from random import Random


SIGNS = (-1, 1) * 4


def merge_mask(q, sign):
    result = 0
    for w in range(10):
        left = q + sign*w
        right = left + sign
        if 7 not in (left % 10, right % 10) and left//10 == right//10:
            result |= 1 << w
    return result


def column_counts():
    hist = Counter({1023 ^ (1 << 7): 1})
    for sign in SIGNS:
        masks = [merge_mask(q, sign) for q in range(10)]
        new = Counter()
        for old, count in hist.items():
            for mask in masks:
                new[old & mask] += count
        hist = new
    impossible_merge = hist[0]
    impossible_branch = 0
    for edges in combinations_with_replacement(range(10), 8):
        if can_match(edges):
            weight = factorial(8)
            for repeated in Counter(edges).values():
                weight //= factorial(repeated)
            impossible_branch += weight
    return impossible_merge, impossible_branch


def can_match(edges):
    """Can all eight rows forbid distinct digits among the nine non-sevens?"""
    matched = {}

    def augment(row, seen):
        for value in (edges[row], (edges[row] + 1) % 10):
            if value == 7 or value in seen:
                continue
            seen.add(value)
            if value not in matched or augment(matched[value], seen):
                matched[value] = row
                return True
        return False

    return all(augment(row, set()) for row in range(8))


def coefficients(a, n):
    values = [sum((-a)**r for r in range(i+1)) for i in range(1, 9)]
    offsets = [(a*n*s)//a**i for i, s in enumerate(values, start=1)]
    # In row 1 the floor is constant; enlarging it by one is harmless.
    anchors = [b + min(0, -sign) + (sign == -1) for b, sign in zip(offsets, SIGNS)]
    return values, anchors


def exact_offsets(a, n, t, values):
    return [((a*n+t)*s)//a**i-sign*t
            for i, (s, sign) in enumerate(zip(values, SIGNS), start=1)]


def certified_witness(d, n):
    """Return a 9d-digit numerator or None if the sufficient test fails."""
    a = 10**d
    values, beta = coefficients(a, n)
    merge_at = None
    branch_at = []
    for r in range(d):
        q = [(b // 10**r) % 10 for b in beta]
        if merge_at is None:
            mask = 1023 ^ (1 << 7)
            for v, sign in zip(q, SIGNS):
                mask &= merge_mask(v, sign)
            if mask:
                merge_at = r
                w = next(t for t in range(10) if mask & (1 << t))
        elif len(branch_at) < 3:
            # The possible forbidden t are an adjacent pair on the cycle.
            edges = [(sign*(7-v)-1) % 10 for v, sign in zip(q, SIGNS)]
            if not can_match(edges):
                branch_at.append(r)
    if len(branch_at) != 3:
        return None
    r = merge_at
    # From the merging column onwards the high state is shared by all
    # incomplete lower words. Below the merging column, reserve all digits.
    high_offsets = [(b//10**r+sign*w)//10 for b, sign in zip(beta, SIGNS)]
    paths = [(w*10**r, high_offsets)]
    for pos in range(r+1, d):
        fresh = []
        for t, offsets in paths:
            options = [v for v in range(10) if v != 7 and
                       all((b+sign*v) % 10 != 7 for b, sign in zip(offsets, SIGNS))]
            count = 2 if pos in branch_at else 1
            assert len(options) >= count
            for v in options[:count]:
                fresh.append((t+v*10**pos, [(b+sign*v)//10 for b, sign in zip(offsets, SIGNS)]))
        paths = fresh
    assert len(paths) == 8
    for t, _ in paths:
        offsets = exact_offsets(a, n, t, values)
        if offsets != exact_offsets(a, n, t+10**r-1, values):
            continue
        for pos in range(r):
            w = next(v for v in range(10) if v != 7 and
                     all((b+sign*v) % 10 != 7 for b, sign in zip(offsets, SIGNS)))
            t += w*10**pos
            offsets = [(b+sign*w)//10 for b, sign in zip(offsets, SIGNS)]
        return (a*n+t)*values[-1] % a**9
    raise AssertionError("eight disjoint intervals contained only seven floor changes")


def main():
    counts = column_counts()
    print("nonmerging, nonbranching among 10^8 columns:", counts)
    assert counts == (57312104, 17551800)
    random = Random(82311)
    for d in (8, 16, 32, 64):
        a = 10**d
        checked = 0
        for _ in range(300):
            n = random.randrange(a**8)
            j = certified_witness(d, n)
            if j is None:
                continue
            assert 0 <= j < a**9 and "7" not in str(j)
            assert ((a+1)*j//a) % a**8 == n
            checked += 1
        print(f"d={d}: multiplied back {checked}/300 target words")


if __name__ == "__main__":
    main()
