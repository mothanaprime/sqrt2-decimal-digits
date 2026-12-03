"""Exact finite checks for digit-mask-mahler-field.md. Python standard library."""

from itertools import combinations
from math import gcd


def primitive(v):
    g = gcd(*v)
    return tuple(x // (g or 1) for x in v)


def obstruction(ps, support):
    """Can a scalar vector supported here have all residue sums zero and derivative nonzero?"""
    rows = {}
    for p in ps:
        for r in range(p):
            v = tuple(int(j % p == r) for j in support)
            for i, w in rows.items():
                if v[i]:
                    v = primitive([w[i] * a - v[i] * b for a, b in zip(v, w)])
            if any(v):
                i = next(i for i, a in enumerate(v) if a)
                rows[i] = v
    v = support
    for i, w in rows.items():
        if v[i]:
            v = primitive([w[i] * a - v[i] * b for a, b in zip(v, w)])
    return any(v)


def minimal(ps):
    out = set()
    for k in range(1, 11):
        for ds in combinations(range(10), k):
            if not any(t.issubset(ds) for t in out) and obstruction(ps, ds):
                out.add(frozenset(ds))
    return out


def paired(*tuples):
    return {frozenset(j + a for j in ds for a in (0, 5)) for ds in tuples}


def main():
    A, H = (0, -5, 5), (0, 6, -3, 3, 9)
    for j in range(10):
        assert j == A[j % 3] + H[j % 5] + 15 * (j == 7)
    expected = {
        (2, 5): paired(*((r, s) for r in (0, 2, 4) for s in (1, 3))),
        (2, 7): {frozenset((1, 8, 0, 7)), frozenset((1, 8, 2, 9))},
        (3, 5): paired(*((r, s, 2) for r in (0, 3) for s in (1, 4))),
        (3, 7): {frozenset((0, 1, 2, 7, 8, 9))},
        (2, 3, 5): paired(*(ds + (2,) for ds in combinations((0, 1, 3, 4), 3))),
    }
    for k in range(1, 5):
        for ps in combinations((2, 3, 5, 7), k):
            supports = minimal(ps)
            assert bool(supports) == (sum(p - 1 for p in ps) <= 8)
            if ps in expected:
                assert supports == expected[ps]
            print(ps, sorted("".join(map(str, sorted(t))) for t in supports))


if __name__ == "__main__":
    main()
