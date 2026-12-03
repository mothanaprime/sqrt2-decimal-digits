"""Exact four-digit graphs for nine translates avoiding 7, using the standard library."""

from fractions import Fraction
from math import log10
from typing import NamedTuple


MOD = 101
BASE = 10000
LABELS = (2, 7, 20, 31, 39, 46, 59, 66, 85, 94)


class Edge(NamedTuple):
    start: int
    end: int
    word: int
    sevens: int


def graphs():
    counts = [str(q).count("7") for q in range(BASE)]
    by_carrier = {a - 2: [] for a in LABELS[1:]}
    shared = []
    for start in range(MOD):
        offsets = [BASE * ((start + a) % MOD) for a in LABELS]
        for word in range(BASE):
            if counts[(offsets[0] + word) // MOD]:
                continue
            carrier, sevens = None, 0
            for a, offset in zip(LABELS[1:], offsets[1:]):
                count = counts[(offset + word) // MOD]
                if count:
                    if carrier is not None:
                        break
                    carrier, sevens = a - 2, count
            else:
                edge = Edge(start, (start + word) % MOD, word, sevens)
                if carrier is None:
                    shared.append(edge)
                else:
                    by_carrier[carrier].append(edge)
    for edges in by_carrier.values():
        edges.extend(shared)
    return by_carrier


def cyclic_components(edges):
    neighbors = [set() for _ in range(MOD)]
    for e in edges:
        neighbors[e.start].add(e.end)
    reach = []
    for start in range(MOD):
        seen, stack = {start}, [start]
        while stack:
            new = neighbors[stack.pop()] - seen
            seen.update(new)
            stack.extend(new)
        reach.append(seen)
    remaining = set(range(MOD))
    while remaining:
        start = min(remaining)
        group = sorted(i for i in reach[start] if start in reach[i])
        remaining.difference_update(group)
        if len(group) > 1 or start in neighbors[start]:
            yield group


def matrices(group, edges):
    index = {s: i for i, s in enumerate(group)}
    size = len(group)
    a, h, g = ([[0] * size for _ in group] for _ in range(3))
    for e in edges:
        i, j = index[e.start], index[e.end]
        a[i][j] += 1
        h[i][j] += int(e.sevens > 0)
        g[i][j] += e.sevens
    return a, h, g


def multiply(a, b):
    columns = list(zip(*b))
    return [[sum(x * y for x, y in zip(row, col)) for col in columns] for row in a]


def eigenvector_bounds(positive_power, scale):
    # Normalize coordinate 0 to 1. Each eigenvector ratio is a weighted
    # average of the corresponding column ratios of this positive matrix.
    ref = positive_power[0]
    low = [min(x * scale // d for x, d in zip(row, ref)) for row in positive_power]
    high = [max(-(-x * scale // d) for x, d in zip(row, ref)) for row in positive_power]
    return low, high


def stationary_bounds(a, h, g):
    # A^64 remains small (at most 19 rows). All bounds use integer arithmetic.
    power = a
    for _ in range(6):
        power = multiply(power, power)
    assert all(value > 0 for row in power for value in row)
    z = [sum(row) for row in power]
    ratios = [Fraction(sum(x * y for x, y in zip(row, z)), d) for row, d in zip(a, z)]
    rho = min(ratios), max(ratios)
    right = eigenvector_bounds(power, 10**20)
    left = eigenvector_bounds(list(zip(*power)), 10**20)
    dot = [sum(x * y for x, y in zip(l, r)) for l, r in zip(left, right)]

    def mean(weight, divisor):
        totals = [sum(l[i] * m * r[j] for i, row in enumerate(weight)
                      for j, m in enumerate(row)) for l, r in zip(left, right)]
        return (Fraction(totals[0], divisor * dot[1]) / rho[1],
                Fraction(totals[1], divisor * dot[0]) / rho[0])

    return rho, mean(h, 1), mean(g, 4)


def maximal_sevens(group, edges):
    # A loop supplies the lower bound. The potential bounds every walk above.
    witness = max((e for e in edges if e.start == e.end), key=lambda e: e.sevens)
    bound = witness.sevens
    potential = {u: 0 for u in group}
    for _ in range(len(group) - 1):
        old = potential.copy()
        for e in edges:
            potential[e.end] = max(potential[e.end], old[e.start] + e.sevens - bound)
    assert all(e.sevens <= bound + potential[e.end] - potential[e.start] for e in edges)
    return bound, witness


def interval(values):
    # Decimal rational endpoints rounded outwards, six decimal places.
    lo, hi = values
    den = 10**6
    low = (lo * den).__floor__()
    high = (hi * den).__ceil__()
    assert high - low <= 2
    return f"[{low // den}.{low % den:06d},{high // den}.{high % den:06d}]"


def main():
    ranks = []
    print("b  edges  core(vertices/edges)  rho interval  dimension~"
          "  hit-block frequency  digit-7 frequency  max per block (state,input)")
    for b, edges in graphs().items():
        groups = list(cyclic_components(edges))
        core, = [group for group in groups if len(group) > 1]
        inner = [e for e in edges if e.start in core and e.end in core]
        maximum, w = maximal_sevens(core, inner)
        assert Edge(0, 0, 0, 0) in inner
        for group in groups:
            if group != core:
                singleton, = group
                loops = [e for e in edges if e.start == e.end == singleton]
                assert len(loops) == 1 and loops[0].sevens <= maximum
                print(f"  extra zero-entropy loop for b={b}: u={singleton}, e={loops[0].word:04d}, sevens={loops[0].sevens}")
        rho, hit, digit = stationary_bounds(*matrices(core, inner))
        ranks.append((rho, b))
        print(f"{b:2} {len(edges):5} {len(core):2}/{len(inner):3} {interval(rho)} "
              f"{log10(float(sum(rho) / 2)) / 4:.6f} {interval(hit)} {interval(digit)} "
              f"{maximum} ({w.start},{w.word:04d})")
    ranks.sort()
    assert all(left[0][1] < right[0][0] for left, right in zip(ranks, ranks[1:]))
    print("Increasing entropy:", " < ".join(str(b) for _, b in ranks))


if __name__ == "__main__":
    main()
