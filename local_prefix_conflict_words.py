"""Shortest decimal cylinders forcing incompatible full-avoidance optima."""
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt

from hidden_seven_distance import TABLE, INITIAL, ALLOWED, extra, advance, allowed_tail, real_graph
from eight_normal_distance import stochastic_graph, return_solver, cell_width


def good(state):
    h, costs = state
    return sum(1 << i for i, c in enumerate(costs)
               if c == extra(*state) and allowed_tail(h, i))


@lru_cache(None)
def extend(state, mask, cells):
    """End cells attaining G after the report, from allowed optimal prior cells."""
    h, costs = state
    target, _, inc, _ = advance(state, mask)
    out = 0
    for j, row in enumerate(TABLE[h]):
        if not allowed_tail(target[0], j):
            continue
        for d in ALLOWED:
            i, report = row[d]
            if cells >> i & 1 and costs[i] + (mask != report) == extra(*state) + inc:
                out |= 1 << j
    assert not out & ~good(target)
    return out


@lru_cache(None)
def conflict(state, a, b):
    mid, _, u, _ = advance(state, a)
    _, _, v, _ = advance(mid, b)
    cells = extend(state, a, good(state))
    assert cells
    bad = not extend(mid, b, cells)
    assert not bad or (u, v) == (1, 0)
    return bad


def edges():
    graph = real_graph()
    out = {}
    for x in graph:
        s, u = x
        row_out = []
        for v, row in enumerate(TABLE[s[0]]):
            for d, (i, mask) in enumerate(row):
                if i == u:
                    t = advance(s, mask)[0], v
                    assert t in graph
                    row_out.append((d, mask, t))
        out[x] = row_out
    # A four-step loop lets us realize every state arbitrarily late.
    x = ((0, INITIAL), 0)
    layer = {x}
    for _ in range(4):
        layer = {t for y in layer for _, _, t in out[y]}
    assert x in layer
    return out


def shortest(g, h):
    """Track all histories admitting one optimizer for every cut so far."""
    init = frozenset((x, good(x[0])) for x in g if x[0][0] == h)
    groups = {init: ['']}
    for n in range(1, 7):
        new = defaultdict(list)
        for paths, words in groups.items():
            children = defaultdict(set)
            for x, cells in paths:
                for d, mask, y in g[x]:
                    tail = extend(x[0], mask, cells)
                    if tail:
                        children[d].add((y, tail))
            for d in range(10):
                new[frozenset(children[d])].extend(w + str(d) for w in words)
        assert sum(map(len, new.values())) == 10**n
        if frozenset() in new:
            return set(new[frozenset()])
        groups = new
    raise AssertionError('no conflict cylinder')


def verify_pair(g, phase, word, offset):
    paths = {(x, None) for x in g if x[0][0] == phase}
    for k, digit in enumerate(word):
        nxt = set()
        for x, memory in paths:
            for d, mask, y in g[x]:
                if d != int(digit):
                    continue
                new = memory
                if k == offset:
                    new = x[0], mask
                if k == offset + 1:
                    new = conflict(*memory, mask)
                nxt.add((y, new))
        paths = nxt
        assert paths
    assert all(bad for _, bad in paths)


def rates(g):
    rows = stochastic_graph()  # checks strong connectivity and row sums
    solve = return_solver(rows)
    order = {x: i for i, x in enumerate(g)}
    for x, edges_out in g.items():
        assert [(j, p) for j, p, _, _ in rows[order[x]]] == [
            (order[y], Q(cell_width(y), 10 * cell_width(x))) for _, _, y in edges_out]
    duration = solve([Q(1)] * len(g))[0]
    scores = [[Q(0)] * len(g) for _ in range(4)]
    beginnings, ends = set(), set()
    count = 0
    for x, edges_out in g.items():
        for (_, a, y), (j, p, _, _) in zip(edges_out, rows[order[x]]):
            for (_, b, z), (_, q, _, _) in zip(g[y], rows[j]):
                if conflict(x[0], a, b):
                    scores[x[0][0]][order[x]] += p*q
                    beginnings.add(x)
                    ends.add(z)
                    count += 1
    assert count == 982 and not beginnings & ends
    print('conflicts, starting states, ending states', count, len(beginnings), len(ends))
    total = Q(0)
    for h, score in enumerate(scores):
        rate = solve(score)[0] / duration
        print('phase', h, rate, float(rate))
        total += rate
    print('total', total, float(total))
    assert total == Q(248215694723105206230235110844463, 201959597977172080816164848000000000)


def main():
    g = edges()
    assert len(g) == 503 and sum(map(len, g.values())) == 5151
    a = {'7004'} | {'70'+u+v for u in '1234568' for v in '1234'}
    b = {'70048', '70049', '70070'}
    for h in range(4):
        expected = a if h < 2 else b
        if h % 2 == 0:
            expected = {str(d)+w for d in range(10) for w in expected}
        words = shortest(g, h)
        assert words == expected
        offset = 3 - h % 2
        for w in words:
            verify_pair(g, h, w, offset)
        print('phase, length, count, first, offset', h, len(min(words)), len(words), min(words), offset)
    rates(g)
    p = isqrt(2 * 10**762)
    assert p*p < 2*10**762 < (p+1)**2 and p % 10000 == 7011
    # Compute the two actual minima independently of the unknown tail.
    # Scaling by 101 first makes all shifted floors exact.
    q = isqrt(2*(101*10**381)**2)
    from hidden_seven_distance import LABELS
    digits = [str((q+r*10**381)//101)[-381:] for r in LABELS]
    state, G = (0, INITIAL), 0
    for j in range(381):
        report = sum(1 << i for i, row in enumerate(digits) if row[j]=='7')
        if j == 379:
            assert state == (3, (1,)*8 + (0,)) and report == 0
            assert extend(state, report, good(state)) == (1 << 7) + (1 << 8)
        if j == 380:
            assert state == (0, INITIAL) and report == sum(1 << LABELS.index(r) for r in (58, 63))
            assert [(i, d, u) for u, row in enumerate(TABLE[0]) for d, (i, mask) in enumerate(row)
                    if d in ALLOWED and mask == report] == [(1, 1, 5)]
        state, _, inc, _ = advance(state, report)
        G += inc
        if j >= 378:
            assert G == [46, 47, 47][j - 378]
            print('sqrt2 G', j+1, G)


if __name__ == '__main__':
    main()
