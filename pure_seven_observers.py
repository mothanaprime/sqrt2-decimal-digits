"""Exact checks for adding rows and for the four replacement rows."""
import argparse
from extra_observer_conflicts import Machine, ORIGINAL, full_graph, bound

ROWS = (1, 2, 69, 78)


def check_extensions():
    # x runs over the 1010 elementary half-open intervals.
    for h in range(4):
        def mask(x):
            return tuple(r for r in ORIGINAL if (x + 10**(h+1)*r)//101 % 10 == 7)
        matches = [(x, y) for x in range(777, 788) for y in range(1010)
                   if y//101 != 7 and mask(x) == mask(y)]
        if h != 3:
            assert not matches
        else:
            assert matches and all(808 <= y < 839 for x, y in matches)
            for r in range(1, 101):
                def flag(x):
                    return (x + 10000*r)//101 % 10 == 7
                assert all(flag(x) != flag(y) or flag(x) == flag(808)
                           for x, y in matches)
    assert (8000*1010)//9999 == 808


def advance_pattern(graph, vertices, pattern):
    paths = {(x, 0) for x in vertices}
    for symbol in pattern:
        paths = {(y, total + inc) for x, total in paths for y, d, inc in graph[x]
                 if str(d) == symbol or (symbol == 'x' and d != 7)}
    assert paths
    return {x for x, _ in paths}, {k for _, k in paths}


def verify():
    check_extensions()
    m = Machine(ROWS)
    assert all(len(row) == 5 for row in m.live)
    roots, graph = full_graph(m)
    assert len(graph) == 373 and bound(graph, roots) == (4, 1, 0)
    values = dict.fromkeys(graph, 0)
    for depth in range(12):
        new = {x: max([0]+[values[y]+8*(d == 7)-7-4*inc for y,d,inc in edges])
               for x, edges in graph.items()}
        if new == values:
            break
        values = new
    else:
        raise AssertionError("potential did not stabilize")
    assert depth == 11 and max(values.values()) == 10
    assert max(values[x] for x in roots) == 8
    for h, limit in enumerate((10, 9, 8, 11)):
        possible = {x for x in graph if x[0][0] == h and not x[0][2]}
        for _ in range(limit):
            assert possible
            possible = {y for x in possible for y,d,k in graph[x] if d == 7 and not k}
        assert not possible
    for pattern, expected in [('77x77777', 0), ('7777', 1), ('11111111', 0)]:
        vertices = {x for x in graph if x[0][0] == 0}
        for _ in range(2):
            vertices, _ = advance_pattern(graph, vertices, pattern)
        assert advance_pattern(graph, vertices, pattern) == (vertices, {expected})
    fresh = {x for x in roots if x[0][0] == 0}
    vertices, counts = advance_pattern(graph, fresh, '77x77777')
    assert counts == {0}
    assert advance_pattern(graph, vertices, '77x77777') == (vertices, {0})
    assert m.run('7') == (2, 4, 1)
    print("Verified extension obstruction, 373 vertices, local bounds and sharp rates")


def sample():
    from gmpy2 import mpz, isqrt
    length = 1_000_000
    scale = mpz(10)**(2*length)
    square = 2*(101*scale)**2
    root = isqrt(square)
    assert root**2 <= square < (root+1)**2
    rows = [((root+r*scale)//101).digits()[-length:] for r in ROWS]
    m = Machine(ROWS)
    state = 0, (0,)*5, ()
    cost = count = 0
    for col in zip(*rows):
        report = tuple(r for r, digit in zip(ROWS, col) if digit == '7')
        state, gain, conflict = m.step(state, report)
        cost += gain
        count += conflict
    print("Million-column window, G and K", cost, count)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--sample', action='store_true')
    args = parser.parse_args()
    verify()
    if args.sample:
        sample()
