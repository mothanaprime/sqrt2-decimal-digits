"""Count distinct eight-row words jointly by hidden sevens and edit distance."""
from collections import defaultdict
from fractions import Fraction
from hidden_seven_distance import INITIAL, TABLE, advance


def graph():
    # Determinize true paths by the pair (report, hidden bit), while
    # updating the independent minimum cost among all no-seven paths.
    states = [((0, INITIAL), frozenset(range(9)))]
    index = {states[0]: 0}
    edges = []
    for state, possible in states:
        groups = defaultdict(set)
        for target, row in enumerate(TABLE[state[0]]):
            for digit, (source, report) in enumerate(row):
                if source in possible:
                    groups[report, int(digit == 7)].add(target)
        outgoing = []
        for (report, bit), targets in groups.items():
            new, gain, _, _ = advance(state, report)
            dest = (new, frozenset(targets))
            if dest not in index:
                index[dest] = len(states)
                states.append(dest)
            outgoing.append((index[dest], bit, gain))
        edges.append(outgoing)
    return states, edges


def reach(edges, start, reverse=False):
    known = {start}
    while True:
        more = {i if reverse else j for i, row in enumerate(edges)
                for j, _, _ in row if (j if reverse else i) in known}
        if more <= known:
            return known
        known.update(more)


def sparse_checks(states, edges):
    zero = [[e for e in row if e[2] == 0] for row in edges]
    core = reach(zero, 0) & reach(zero, 0, reverse=True)
    assert len(core) == 107
    assert all(((h, INITIAL), frozenset(range(9))) in states for h in range(4))
    reachable = {0}
    for _ in range(4):
        reachable = {j for i in reachable for j, _, _ in zero[i] if j in core}
    assert 0 in reachable
    assert all(a == 0 for i in core for j, a, _ in zero[i] if j in core)
    # Every other recurrent component is a simple cycle.
    left = set(range(len(edges))) - core
    cycles = []
    while left:
        start = min(left)
        comp = reach(zero, start) & reach(zero, start, reverse=True)
        left -= comp
        degrees = [sum(j in comp for j, _, _ in zero[i]) for i in comp]
        if len(comp) > 1 or degrees[0]:
            assert set(degrees) == {1}
            cycles.append(len(comp))
    assert cycles == [4] * 4
    ends = {states[i][0][0] for i in core for _, a, _ in zero[i] if a}
    assert ends == set(range(4))
    # Discover short paths out of and back into the core.
    frontier = {(i, 0, 0) for i in core}
    found = {}
    for length in range(1, 4):
        nxt = set()
        for i, a, d in frontier:
            for j, b, f in edges[i]:
                if j in core:
                    found.setdefault((a+b, d+f), length)
                else:
                    nxt.add((j, a+b, d+f))
        frontier = nxt
    assert [found[t] for t in [(1, 1), (2, 1), (1, 2)]] == [2, 3, 3]
    print("Zero-cost core, boundary exits and all three excursions verified.")


def facet_bound(edges, a, d, constant):
    # Maximum excess over all paths, with every start allowed.
    values = [0] * len(edges)
    for _ in range(len(edges)):
        updated = [max([0] + [a*b + d*f - constant + values[j]
                              for j, b, f in row]) for row in edges]
        if updated == values:
            return max(values)
        values = updated
    raise AssertionError("Positive cycle")


def first_order(edges):
    # The zero-hit graph has the same unique dominant component as the
    # zero-cost graph. Check this independently, including the edge gains.
    zero = [[e for e in row if e[1] == 0] for row in edges]
    core = reach(zero, 0) & reach(zero, 0, reverse=True)
    assert len(core) == 107
    left = set(range(len(edges)))
    cycles = []
    while left:
        i = min(left)
        comp = reach(zero, i) & reach(zero, i, reverse=True)
        left -= comp
        internal = [d for u in comp for j, _, d in zero[u] if j in comp]
        assert not any(internal)
        if internal and comp != core:
            assert all(sum(j in comp for j, _, _ in zero[u]) == 1 for u in comp)
            cycles.append(len(comp))
    assert cycles == [4] * 4

    # Exact finite counts. Differences cancel the bounded terminal term.
    counts = {(0, 0, 0): 1}
    samples = []
    for n in range(1, 1001):
        nxt = defaultdict(int)
        for (i, a, d), count in counts.items():
            for j, b, f in edges[i]:
                if a + b <= 1:
                    nxt[j, a+b, d+f] += count
        counts = nxt
        if n in (500, 1000):
            totals = defaultdict(int)
            for (_, a, d), count in counts.items():
                totals[a, d] += count
            samples.append([Fraction(totals[1, d], totals[0, 0]) for d in (1, 2)])
    c1, c2 = [(y-x)/500 for x, y in zip(*samples)]
    print("Finite slope estimates:", float(c1), float(c2), float(c2/(c1+c2)))


def check_vertices():
    from hidden_seven_distance import LABELS
    for word, hits, cost in [('0000', 0, 0), ('77077977', 6, 3),
                             ('7777', 4, 3), ('0777', 3, 3), ('4327', 1, 2)]:
        den = 10 ** len(word) - 1
        reports = []
        assert word.count('7') == hits
        for j in range(len(word)):
            c = (int(word) * 10**j % den) * 1010 // den
            reports.append(sum(1 << i for i, r in enumerate(LABELS)
                               if 707 <= (c + 10**(j+1)*r) % 1010 < 808))
        state = (0, INITIAL)
        for cycle in range(2):
            total = 0
            for report in reports:
                state, gain, _, _ = advance(state, report)
                total += gain
            assert total == cost
            if cycle == 0:
                saved = state
            else:
                assert state == saved


def radius_four(edges, t):
    # Integer matrix proportional to A(1,t), as gains are 0, 1 or 2.
    p, q = t.numerator, t.denominator
    coeff = [q*q, p*q, p*p]
    rows = [[(j, coeff[d]) for j, _, d in row] for row in edges]

    def apply(v):
        return [sum(c*v[j] for j, c in row) for row in rows]

    v = [1] * len(rows)
    # Common rescaling keeps the integer lengths bounded and all positive.
    for _ in range(160):
        v = apply(v)
        shift = max(0, max(v).bit_length() - 320)
        v = [x >> shift for x in v]
    assert min(v) > 0
    w = v
    for _ in range(4):
        w = apply(w)
    ratios = [Fraction(x, y*q**8) for x, y in zip(w, v)]
    return min(ratios), max(ratios)


def root_interval(states, edges):
    zero = [[e for e in row if e[1] == 0] for row in edges]
    core = reach(zero, 0) & reach(zero, 0, reverse=True)
    targets = {i: [j for j, _, _ in zero[i] if j in core] for i in core}

    def apply(v):
        return {i: sum(v[j] for j in row) for i, row in targets.items()}

    v = dict.fromkeys(core, 1)
    for _ in range(256):
        v = apply(v)
    w = v
    for _ in range(4):
        w = apply(w)
    ratios = [Fraction(w[i], v[i]) for i in core if states[i][0][0] == 0]
    return min(ratios), max(ratios)


def derivative_interval(states, edges, bounds, sign):
    # Traces and first derivatives at u=0, v=sign, for powers of
    # the phase-zero block of the four-step matrix.
    starts = [i for i, s in enumerate(states) if s[0][0] == 0]
    size = len(starts)
    trace = [0] * (size + 1)
    deriv = [0] * (size + 1)
    signed = [(i, j, a, sign**d) for i, row in enumerate(edges) for j, a, d in row]
    for start in starts:
        v = [0] * len(edges)
        w = v.copy()
        v[start] = 1
        for n in range(1, 4*size+1):
            x = [0] * len(edges)
            y = x.copy()
            for i, j, a, weight in signed:
                if a:
                    y[j] += weight*v[i]
                else:
                    x[j] += weight*v[i]
                    y[j] += weight*w[i]
            v, w = x, y
            if n % 4 == 0:
                trace[n//4] += v[start]
                deriv[n//4] += w[start]

    # Differentiate Newton's identities for det(zI-M).
    coeff = [1]
    slope = [0]
    for n in range(1, size+1):
        value = -sum(coeff[n-j]*trace[j] for j in range(1, n+1))
        diff = -sum(slope[n-j]*trace[j]+coeff[n-j]*deriv[j] for j in range(1, n+1))
        assert value % n == diff % n == 0
        coeff.append(value//n)
        slope.append(diff//n)
    # Outward rounding before Horner keeps the denominators small.
    scale = 10**50
    lo = Fraction(int(bounds[0]*scale), scale)
    hi = Fraction(int(bounds[1]*scale)+1, scale)
    lower = upper = 0
    for c in slope:
        lower = min(lower*lo, lower*hi)+c
        upper = max(upper*lo, upper*hi)+c
    return lower, upper


def certify_binomial(states, edges):
    bounds = root_interval(states, edges)
    plus = derivative_interval(states, edges, bounds, 1)
    minus = derivative_interval(states, edges, bounds, -1)
    assert plus[0]*plus[1] > 0
    candidates = [(1+x/y)/2 for x in minus for y in plus]
    assert Fraction(78801169743, 10**13) < min(candidates)
    assert max(candidates) < Fraction(78801169744, 10**13)
    print("Certified 0.0078801169743 < p < 0.0078801169744")


def typical_cost(edges):
    eps = Fraction(1, 10**10)
    lo, _ = radius_four(edges, Fraction(1))
    left = radius_four(edges, 1-eps)[1]
    right = radius_four(edges, 1+eps)[1]
    # Convexity in log t. Bound log z for z>=1 between 1-1/z and z-1.
    assert left < lo < right
    lower = (1-left/lo) * (1-eps) / (4*eps)
    upper = (right/lo-1) * (1+eps) / (4*eps)
    assert Fraction(1342164174, 10**10) < lower <= upper < Fraction(1342164175, 10**10)
    print("Maximal report entropy distance bounds:", float(lower), float(upper))
    return lower, upper


if __name__ == '__main__':
    states, edges = graph()
    assert len(states) == 277 and sum(map(len, edges)) == 1853
    assert len(reach(edges, 0, True)) == len(states)
    sparse_checks(states, edges)
    first_order(edges)
    check_vertices()
    normals = [(1,-2,0), (6,-4,3), (0,4,3), (-4,8,3), (-2,1,0)]
    excesses = [facet_bound(edges, *t) for t in normals]
    assert excesses == [1, 5, 6, 11, 1]
    print("Facet excesses:", excesses)
    typical_cost(edges)
    certify_binomial(states, edges)
