"""Exact graph checks for the dimension spectrum of original decimal inputs."""

from collections import Counter
from fractions import Fraction as Q

from hidden_seven_distance import real_graph, LABELS


# Each triple (a,d,c) gives the supporting inequality a*A + d*D + c <= 0
# for normalized frequencies. The origin lies on the last and first sides.
SIDES = [(1, -2, 0), (6, -4, -3), (0, 4, -3), (-4, 8, -3), (-2, 1, 0)]


def graph_data():
    raw = real_graph()
    index = {v: i for i, v in enumerate(raw)}
    graph = [[(index[t], a, d) for t, d, _, a in row] for row in raw.values()]
    phase = [s[0][0] for s in raw]
    lengths = []
    for (h, _), cell in raw:
        cuts = sorted([0, 101] + [101 - (10**h * r % 101) for r in LABELS])
        lengths.append(cuts[cell + 1] - cuts[cell])
    assert len(graph) == 503 and sum(map(len, graph)) == 5151
    for i, row in enumerate(graph):
        assert sum(lengths[j] for j, _, _ in row) == 10 * lengths[i]
    return graph, phase, lengths


def components(graph):
    """Strong components with a cycle. All closed walks have length divisible by four."""
    reverse = [[] for _ in graph]
    for i, row in enumerate(graph):
        for j, _, _ in row:
            reverse[j].append(i)
    order = []
    seen = set()

    def visit(i):
        if i in seen:
            return
        seen.add(i)
        for j, _, _ in graph[i]:
            visit(j)
        order.append(i)

    for i in range(len(graph)):
        visit(i)
    seen.clear()
    for root in reversed(order):
        if root in seen:
            continue
        stack = [root]
        component = set()
        while stack:
            i = stack.pop()
            if i not in seen:
                seen.add(i)
                component.add(i)
                stack.extend(reverse[i])
        if len(component) > 1:
            yield component


def tight(graph, normal):
    a, d, c = normal
    height = [0] * len(graph)
    for _ in range(len(graph)):
        new = height.copy()
        for i, row in enumerate(graph):
            for j, hit, cost in row:
                new[j] = max(new[j], height[i] + a * hit + d * cost + c)
        if new == height:
            return [[(j, hit, cost) for j, hit, cost in row
                     if height[j] == height[i] + a * hit + d * cost + c]
                    for i, row in enumerate(graph)]
        height = new
    raise AssertionError("positive cycle")


def return_polynomial(graph, phase, component):
    """Characteristic polynomial on one phase, with powers of X removed."""
    layer = min(([i for i in component if phase[i] == h] for h in range(4)), key=len)
    # Traces of the first m powers of the four-step return matrix of size m.
    traces = [0] * len(layer)
    neighbours = {i: [j for j, _, _ in graph[i] if j in component] for i in component}
    for start in layer:
        counts = {start: 1}
        for step in range(4 * len(layer)):
            new = Counter()
            for i, value in counts.items():
                for j in neighbours[i]:
                    new[j] += value
            counts = new
            if step % 4 == 3:
                traces[step // 4] += counts[start]
    coefficients = [1]
    for n in range(1, len(layer) + 1):
        numerator = -sum(coefficients[n-i] * traces[i-1] for i in range(1, n+1))
        assert numerator % n == 0
        coefficients.append(numerator // n)
    while coefficients[-1] == 0:
        coefficients.pop()
    return coefficients


def stationary(graph, lengths):
    """Solve pi P = pi by exact elimination with one free coordinate."""
    size = len(graph)
    rows = {i: {i: Q(-1)} for i in range(size)}
    for i, edges in enumerate(graph):
        for j, _, _ in edges:
            rows[j][i] = rows[j].get(i, 0) + Q(lengths[j], 10 * lengths[i])
    saved = []
    while len(rows) > 1:
        # Eliminate a short equation, keeping variable zero until the end.
        i = min((j for j in rows if j), key=lambda j: len(rows[j]))
        pivot = rows.pop(i)
        diagonal = pivot.pop(i)
        formula = {j: -a / diagonal for j, a in pivot.items()}
        saved.append((i, formula))
        for row in rows.values():
            if i in row:
                factor = row.pop(i)
                for j, a in formula.items():
                    row[j] = row.get(j, 0) + factor * a
    assert rows[0].get(0, 0) == 0
    values = {0: Q(1)}
    for i, formula in reversed(saved):
        values[i] = sum(a * values[j] for j, a in formula.items())
    total = sum(values.values())
    pi = [values[i] / total for i in range(size)]
    assert min(pi) > 0
    incoming = [Q(0)] * size
    hits = cost = Q(0)
    for i, edges in enumerate(graph):
        for j, a, d in edges:
            mass = pi[i] * Q(lengths[j], 10 * lengths[i])
            incoming[j] += mass
            hits += mass * a
            cost += mass * d
    assert incoming == pi and hits == Q(1, 10)
    return cost


def check_return_words(graph, phase, side):
    face = tight(graph, SIDES[side])
    component, = components(face)
    if side == 1:
        root, = [i for i in component if sum(j in component for j, _, _ in face[i]) > 1]
    else:
        root, = [i for i in component if phase[i] == 2]
    # A cycle avoiding this root cannot exist. Check this directly as well.
    residual = [[e for e in row if e[0] in component and e[0] != root]
                if i in component and i != root else [] for i, row in enumerate(face)]
    assert not list(components(residual))

    def returns(i, length, hits, cost):
        for j, a, d in face[i]:
            if j not in component:
                continue
            totals = length + 1, hits + a, cost + d
            if j == root:
                yield totals
            else:
                yield from returns(j, *totals)

    words = Counter(returns(root, 0, 0, 0))
    expected = ({(8, 6, 3): 1, (4, 4, 3): 1} if side == 1 else
                {(4, 3, 3): 18, (4, 4, 3): 1})
    assert words == expected
    print("side", side, "return words", words)


def main():
    graph, phase, lengths = graph_data()
    assert list(components(graph)) == [set(range(len(graph)))]
    for i, side in enumerate(SIDES):
        assert any(components(tight(graph, side)))
        normal = tuple(a+b for a, b in zip(side, SIDES[i-1]))
        face = tight(graph, normal)
        for component in components(face):
            edges = sum(j in component for v in component for j, _, _ in face[v])
            poly = return_polynomial(face, phase, component)
            print("vertex", i, "vertices", len(component), "edges", edges, "poly", poly)
    check_return_words(graph, phase, 1)
    check_return_words(graph, phase, 2)
    cost = stationary(graph, lengths)
    assert cost == Q(338801748246394430280428239681, 3482062034089173807175256000000)
    print("Full dimension at", Q(1, 10), cost, float(cost))


if __name__ == "__main__":
    main()
