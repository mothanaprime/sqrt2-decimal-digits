"""Exact moments for eight-row distance under uniform decimal input."""
from collections import defaultdict
from fractions import Fraction as Q

from hidden_seven_distance import LABELS, real_graph


def cell_width(state):
    (phase, _), cell = state
    cuts = [0] + sorted(101 - (10**phase * r % 101) for r in LABELS) + [101]
    return cuts[cell+1] - cuts[cell]


def stochastic_graph():
    graph = real_graph()
    index = {s: i for i, s in enumerate(graph)}
    widths = {s: cell_width(s) for s in graph}
    rows = []
    for s, edges in graph.items():
        row = [(index[v], Q(widths[v], 10 * widths[s]), gain, hit)
               for v, gain, _, hit in edges]
        assert sum(p for _, p, _, _ in row) == 1
        rows.append(row)
    for reverse in (False, True):
        adj = [[] for _ in rows]
        for i, row in enumerate(rows):
            for j, _, _, _ in row:
                adj[j if reverse else i].append(i if reverse else j)
        seen = {0}
        queue = [0]
        for i in queue:
            for j in adj[i]:
                if j not in seen:
                    seen.add(j)
                    queue.append(j)
        assert len(seen) == len(rows)
    return rows


def return_solver(rows):
    """Factor I-P with column 0 removed from P, then reuse for each reward."""
    size = len(rows)
    matrix = [defaultdict(Q, {i: Q(1)}) for i in range(size)]
    for i, row in enumerate(rows):
        for j, prob, _, _ in row:
            if j:
                matrix[i][j] -= prob
    active = set(range(size))
    steps = []
    while active:
        sources = {j: [] for j in active}
        for i in active:
            for j in matrix[i]:
                if i != j:
                    sources[j].append(i)
        k = min(active, key=lambda i: len(sources[i]) * len(matrix[i]))
        active.remove(k)
        pivot = matrix[k].pop(k)
        factors = []
        for i in sources[k]:
            factor = matrix[i].pop(k) / pivot
            factors.append((i, factor))
            for j, coeff in matrix[k].items():
                matrix[i][j] -= factor * coeff
        steps.append((k, pivot, matrix[k], factors))

    def solve(reward):
        x = list(reward)
        for k, _, _, factors in steps:
            for i, factor in factors:
                x[i] -= factor * x[k]
        for k, pivot, tail, _ in reversed(steps):
            x[k] = (x[k] - sum(v*x[j] for j, v in tail.items())) / pivot
        for i, row in enumerate(rows):
            assert x[i] == reward[i] + sum(p*x[j] for j, p, _, _ in row if j)
        return x

    return solve


def moments():
    rows = stochastic_graph()
    solve = return_solver(rows)
    duration = solve([Q(1)] * len(rows))
    print("states", len(rows), "edges", sum(map(len, rows)))
    means, potentials = [], []
    for column in (2, 3):
        totals = solve([sum(e[1] * e[column] for e in row) for row in rows])
        mean = totals[0] / duration[0]
        potential = [v - mean * t for v, t in zip(totals, duration)]
        assert potential[0] == 0
        means.append(mean)
        potentials.append(potential)
    assert means[1] == Q(1, 10)
    covariances = []
    for a, b in ((0, 0), (0, 1), (1, 1)):
        reward = []
        for i, row in enumerate(rows):
            total = Q(0)
            for e in row:
                def delta(k):
                    h = potentials[k]
                    return e[k+2] - means[k] + h[e[0]] - h[i]
                total += e[1] * delta(a) * delta(b)
            reward.append(total)
        covariances.append(solve(reward)[0] / duration[0])
    dd, da, aa = covariances
    assert aa == Q(9, 100) and dd * aa > da**2
    for name, x in zip(("mean D", "mean A", "var D", "cov D,A", "var A"),
                       means + covariances):
        print(name, x, float(x))
    print("var D-A", float(dd + aa - 2*da))


if __name__ == "__main__":
    moments()
