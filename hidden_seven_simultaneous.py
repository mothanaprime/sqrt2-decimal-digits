"""One avoiding candidate for every prefix of the eight reports."""

import argparse
from fractions import Fraction
from functools import lru_cache
from math import isqrt

from hidden_seven_distance import (
    ALLOWED, INITIAL, LABELS, REPORTS, STATES, TABLE, advance, all_states,
    allowed_tail, candidate_errors, extra, real_graph, sample_reports, tail_state,
)


@lru_cache(maxsize=None)
def predecessors(state, mask):
    """All optimal incoming edges, with their digits, for each usable tail."""
    h, costs = state
    (phase, new), gain, _, _ = advance(state, mask)
    result = []
    for u, row in enumerate(TABLE[h]):
        edges = []
        if allowed_tail(phase, u):
            for digit in ALLOWED:
                i, report = row[digit]
                if costs[i] + (mask != report) == gain + new[u]:
                    edges.append((i, digit))
        result.append(tuple(edges))
    return tuple(result)


def check_backtracking(states):
    tested = 0
    for state in states:
        h, costs = state
        for mask in REPORTS[h]:
            (phase, new), _, _, _ = advance(state, mask)
            for u, edges in enumerate(predecessors(state, mask)):
                if not allowed_tail(phase, u) or new[u] > 1:
                    continue
                assert any(allowed_tail(h, i) and costs[i] <= 1 for i, _ in edges)
                tested += 1
    print("Optimal predecessor checks", tested)


def boundary(r, h):
    numerator = (-10**h * r) % 101
    right = tail_state(h, Fraction(numerator, 101))
    digit = 10 * numerator // 101 if r else 9
    return (right - 1) % 9, right, digit


def check_boundary_cycles(states):
    for r in (0,) + LABELS:
        if "7" in str(((-r) % 101) * 99):
            continue
        graph = {}
        bad = []
        for state in states:
            h, costs = state
            left, right, digit = boundary(r, h)
            if costs[left] > 1:
                continue
            if costs[right] == 2:
                bad.append(state)
            following, _, _ = boundary(r, (h + 1) % 4)
            before, expected = TABLE[h][following][digit]
            assert before == left
            graph[state] = []
            for mask in REPORTS[h]:
                target, gain, _, _ = advance(state, mask)
                value = target[1][following]
                if value <= 1 and costs[left] + (mask != expected) == gain + value:
                    graph[state].append(target)
        for start in bad:
            pending = list(graph[start])
            seen = set()
            while pending:
                current = pending.pop()
                assert current != start
                if current not in seen:
                    seen.add(current)
                    pending.extend(graph[current])
        print("Boundary, vertices, edges, excluded recurrent vertices",
              r, len(graph), sum(map(len, graph.values())), len(bad))


def reports_for_fraction(x, length):
    result = []
    for j in range(length):
        mask = sum(1 << i for i, r in enumerate(LABELS)
                   if int(10**(j+1) * (x + Fraction(r, 101))) % 10 == 7)
        result.append(mask)
    return result


def check_period():
    reports = reports_for_fraction(Fraction(1, 27), 12)
    state = (0, INITIAL)
    active = set(STATES)
    failures = []
    gains = []
    for n, mask in enumerate(reports, 1):
        target, _, gain, _ = advance(state, mask)
        gains.append(gain)
        minimum = extra(*target)
        best = {u for u in STATES if allowed_tail(target[0], u) and target[1][u] == minimum}
        if active:
            edges = predecessors(state, mask)
            active = {u for u in best if any(i in active for i, _ in edges[u])}
            if not active:
                failures.append(n)
        else:
            active = best
        state = target
    assert failures == [6, 9] and state == (0, INITIAL) and active == set(STATES)
    witness = reports_for_fraction(Fraction(6999036999, 10**12 - 1), 12)
    lag = 0
    excess = []
    for received, predicted, gain in zip(reports, witness, gains):
        lag += (received != predicted) - gain
        excess.append(lag)
    assert max(excess) == 1 and excess.count(1) == 2 and lag == 0
    print("Periodic reports", reports, "gains", gains, "forced misses by", failures)
    print("Periodic candidate excess over G", excess)


def exact_prefix_counts(start, reports, cap, trace=False):
    """Maximize the number of whole-tail optima attained up to a chosen last hit."""
    state = (start % 4, INITIAL)
    scores = [0] * 9
    best = stop = 0
    history = []
    increments = bytearray()
    finite_increments = bytearray()
    for n, mask in enumerate(reports, 1):
        target, finite, full, _ = advance(state, mask)
        minimum = extra(*target)
        updated = [-1] * 9
        choices = bytearray([255] * 9)
        last = -1
        for u, edges in enumerate(predecessors(state, mask)):
            if target[1][u] > cap:
                continue
            top = -1
            for i, digit in edges:
                if scores[i] > top:
                    top = scores[i]
                    choices[u] = digit
            if top < 0:
                continue
            hit = target[1][u] == minimum
            updated[u] = top + hit
            if hit:
                last = max(last, updated[u])
        if last > best:
            best = last
            stop = n
        if trace:
            history.append(bytes(choices))
            increments.append(full)
            finite_increments.append(finite)
        state, scores = target, updated
    if trace:
        assert stop == len(reports)
        cell = next(i for i in STATES if scores[i] == best and state[1][i] == extra(*state))
        errors = candidate_errors(start, reports, history, cell)
        lag = attained = finite_lag = 0
        for error, gain, finite in zip(errors, increments, finite_increments):
            lag += error - gain
            finite_lag += error - finite
            assert 0 <= finite_lag <= cap
            assert lag in (0, 1)
            attained += lag == 0
        assert attained == best and lag == 0
    return best, stop


def check_first_conflict():
    length = 381
    scale = 10**length
    root = isqrt(2 * (101 * scale)**2)
    rows = [str((root + r * scale) // 101)[-length:] for r in LABELS]
    reports = [sum(1 << i for i, d in enumerate(column) if d == "7")
               for column in zip(*rows)]
    assert exact_prefix_counts(0, reports[:-1], 2) == (380, 380)
    assert exact_prefix_counts(0, reports, 2)[0] == 380
    print("First incompatible prefix for sqrt(2)", length)


def pack_step(state, active, mask):
    target = advance(state, mask)[0]
    minimum = extra(*target)
    edges = predecessors(state, mask)
    keep = frozenset(u for u in STATES if allowed_tail(target[0], u)
                     and target[1][u] == minimum
                     and (active is None or any(i in active for i, _ in edges[u])))
    return target, keep or None, int(not keep)


def conflict_packing(start, reports):
    """Greedily end each disjoint conflict at its first impossible prefix."""
    state, active, count = (start % 4, INITIAL), None, 0
    for mask in reports:
        state, active, gain = pack_step(state, active, mask)
        count += gain
    return count


def check_local_bound():
    todo = [(s, i, None) for s, i in real_graph()]
    graph = {}
    while todo:
        x = todo.pop()
        if x in graph:
            continue
        state, i, active = x
        graph[x] = set()
        for j, row in enumerate(TABLE[state[0]]):
            for d, (previous, mask) in enumerate(row):
                if previous != i:
                    continue
                target, keep, gain = pack_step(state, active, mask)
                y = target, j, keep
                graph[x].add((y, gain, d))
                if y not in graph:
                    todo.append(y)
    assert len(graph) == 1226
    for digits, depth, local in [({7}, 4, 1), ({0, 9}, 2, 0), ({0, 6, 8}, 3, 1)]:
        values = dict.fromkeys(graph, 0)
        for step in range(depth + 1):
            new = {x: max([0] + [gain - (d in digits) + values[y]
                                for y, gain, d in edges])
                   for x, edges in graph.items()}
            if new == values:
                break
            values = new
        else:
            raise AssertionError("potential did not stabilize")
        assert step == depth
        assert max(v for (_, _, a), v in values.items() if a is None) == local
        assert max(v for ((_, c), _, a), v in values.items()
                   if a is None and c == INITIAL) == 0
        print("Packing bound", sorted(digits), "local excess", local, "fresh start 0")

    masks = reports_for_fraction(Fraction(70, 9999), 4)
    state, active = (0, INITIAL), None
    cuts = []
    for block in range(4):
        count = 0
        for mask in masks:
            state, active, gain = pack_step(state, active, mask)
            count += gain
        cuts.append((state, active, count))
    assert [c for _, _, c in cuts] == [0, 1, 1, 1]
    assert cuts[1] == cuts[2]


def check_alphabets(states):
    for word, length in [("007000700", 7), ("6679966799667996679966", 20),
                         ("7899789978", 8)]:
        p, b = int(word), 10**len(word)
        for r in LABELS:
            low = (101*p + r*b)*10**length
            high = (101*(p+1) + r*b)*10**length
            assert low // (101*b) == (high-1) // (101*b)
        masks = reports_for_fraction(Fraction(p, b), length)
        cuts = []
        for state in states:
            if state[0] != 0:
                continue
            active = None
            for n, mask in enumerate(masks, 1):
                state, active, gain = pack_step(state, active, mask)
                if gain:
                    cuts.append(n)
                    break
            else:
                raise AssertionError("word failed to force conflict")
        assert max(cuts) == length
        print("Conflict word", word, "latest cut", length)


def sample():
    start, reports, _ = sample_reports()
    packed = conflict_packing(start, reports)
    assert packed == 1800
    print("Disjoint conflicts", packed)
    unrestricted = exact_prefix_counts(start, reports, 2)
    restricted = exact_prefix_counts(start, reports, 1, trace=True)
    assert unrestricted == restricted == (998072, len(reports))
    print("Maximum simultaneous G optima", unrestricted[0])


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--sample", action="store_true")
    args = parser.parse_args()
    states = all_states()
    check_backtracking(states)
    check_boundary_cycles(states)
    check_period()
    check_first_conflict()
    check_local_bound()
    check_alphabets(states)
    if args.sample:
        sample()
