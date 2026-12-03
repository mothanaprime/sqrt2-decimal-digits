"""Prefix compatibility in the nine-cell distance graph."""
import argparse
from functools import lru_cache
from fractions import Fraction
from hidden_seven_distance import TABLE, INITIAL, REPORTS, allowed_tail, advance, extra
from hidden_seven_simultaneous import boundary, predecessors
from eight_normal_distance import cell_width, return_solver


@lru_cache(None)
def moves(vertex):
    state, u = vertex
    result = []
    for v, row in enumerate(TABLE[state[0]]):
        for digit, (previous, report) in enumerate(row):
            if previous == u:
                new, _, _, _ = advance(state, report)
                result.append(((new, v), digit, report))
    return result


@lru_cache(None)
def best(state):
    h, costs = state
    low = extra(h, costs)
    return frozenset(i for i in range(9) if allowed_tail(h, i) and costs[i] == low)


@lru_cache(None)
def follow(state, mask, cells):
    return frozenset(u for u, edges in enumerate(predecessors(state, mask))
                     if any(i in cells for i, digit in edges))


def initial():
    return [((0, INITIAL), u) for u in range(9)]


def update(vertex, scores, target, mask, cap):
    """Maximize exact hits among paths optimal for the same terminal cell."""
    state = target[0]
    row_best = best(state)
    updated = []
    for u, edges in enumerate(predecessors(vertex[0], mask)):
        options = [scores[i] for i, _ in edges if scores[i] is not None]
        if state[1][u] > cap or not options:
            updated.append(None)
        else:
            updated.append(max(options) + int(u in row_best))
    gain = max(v for v in updated if v is not None)
    return tuple(None if v is None else v-gain for v in updated), gain


def build(cap):
    states = [(u, (0,)*9) for u in initial()]
    index = {s: i for i, s in enumerate(states)}
    rows = []
    for vertex, scores in states:
        assert all((v is not None) == (allowed_tail(vertex[0][0], i) and vertex[0][1][i] <= cap)
                   for i, v in enumerate(scores))
        row = []
        for target, digit, mask in moves(vertex):
            new, gain = update(vertex, scores, target, mask, cap)
            node = target, new
            if node not in index:
                index[node] = len(states)
                states.append(node)
            row.append((index[node], gain, digit, mask))
        rows.append(row)
    spread = -min(v for _, scores in states for v in scores if v is not None)
    print("cap, vertices, edges, spread", cap, len(states), sum(map(len, rows)), spread, flush=True)
    return states, rows


def reachable(adj, start):
    queue = [start]
    seen = set(queue)
    for i in queue:
        for j in adj[i]:
            if j not in seen:
                seen.add(j)
                queue.append(j)
    return seen


def mean(states, rows):
    """The stationary edge reward is the limit of maximal score per cut."""
    core = list(range(len(rows)))
    assert list(cyclic_parts(rows)) == [set(core)]
    print("recurrent", len(core), flush=True)
    index = {s: i for i, s in enumerate(core)}
    chain = []
    for i in core:
        row = [(index[j], Fraction(cell_width(states[j][0]), 10*cell_width(states[i][0])),
                gain, digit) for j, gain, digit, _ in rows[i]]
        assert sum(p for _, p, _, _ in row) == 1
        chain.append(row)
    solve = return_solver(chain)
    duration = solve([Fraction(1)] * len(chain))[0]
    reward = solve([sum(p*g for _, p, g, _ in row) for row in chain])[0]
    print("miss", 1-reward/duration, float(1-reward/duration), flush=True)
    return reward/duration


def boundary_edges(states, rows, r):
    """Keep left-limit paths of maximal conditional score with a dearer right cell."""
    result = []
    for ((state, _), scores), row in zip(states, rows):
        h, c = state
        left, right, digit = boundary(r, h)
        dest = boundary(r, (h+1) % 4)[0]
        choices = []
        if c[right] > c[left] and scores[left] is not None:
            for j, gain, b, report in row:
                new, new_scores = states[j]
                if new_scores[dest] is None:
                    continue
                if (left, digit) not in predecessors(state, report)[dest]:
                    continue
                if scores[left] + int(dest in best(new[0])) == gain + new_scores[dest]:
                    choices.append((j, b, report))
        result.append(choices)
    return result


def cyclic_parts(rows):
    adj = [[j for j, *_ in row] for row in rows]
    rev = [[] for _ in rows]
    for i, row in enumerate(adj):
        for j in row:
            rev[j].append(i)
    left = set(range(len(rows)))
    while left:
        i = min(left)
        comp = reachable(adj, i) & reachable(rev, i)
        left -= comp
        if len(comp) > 1 or i in adj[i]:
            yield comp


def check_requests():
    # Branch on whether the current cut is required to attain G.
    starts = [(h, INITIAL) for h in range(4)]
    queue = [(s, best(s), best(s)) for s in starts]
    seen = set(queue)
    for state, free, capped in queue:
        for report in REPORTS[state[0]]:
            target = advance(state, report)[0]
            a = follow(state, report, free)
            b = frozenset(j for j in follow(state, report, capped) if target[1][j] <= 1)
            g = best(target)
            assert a & g == b & g
            for next_state in [(target, a, b), (target, a & g, b & g)]:
                if next_state[1] and next_state not in seen:
                    seen.add(next_state)
                    queue.append(next_state)
    assert len(queue) == 1158


def check_regret(states, rows):
    # z = best count attained at any last exact cut minus current
    # maximum score among conditionally optimal paths.
    queue = [(i, 0) for i in range(9)]
    seen = set(queue)
    bound = 0
    for i, z in queue:
        scores = states[i][1]
        bound = max(bound, z-min(x for x in scores if x is not None))
        for j, gain, _, _ in rows[i]:
            (state, _), new_scores = states[j]
            last = max(new_scores[u] for u in best(state))
            item = (j, max(z-gain, last))
            if item not in seen:
                seen.add(item)
                queue.append(item)
    assert len(queue) == 2377 and bound == 4
    assert {z for _, z in queue} == {0, 1, 2}


def check_miss_bound(states, rows):
    # Maximize length minus score gain minus three times the true hit count.
    potential = [0] * len(states)
    for _ in range(12):
        updated = [max([0] + [1-g-3*(digit == 7)+potential[j]
                              for j, g, digit, _ in row]) for row in rows]
        if updated == potential:
            break
        potential = updated
    else:
        raise AssertionError("The upper bound did not stabilize")
    assert max(potential) == 5 and max(potential[:9]) == 0

    # The cyclic decimal .70000100... begins in cell 6. Its last
    # transition returns to the same costs and normalized scores.
    word = "70000100"
    numerator = int(word)
    denominator = 10**len(word)-1
    from hidden_seven_distance import tail_state
    assert tail_state(0, Fraction(numerator, denominator)) == 6
    i = 6
    gains = []
    for h, digit in enumerate(word, 1):
        cell = tail_state(h % 4, Fraction(numerator * 10**h % denominator, denominator))
        i, gain = next((j, g) for j, g, d, _ in rows[i]
                       if d == int(digit) and states[j][0][1] == cell)
        gains.append(gain)
        if h == 7:
            assert max(states[i][1][u] for u in best(states[i][0][0])) == 0
    assert i == 6 and gains == [1]*7+[-2]


def check_exception(states, rows):
    for r in (2, 39, 100):
        assert not list(cyclic_parts(boundary_edges(states, rows, r)))
    marked = boundary_edges(states, rows, 0)
    small, large = sorted(cyclic_parts(marked), key=len)
    assert (len(small), len(large)) == (4, 16)
    assert all(d == 9 for i in small for j, d, _ in marked[i] if j in small)
    inner = {i: [(j, d, m) for j, d, m in marked[i] if j in large] for i in large}
    assert sum(map(len, inner.values())) == 22
    for i, row in inner.items():
        state = states[i][0][0]
        assert 8 in best(state)
        for j, digit, mask in row:
            assert digit in ((0,) if state[0] % 2 == 0 else (0, 7))
            digits = {d for u in best(states[j][0][0])
                      for k, d in predecessors(state, mask)[u] if k in best(state)}
            assert digits == {9}

    # Entry after 070. Four-step paths can prescribe both even digits,
    # with the next phase-three vertex anticipating the next even digit.
    candidates = set(range(9))
    for x in (0, 7, 0):
        candidates = {j for i in candidates for j, _, d, _ in rows[i] if d == x}
    starts = {i for i in large if states[i][0][0][0] == 3}
    assert len(starts) == 2 and starts <= candidates
    for i in starts:
        first, = {d for _, d, _ in inner[i]}
        paths = [(i, ())]
        for _ in range(4):
            paths = [(j, w+(d,)) for k, w in paths for j, d, _ in inner[k]]
        assert set(paths) == {(j, (first, 0, b, 0)) for j in starts for b in (0, 7)}
    assert {d for i in starts for _, d, _ in inner[i]} == {0, 7}
    print("Finite requests, regret and both boundary components verified.")


if __name__ == '__main__':
    check_requests()
    states, rows = build(1)
    check_regret(states, rows)
    check_miss_bound(states, rows)
    check_exception(states, rows)
    missed = 1 - mean(states, rows)
    assert missed == Fraction(1050250866032544401503668828364463617299685086571862929,
                              555833249986104945061177248942077659976002800000000000000)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sample", action="store_true", help="also check the million columns with gmpy2")
    if parser.parse_args().sample:
        from hidden_seven_distance import sample_reports
        from local_prefix_conflict_words import conflict

        start, reports, _ = sample_reports()
        state = (start % 4, INITIAL)
        cuts = []
        for i, (a, b) in enumerate(zip(reports, reports[1:])):
            if conflict(state, a, b):
                cuts.append(i)
            state = advance(state, a)[0]
        assert len(cuts) == 1261 and cuts[0] == 527
        assert min(j-i for i, j in zip(cuts, cuts[1:])) == 3
        print("Two-step conflicts in sample:", len(cuts))
