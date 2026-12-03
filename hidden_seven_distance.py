"""Exact online Hamming distances for the eight labelled observations."""

import argparse
from collections import Counter, deque
from functools import lru_cache
from fractions import Fraction

from hidden_seven_observers import LABELS

STATES = range(9)
ALLOWED = tuple(d for d in range(10) if d != 7)
INITIAL = (0, 0, 0, 0, 0, 0, 0, 0, 0)


def allowed_tail(phase, state):
    return (phase, state) != (3, 4)


def prepend(phase, tail, digit):
    shifts = [10 * (10**phase * r % 101) for r in LABELS]
    order = sorted(range(8), key=lambda i: -(shifts[i] % 101))
    values = [digit + shift // 101 + (i in order[:tail])
              for i, shift in enumerate(shifts)]
    previous = sum(v >= 10 for v in values)
    report = sum(1 << i for i, v in enumerate(values) if v % 10 == 7)
    return previous, report


TABLE = [[[prepend(h, t, d) for d in range(10)] for t in STATES] for h in range(4)]
REPORTS = [sorted({m for row in layer for _, m in row} | {-1}) for layer in TABLE]


def extra(h, costs):
    return min(v for i, v in enumerate(costs) if allowed_tail(h, i))


@lru_cache(maxsize=None)
def advance(state, report):
    h, costs = state
    updated = []
    choices = []
    for row in TABLE[h]:
        cost, digit = min((costs[row[d][0]] + (row[d][1] != report), d) for d in ALLOWED)
        updated.append(cost)
        choices.append(digit)
    next_phase = (h + 1) % 4
    gain = min(updated)
    full_gain = extra(next_phase, updated) - extra(h, costs)
    assert gain in (0, 1, 2) and full_gain in (0, 1)
    return (next_phase, tuple(v - gain for v in updated)), gain, full_gain, bytes(choices)


def tail_state(h, value):
    return sum(value >= Fraction(101 - (10**h * r % 101), 101) for r in LABELS)


def verify_tails():
    for h in range(4):
        cells = {tail_state(h, Fraction(100*a + 10*b + c, 1000))
                 for a in ALLOWED for b in ALLOWED for c in ALLOWED}
        assert cells == {i for i in STATES if allowed_tail(h, i)}
        assert all(allowed_tail(h, row[d][0]) for row in TABLE[h] for d in ALLOWED)
    assert tail_state(3, Fraction(75, 101)) == 4
    assert tail_state(3, Fraction(76, 101)) == 5
    # Cutting a limiting string of nines at phase 3 subtracts one from
    # each shifted prefix. Only one of the eight endings changes a 7.
    endings = [99 * (1000 * r % 101) for r in LABELS]
    assert [v for v in endings if str(v).rstrip("0")[-1] in "78"] == [297]
    for h, a, b, cells in [(2, 48, 58, {277}), (3, 30, 71, set(range(737, 778)))]:
        assert {c for c in range(1010)
                if all(707 <= (c + 10**(h+1)*r) % 1010 < 808 for r in (a, b))} == cells


def all_states():
    queue = deque([(0, INITIAL)])
    seen = set()
    terminal_pair = sum(1 << LABELS.index(r) for r in (48, 58))
    while queue:
        state = queue.popleft()
        if state in seen:
            continue
        seen.add(state)
        h, costs = state
        assert extra(h, costs) <= 1
        for report in REPORTS[h]:
            target, gain, _, _ = advance(state, report)
            surcharge = h == 2 and report == terminal_pair and gain == 0
            assert extra(*target) == int(surcharge)
            queue.append(target)
    assert all((h, INITIAL) in seen for h in range(4))
    return sorted(seen)


def minimum_states(states, outputs):
    # Two histories are equivalent if every continuation gives the same increments.
    # Reports absent from every phase all have the same effect as -1.
    alphabet = sorted(set().union(*REPORTS))
    classes = dict.fromkeys(states, 0)
    transitions = {}
    for state in states:
        actual = set(REPORTS[state[0]])
        transitions[state] = [advance(state, m if m in actual else -1) for m in alphabet]
    while True:
        ids = {}
        refined = {}
        for state in states:
            signature = tuple((classes[t[0]], tuple(t[i] for i in outputs))
                              for t in transitions[state])
            refined[state] = ids.setdefault(signature, len(ids))
        if classes == refined:
            return len(ids)
        classes = refined


def real_graph():
    queue = deque(((h, INITIAL), u) for h in range(4) for u in STATES)
    graph = {}
    while queue:
        src = queue.popleft()
        if src in graph:
            continue
        state, u = src
        edges = []
        for v, row in enumerate(TABLE[state[0]]):
            for d, (previous, report) in enumerate(row):
                if previous != u:
                    continue
                new, gain, full_gain, _ = advance(state, report)
                target = (new, v)
                edges.append((target, gain, full_gain, int(d == 7)))
                queue.append(target)
        graph[src] = edges
    return graph


def certify(graph, weight):
    # Longest path from any start, including paths of length zero.
    score = {s: 0 for s in graph if s[0][1] == INITIAL}
    for depth in range(len(graph) + 1):
        new = score.copy()
        for src, value in score.items():
            for dst, finite, full, hit in graph[src]:
                candidate = value + weight(finite, full, hit)
                if dst not in new or new[dst] < candidate:
                    new[dst] = candidate
        if new == score:
            assert len(score) == len(graph)
            print("longest paths stabilize at", depth, "maximum", max(score.values()))
            return score
        score = new
    raise AssertionError("positive cycle")


def check_block(block, tail, expected):
    # Read the actual reports backwards from the prescribed right-hand cell.
    reports = []
    cell = tail
    for j in reversed(range(len(block))):
        cell, mask = TABLE[j % 4][cell][int(block[j])]
        reports.append(mask)
    assert cell == tail
    state = (0, INITIAL)
    totals = []
    finite = full = 0
    for mask in reversed(reports):
        state, a, b, _ = advance(state, mask)
        finite += a
        full += b
        totals.append((finite, full))
    assert state == (0, INITIAL)
    assert totals[-1] == (expected, expected)
    return totals


def verify():
    verify_tails()
    states = all_states()
    spread = max(max(c) for h, c in states)
    assert len(states) == 163 and spread == 2
    print("online states", len(states), "maximum spread", spread)
    sizes = [minimum_states(states, o) for o in [(1,), (2,), (1, 2)]]
    print("minimal increment machines", sizes)
    assert sizes == [132, 131, 132]
    graph = real_graph()
    print("true graph", len(graph), sum(map(len, graph.values())))
    assert max(certify(graph, lambda finite, full, hits: finite - 2*hits).values()) == 0
    assert max(certify(graph, lambda finite, full, hits: hits - 2*finite).values()) == 1
    upper = certify(graph, lambda finite, full, hits: full - 2*hits)
    assert all(v <= int(not allowed_tail(h, u)) for ((h, _), u), v in upper.items())
    periods = {
        "5027": [(0, 0), (0, 0), (0, 1), (2, 2)],
        "7070": [(0, 0), (0, 0), (1, 1), (1, 1)],
    }
    for block, expected in periods.items():
        tail = tail_state(0, Fraction(int(block), 9999))
        totals = check_block(block, tail, expected[-1][0])
        assert totals == expected
        print(block, totals)
    assert tail_state(0, Fraction(4444, 10000)) == tail_state(0, Fraction(4445, 10000)) == 4
    for suffix, cost in [("4327", 2), ("4427", 2), ("7070", 1), ("7071", 1), ("0000", 0)]:
        check_block("4444" + suffix, 4, cost)


def sample_reports():
    from gmpy2 import isqrt, mpz
    start, length = 1_000_000, 1_000_000
    scale = mpz(10) ** (start + length)
    square = 2 * (101 * scale) ** 2
    root = isqrt(square)
    assert root**2 <= square < (root + 1)**2
    reports = bytearray(length)
    for i, r in enumerate(LABELS):
        digits = ((root + r * scale) // 101).digits()[-length:]
        for j, d in enumerate(digits):
            if d == "7":
                reports[j] |= 1 << i
    digits = isqrt(2 * scale**2).digits()[-length:]
    return start, reports, digits.count("7")


def candidate_errors(start, reports, history, cell):
    """Recover a terminating witness and check its columns by integer division."""
    from gmpy2 import mpz
    length = len(reports)
    h = (start + length) % 4
    suffix = next(
        t for t in range(1000)
        if "7" not in str(t) and tail_state(h, Fraction(t, 1000)) == cell
    )
    candidate = bytearray(length)
    for j in reversed(range(length)):
        digit = history[j][cell]
        candidate[j] = 48 + digit
        cell = TABLE[(start + j) % 4][cell][digit][0]
    assert b"7" not in candidate
    prefix = mpz(bytes(candidate), 10)
    unit = mpz(10) ** length
    different = bytearray(length)
    for i, r in enumerate(LABELS):
        label = r * pow(10, start, 101) % 101
        integer = prefix + (101 * suffix + 1000 * label * unit) // 101000
        shifted = (integer % unit).digits().zfill(length)
        for j, digit in enumerate(shifted):
            if (digit == "7") != bool(reports[j] & (1 << i)):
                different[j] = 1
    print("verified terminating witness", candidate[:16].decode(), "...", f"{suffix:03}", sum(different))
    return different


def sample():
    start, reports, hits = sample_reports()
    state = (start % 4, INITIAL)
    finite = full = 0
    exceptions = Counter()
    history = []
    for j, mask in enumerate(reports, 1):
        state, a, b, choices = advance(state, mask)
        history.append(choices)
        finite += a
        full += b
        if full != finite:
            exceptions[(start + j) % 4] += 1
    print("million positions: sevens, finite, full", hits, finite, full)
    print("prefixes with different distances by terminal phase", exceptions)

    h, costs = state
    cell = next(i for i in STATES if allowed_tail(h, i) and costs[i] == extra(h, costs))
    assert sum(candidate_errors(start, reports, history, cell)) == full


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--sample", action="store_true")
    args = parser.parse_args()
    verify()
    if args.sample:
        sample()
