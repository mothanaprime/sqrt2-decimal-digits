"""Exact prefix-conflict tests for every one-row extension of the eight observers."""

from bisect import bisect_right
from collections import Counter
from itertools import product
from math import lcm

ORIGINAL = (2, 30, 39, 48, 58, 63, 71, 100)
INTERIOR = frozenset(range(1, 9))
TWO_DIGITS = {3: "6766", 13: "6766", 20: "7666", 81: "6676"}
WITNESSES = {
    **TWO_DIGITS, 9: "11176463", 15: "65111217", 19: "11167125",
    25: "111765211225", 26: "322571258813", 59: "4537",
    70: "1871", 76: "113324723318", 82: "16713318",
}
DOUBLE_BOUND = {22, 23, 78, 79}


def live_cells():
    """Inner and outer approximations coincide after four predecessor steps."""
    def step(cells):
        return {(101*d+y)//10 for d in range(10) if d != 7 for y in cells}

    lower, upper = {0}, set(range(101))
    for _ in range(4):
        lower, upper = step(lower), step(upper)
    assert lower == upper == set(range(101)) - set(range(71, 80))
    return lower


LIVE = live_cells()


class Machine:
    def __init__(self, labels):
        self.labels = ORIGINAL + (labels,) if isinstance(labels, int) else tuple(labels)
        self.cuts = [sorted([0, 101] + [(-r * 10**h) % 101 for r in self.labels])
                     for h in range(4)]
        self.live = [tuple(i for i, (a, b) in enumerate(zip(cuts, cuts[1:]))
                           if any(y in LIVE for y in range(a, b))) for cuts in self.cuts]
        self.true = {(h, i): [] for h in range(4) for i in range(len(self.cuts[h])-1)}
        self.legal = []
        self.cache = {}
        for h in range(4):
            next_h = (h+1) % 4
            rows = {u: [] for u in self.live[next_h]}
            for u, y in enumerate(self.cuts[next_h][:-1]):
                for d in range(10):
                    x = 101*d + y
                    i = bisect_right(self.cuts[h], x//10) - 1
                    mask = tuple(r for r in self.labels if (x+10**(h+1)*r)//101 % 10 == 7)
                    self.true[h, i].append((d, u, mask))
                    if d != 7 and u in rows:
                        rows[u].append((self.live[h].index(i), mask))
            self.legal.append(list(rows.values()))

    def initial(self, h):
        return h, (0,)*len(self.live[h]), ()

    def step(self, state, observed):
        key = state, observed
        if key in self.cache:
            return self.cache[key]
        h, costs, reached = state
        new = []
        ok = []
        for row in self.legal[h]:
            candidates = [(costs[i]+(mask != observed), i) for i, mask in row]
            best = min(value for value, _ in candidates)
            new.append(best)
            ok.append(any(value == best and (not reached or i in reached)
                          for value, i in candidates))
        gain = min(new)
        keep = tuple(i for i, cost in enumerate(new) if cost == gain and ok[i])
        result = ((h+1) % 4, tuple(v-gain for v in new), keep), gain, int(not keep)
        self.cache[key] = result
        return result

    def periodic_reports(self, word):
        den = 10**len(word)-1
        num = int(word)
        return [tuple(r for r in self.labels if 10**(j+1)*(101*num+r*den)//(101*den) % 10 == 7)
                for j in range(lcm(4, len(word)))]

    def periodic_count(self, word):
        reports = self.periodic_reports(word)
        state = self.initial(0)
        seen = {}
        count = 0
        while state not in seen:
            seen[state] = count
            for mask in reports:
                state, _, conflict = self.step(state, mask)
                count += conflict
        return count, count - seen[state]

    def run(self, word, verbose=False):
        reports = self.periodic_reports(word)
        seen = {}
        state = self.initial(0)
        n = count = 0
        while (n % (4*len(word)), state) not in seen:
            seen[n % (4*len(word)), state] = n, count
            mask = reports[n % len(reports)]
            state, gain, conflict = self.step(state, mask)
            count += conflict
            n += 1
            if verbose:
                print(n, mask, state, gain, conflict)
        start, previous = seen[n % (4*len(word)), state]
        return start, n-start, count-previous

    def graph(self):
        roots = [(self.initial(h), i) for h, i in self.true]
        queue = roots.copy()
        graph = {}
        for src in queue:
            if src in graph:
                continue
            state, i = src
            h, costs, keep = state
            # A new search interval keeps costs but resets the reached set.
            if keep:
                queue.append(((h, costs, ()), i))
            graph[src] = []
            for d, u, mask in self.true[h, i]:
                dest, _, conflict = self.step(state, mask)
                target = dest, u
                graph[src].append((target, d, conflict))
                queue.append(target)
        return roots, graph


def upper_bound(graph, roots, alphabet, charge):
    """All finite paths, starting either at a new interval or at a fresh origin."""
    index = {s: i for i, s in enumerate(graph)}
    edges = [(index[s], index[t], c-charge*(d == 7))
             for s, row in graph.items() for t, d, c in row if d in alphabet]
    score = [0]*len(graph)
    for depth in range(len(graph)):
        new = score.copy()
        for i, j, weight in edges:
            new[i] = max(new[i], score[j]+weight)
        if new == score:
            local = max(score[index[s]] for s in graph if not s[0][2])
            return local, max((score[index[s]] for s in roots), default=0), depth
        score = new
    raise AssertionError("positive cycle")


def full_graph(machine):
    return machine.graph()


def bound(graph, roots, k=1):
    try:
        local, initial, depth = upper_bound(graph, roots, range(10), k)
    except AssertionError:
        return None
    return depth, local, initial


def cyclic(graph, alphabet):
    try:
        upper_bound(graph, (), alphabet, 0)
    except AssertionError:
        return True
    return False


def raw_transitions(machine):
    return machine.true


def check_guard(machine, graph, roots):
    # The only extra label needing a guard digit for the all-interior statement.
    todo = roots.copy()
    seen = set()
    targets = set()
    for s in todo:
        if s in seen:
            continue
        seen.add(s)
        for t, digit, conflict in graph[s]:
            if digit not in INTERIOR:
                continue
            if conflict:
                h, i = t[0][0], t[1]
                targets.add((h, *machine.cuts[h][i:i+2]))
            else:
                todo.append(t)
    assert targets == {(2, 100, 101)}


def check_arbitrary_blocks(machine):
    # Both codewords start every possible continuation in the same phase-zero cell.
    assert machine.cuts[0][6:8] == [62, 71]
    assert 62*10000 < 6666*101 and 6767*101 < 71*10000
    costs = (1, 1, 1, 1, 1, 1, 0, 1, 1, 1)
    starts = [machine.initial(0), (0, costs, (6,)), (0, costs, ())]
    for word, expected in [("6666", [(), (), (), (100,)]),
                           ("6766", [(3,), (30, 71), (), (100,)])]:
        assert machine.periodic_reports(word) == expected
        for state in starts:
            flags = []
            for mask in expected:
                state, _, conflict = machine.step(state, mask)
                flags.append(conflict)
            assert flags == [0, 0, 0, int(word == "6766")]
            assert state == starts[1 if word == "6666" else 2]


def main():
    local_counts = Counter()
    two_counts = Counter()
    checked = 0
    for r in sorted(set(range(1, 101)) - set(ORIGINAL)):
        machine = Machine(r)
        roots, graph = machine.graph()
        factor = 2 if r in DOUBLE_BOUND else 1
        bound = upper_bound(graph, roots, range(10), factor)
        assert bound[:2] == (1, 0)
        if r == 3:
            check_arbitrary_blocks(machine)
            print("label 3 graph", len(graph), sum(map(len, graph.values())), bound)
        if r == 92:
            check_guard(machine, graph, roots)
        if r in WITNESSES:
            word = WITNESSES[r]
            assert set(map(int, word)) <= INTERIOR
            assert machine.periodic_count(word)[1] > 0
        else:
            local, initial, _ = upper_bound(graph, roots, INTERIOR, 0)
            local_counts[local, initial] += 1
            assert local <= 2 and (initial == 0 or r == 92)
        for d in sorted(INTERIOR):
            if r in TWO_DIGITS and d == 6:
                assert set(TWO_DIGITS[r]) == {"6", "7"}
                assert machine.periodic_count("667")[1] > 0
            else:
                local, initial, _ = upper_bound(graph, roots, {d, 7}, 0)
                two_counts[local, initial] += 1
                assert local <= 1 and (initial == 0 or r == 92)
        for pair in product("12345678", repeat=2):
            if "7" in pair:
                assert machine.periodic_count("".join(pair))[0] == 0
        checked += 1
    assert checked == 92
    print("all-interior negative cases", local_counts)
    print("two-digit negative cases, including singleton 7", two_counts)
    print("all", checked, "extensions checked")


if __name__ == "__main__":
    main()
