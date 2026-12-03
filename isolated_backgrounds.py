"""Finite graph certificates for isolated sevens in each constant background.

The first seven has phase 0. For phase h multiply the list by 10**(-h)
modulo 101, retaining separate reports for separate lists.
"""
from extra_observer_conflicts import Machine, bound

# background -> (labels, left guard, right guard)
INTERIOR = {
    1: ((9, 24, 35, 97), 2, 2),
    2: ((15, 18, 38, 55, 89), 1, 4),
    3: ((11, 20, 42, 98, 100), 2, 3),
    4: ((18, 28, 33, 96), 2, 2),
    5: ((8, 65, 67, 76, 81, 98), 1, 4),
    6: ((9, 20, 31, 39), 3, 3),
    8: ((11, 19, 32), 4, 7),
}

# background -> (labels, second seven's phases)
ENDS = {
    0: [((3, 18, 30, 44), {0}), ((1, 2, 28, 79), {1}),
        ((5, 18, 23, 74, 81), {2}), ((8, 30, 31, 75, 98), {3})],
    9: [((12, 29, 31, 68, 77, 99), {0}), ((13, 20, 27, 38, 82, 94), {1}),
        ((1, 9, 28, 70, 73, 94, 99), {2, 3})],
}


def certified_graph(labels):
    roots, graph = Machine(labels).graph()
    depth, local, fresh = bound(graph, roots)
    assert local <= 1 and fresh == 0
    print(labels, len(graph), depth, local, fresh)
    return graph


def starts(graph, phase):
    return frozenset(x for x in graph if x[0][0] == phase and not x[0][2])


def survivors(graph, states, digits):
    for digit in digits:
        states = frozenset(t for s in states for t, d, k in graph[s]
                           if d == digit and not k)
    return states


def check():
    for d, (labels, left, right) in INTERIOR.items():
        graph = certified_graph(labels)
        word = [d]*left + [7] + [d]*right
        assert not survivors(graph, starts(graph, -left % 4), word)
    for d, choices in ENDS.items():
        assert set.union(*(phases for _, phases in choices)) == set(range(4))
        for labels, phases in choices:
            graph = certified_graph(labels)
            states = survivors(graph, starts(graph, 0), [d]*4 + [7] + [d]*8)
            phase = 1
            seen = set()
            while (phase, states) not in seen:
                seen.add((phase, states))
                if phase in phases:
                    assert not survivors(graph, states, [7] + [d]*6)
                states = survivors(graph, states, [d])
                phase = (phase+1) % 4



# The second certificate permits a different background in every gap.
VARIABLE = [
    (1, 9, 28, 70, 73, 94, 99),
    (3, 5, 11, 23, 50, 69, 70, 78, 95),
    (2, 10, 23, 34, 35, 45, 78, 99, 100),
    (6, 15, 20, 22, 34, 67, 68, 78, 95),
    (21, 70, 82, 93, 98),
    (11, 20, 42, 98, 100),
    (7, 9, 22, 31, 51, 58, 64, 79, 94),
    (8, 65, 67, 76, 81, 98),
    (12, 29, 31, 68, 77, 99),
    (9, 29, 37, 45, 66, 80, 86, 89, 95),
    (19, 29, 44, 65, 67, 68, 95),
    (2, 16, 18, 26, 29, 73, 79, 85, 91),
    (10, 24, 25, 34, 36, 44, 50, 72, 74),
    (5, 18, 23, 74, 81),
    (6, 14, 24, 49, 51, 60, 91),
    (11, 19, 32),
    (1, 23, 28, 31, 34, 47, 50),
    (20, 26, 30, 56, 85, 91, 93),
    (8, 28, 29, 38, 46, 86, 90, 92),
    (4, 20, 21, 26, 32, 35, 37, 49, 63),
    (10, 11, 16, 26, 36, 52, 82, 85, 86),
    (10, 13, 17, 22, 33, 34, 35, 41, 68),
    (10, 18, 28, 29, 38, 44, 65, 91, 92),
]

def check_variable():
    digits = set(range(10)) - {7}
    singles = {(a, b) for a in digits for b in digits - {0, 9}}
    pairs = {(a, d, phase, b) for a in digits for d in (0, 9)
             for phase in range(4) for b in (0, 9)}
    assert (len(singles), len(pairs)) == (63, 144)
    for labels in VARIABLE:
        graph = certified_graph(labels)
        for a in digits:
            after = survivors(graph, starts(graph, 0), [a]*8 + [7])
            for b in digits - {0, 9}:
                if not survivors(graph, after, [b]*10):
                    singles.discard((a, b))
            for d in (0, 9):
                states = survivors(graph, after, [d]*8)
                phase = 1
                seen = set()
                covered = {item for item in pairs if item[:2] == (a, d)}
                while (phase, states) not in seen:
                    seen.add((phase, states))
                    for b in (0, 9):
                        if survivors(graph, states, [7] + [b]*10):
                            covered.discard((a, d, phase, b))
                    states = survivors(graph, states, [d])
                    phase = (phase+1) % 4
                pairs.difference_update(covered)
    assert not singles and not pairs
    print("All 63 single and 144 double configurations covered")


if __name__ == '__main__':
    check()
    check_variable()
