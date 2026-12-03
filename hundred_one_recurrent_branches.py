"""Exact four-digit division graph for the 101 translates and digit 7.

Run with python3 hundred_one_recurrent_branches.py (standard library only).
A mask stores which of the 101 rows have hit 7, in current remainder coordinates.
"""

from collections import Counter, deque
from functools import lru_cache
from itertools import combinations

MODULUS = 101
BASE = 10000
FULL = (1 << MODULUS) - 1
try:
    size = int.bit_count
except AttributeError:  # Python 3.9
    def size(mask):
        return bin(mask).count("1")


def rotate(mask, offset):
    offset %= MODULUS
    return ((mask << offset) & FULL) | (mask >> (MODULUS - offset))


def block_masks():
    has_seven = ["7" in str(n) for n in range(BASE)]
    return [sum(1 << r for r in range(MODULUS)
                if has_seven[(BASE*r + word) // MODULUS]) for word in range(BASE)]


def graph_at_most(masks, budget):
    words = [(word, hits) for word, hits in enumerate(masks) if size(hits) <= budget]
    graph = {0: []}
    pending = deque([0])
    while pending:
        state = pending.popleft()
        edges = graph[state]
        for word, hits in words:
            covered = state | hits
            if size(covered) > budget:
                continue
            dest = rotate(covered, word)
            edges.append((word, dest))
            if dest not in graph:
                graph[dest] = []
                pending.append(dest)
    return graph


def path_bounds(graph):
    indegree = Counter({state: 0 for state in graph})
    loops = []
    for state, edges in graph.items():
        loop_words = []
        for word, dest in edges:
            if dest == state:
                loop_words.append(word)
            else:
                indegree[dest] += 1
        assert len(loop_words) <= 1
        loops.extend(loop_words)

    # Remove the self-loops and certify acyclicity by topological sorting.
    pending = deque(state for state in graph if indegree[state] == 0)
    order = []
    while pending:
        state = pending.popleft()
        order.append(state)
        for _, dest in graph[state]:
            if dest != state:
                indegree[dest] -= 1
                if indegree[dest] == 0:
                    pending.append(dest)
    assert len(order) == len(graph)
    nonloops = {}
    for state in reversed(order):
        nonloops[state] = max((1 + nonloops[dest] for _, dest in graph[state]
                               if dest != state), default=0)

    @lru_cache(None)
    def changes(state, previous):
        longest = 0
        for word, dest in graph[state]:
            # Repeating the same self-loop leaves both DP coordinates fixed.
            if dest == state and previous == word:
                continue
            change = int(previous is not None and word != previous)
            longest = max(longest, change + changes(dest, word))
        return longest

    return loops, nonloops[0], changes(0, None)


def coverage(masks, words):
    state = 0
    for word in words:
        state = rotate(state | masks[word], word)
    return size(state)


def main():
    masks = block_masks()
    graph = graph_at_most(masks, 31)
    four = Counter(map(size, masks))
    # Any omitted eight-digit path already cost more than 31 rows.
    eight = Counter(size(end) for _, middle in graph[0] for _, end in graph[middle])
    assert (min(four), four[min(four)]) == (23, 9)
    assert (min(eight), eight[min(eight)]) == (27, 71)
    assert coverage(masks, (4545, 4545)) == 27
    loops, nonloops, changes = path_bounds(graph)
    edges = sum(map(len, graph.values()))
    assert (len(graph), edges, len(loops), nonloops, changes) == (2700, 3213, 21, 3, 2)
    assert coverage(masks, (4454, 5454, 5448)) == 31
    assert coverage(masks, (4444, 4545)) == 32

    words = sorted(set(loops))
    assert len(words) == 20 and all(word % 101 == 0 for word in words)
    union_min = min(size(masks[u] | rotate(masks[v], a))
                    for u, v in combinations(words, 2) for a in range(MODULUS))
    assert union_min == 32
    print("4 digits: minimum 23 rows (9 words). 8 digits: minimum 27 rows (71 words).")
    print(f"Budget 31: {len(graph)} states, {edges} labelled edges, {len(loops)} self-loops.")
    print(f"Longest path after removing loops: {nonloops}. Most block changes: {changes}.")
    print("Self-loop words:", " ".join(f"{word:04d}" for word in words))
    print(f"Minimum union for distinct self-loop words under all rotations: {union_min}.")
    print("Repeated 4545 covers 27 rows. The pair 4444 and 4545 covers 32.")


if __name__ == "__main__":
    main()
