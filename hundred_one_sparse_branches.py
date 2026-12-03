"""Verify the specified ten translates by two exact four-digit graph counts."""

from collections import Counter, deque
from math import isqrt


B = 10_000
Q = 101
SHIFTS = (2, 7, 20, 31, 39, 46, 59, 66, 85, 94)
CLEAN = tuple("7" not in f"{n:04d}" for n in range(B))


def graph_by_masks():
    masks = [sum(1 << ((u + a) % Q) for a in SHIFTS) for u in range(Q)]
    edges = set()
    for e in range(B):
        allowed = sum(
            1 << v for v in range(Q) if CLEAN[(B * v + e) // Q]
        )
        for u, mask in enumerate(masks):
            if not (mask & ~allowed):
                edges.add((u, e, (u + e) % Q))
    return edges


def graph_by_carries():
    edges = set()
    for u in range(Q):
        residues = [(u + a) % Q for a in SHIFTS]
        for e in range(B):
            k, s = divmod(e, Q)
            if all(CLEAN[99 * v + k + (v + s >= Q)] for v in residues):
                edges.add((u, e, (u + s) % Q))
    return edges


def ranks(adjacency):
    indegrees = [0] * Q
    for successors in adjacency:
        for other in successors:
            indegrees[other] += 1
    queue = deque(v for v, degree in enumerate(indegrees) if not degree)
    rank = [0] * Q
    processed = 0
    while queue:
        u = queue.popleft()
        processed += 1
        for v in adjacency[u]:
            rank[v] = max(rank[v], rank[u] + 1)
            indegrees[v] -= 1
            if not indegrees[v]:
                queue.append(v)
    assert processed == Q
    counts = Counter(rank)
    return tuple(counts[i] for i in range(max(rank) + 1))


def check_graph():
    edges = graph_by_masks()
    assert edges == graph_by_carries()
    loops = sorted((u, e) for u, e, v in edges if u == v)
    assert loops == [(0, 0), (100, 9999)]
    other_edges = [(u, v) for u, _, v in edges if u != v]
    assert len(edges) == 224 and len(other_edges) == len(set(other_edges)) == 222
    forward, backward = ([[] for _ in range(Q)] for _ in range(2))
    for u, v in other_edges:
        forward[u].append(v)
        backward[v].append(u)
    from_sources, to_sinks = ranks(forward), ranks(backward)
    assert from_sources == (48, 2, 7, 18, 19, 7)
    assert to_sinks == (91, 1, 4, 3, 1, 1)
    incoming = {
        v: sorted((u, e) for u, e, w in edges if w == v) for v in (0, 50, 100)
    }
    assert incoming == {
        0: [(0, 0), (50, 5000)], 50: [], 100: [(50, 4999), (100, 9999)]
    }
    print(f"examined {Q * B} pairs; {len(edges)} clean; loops {loops}")
    print(f"{len(other_edges)} nonloops; layers {from_sources}; reverse {to_sinks}")
    print(f"incoming (state, input) at 0, 50, 100: {incoming}")
    return edges


def check_square_root(edges, blocks=64):
    counts = []
    scales = [B**n for n in range(blocks + 1)]
    floors = [isqrt(2 * (Q * scale) ** 2) for scale in scales]
    double_floors = [isqrt(2 * (2 * Q * scale) ** 2) for scale in scales]
    for r in range(1, Q):
        hits = 0
        changes = 0
        for n in range(blocks):
            scale, next_scale = scales[n : n + 2]
            floor, next_floor = floors[n : n + 2]
            u = (floor - r * scale) % Q
            v = (next_floor - r * next_scale) % Q
            e = next_floor - B * floor
            assert v == (u + e) % Q
            clean = (u, e, v) in edges
            actual = [
                (next_floor + (a - r) * next_scale) // Q
                - B * ((floor + (a - r) * scale) // Q)
                for a in SHIFTS
            ]
            predicted = [(B * ((u + a) % Q) + e) // Q for a in SHIFTS]
            assert actual == predicted and clean == all(CLEAN[d] for d in actual)
            hits += not clean
            nearest = (double_floors[n] - 2 * r * scale + Q) // (2 * Q)
            next_nearest = (double_floors[n + 1] - 2 * r * next_scale + Q) // (2 * Q)
            changes += next_nearest != B * nearest
            assert changes <= 6 * hits + 5
        counts.append(hits)
    print(f"exact sqrt(2) cross-check: {blocks} blocks x 100 families x 10 translates")
    print(f"hit-block range {min(counts)}..{max(counts)}; r=2: {counts[1]}")


if __name__ == "__main__":
    check_square_root(check_graph())
