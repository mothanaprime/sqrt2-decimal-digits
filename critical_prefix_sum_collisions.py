"""Exhaust the interval [1,11] for the short-difference and heavy-center bounds."""

from collections import Counter
from itertools import combinations
from math import comb


def check_vertex_trimming(points, multiplicities, excess, span):
    neighbors = {x: {y for y in points if multiplicities[x + y] >= 2} for x in points}
    assert sum(map(len, neighbors.values())) <= 4 * excess
    thresholds = 0
    for cutoff in range(max(map(len, neighbors.values())) + 1):
        remaining = {x for x in points if len(neighbors[x]) <= cutoff}
        assert (len(points) - len(remaining)) * (cutoff + 1) <= 4 * excess
        degrees = {x: len(neighbors[x] & remaining) for x in remaining}
        walks = sum(degrees[v] * degrees[w]
                    for v in remaining for w in neighbors[v] & remaining)
        assert walks <= 4 * excess * cutoff**2
        forced_walks = 0
        rect_preimages = Counter()
        for step in range(1, span + 1):
            starts = sorted(x for x in remaining if x + step in remaining)
            count = len(starts)
            assert count <= cutoff + 1
            for left in combinations(starts, 2):
                other_starts = [z for z in starts if z not in left]
                for k in (2, 3):
                    for zs in combinations(other_starts, k):
                        right = tuple(z + step for z in zs)
                        assert all(w in neighbors[a] for a in left for w in right)
                        rect_preimages[left, right] += 1
            for x in starts:
                assert all(y + step in neighbors[x] for y in starts if y != x)
                others = [y for y in starts if y != x]
                for y in others:
                    for z in others:
                        if y == z:
                            continue
                        assert z in neighbors[y + step] and x + step in neighbors[z]
                        forced_walks += 1
        for (left, _), count in rect_preimages.items():
            gap = left[1] - left[0]
            assert count <= sum(a + gap in remaining for a in remaining) <= cutoff + 1
        assert forced_walks <= walks
        thresholds += 1
    return thresholds


def check_set(points, span):
    multiplicities = [0] * (2 * span + 1)
    differences = [0] * (span + 1)
    cores = {}
    for i, x in enumerate(points):
        for y in points[i:]:
            center = x + y
            multiplicities[center] += 1
            cores.setdefault(center, set()).update((x, y))
            if x < y:
                differences[y - x] += 1

    excess = sum(max(0, r - 1) for r in multiplicities)
    peak = max(differences)
    assert comb(peak, 2) <= excess
    point_set = set(points)
    largest_left = {s: max(min(z, s-z) for z in core) for s, core in cores.items()}
    for step in range(1, span + 1):
        starts = [x for x in points if x + step in point_set]
        images = set()
        per_center = Counter()
        for x, y in combinations(starts, 2):
            center = x + y + step
            assert x < min(x + step, y) <= largest_left[center]
            assert (center, x) not in images
            images.add((center, x))
            per_center[center] += 1
        assert len(images) == comb(differences[step], 2)
        assert all(value <= multiplicities[s] - 1 for s, value in per_center.items())
    core_pairs = {s: list(combinations(sorted(core), 2)) for s, core in cores.items()}
    cases = 0
    for width in range(1, span + 1):
        short = sum(differences[1:width + 1])
        repeats = sum(m * (m - 1) for m in differences[1:width + 1])
        rows = {s: sum(y - x <= width and x + y != s for x, y in pairs)
                for s, pairs in core_pairs.items()}
        assert sum(rows.values()) == repeats
        for cutoff in range(1, max(multiplicities) + 1):
            heavy = [s for s in cores if multiplicities[s] > cutoff]
            light_count = sum(rows[s] for s in rows if multiplicities[s] <= cutoff)
            assert light_count <= 2 * cutoff * excess
            assert len(heavy) * cutoff <= excess
            overlap_charge = sum(
                comb(len(cores[s] & cores[t]), 2) for s, t in combinations(heavy, 2)
            )
            assert repeats - light_count <= short + overlap_charge
            assert overlap_charge <= comb(len(heavy), 2) * comb(peak, 2)
            assert 4 * cutoff**2 * (repeats - short - 2 * cutoff * excess) <= excess**2 * peak**2
            cases += 1
    return cases, check_vertex_trimming(points, multiplicities, excess, span)


def main():
    span = 11
    cases = 0
    vertex_thresholds = 0
    for mask in range(1, 2**span):
        points = [j + 1 for j in range(span) if mask & (1 << j)]
        window_count, threshold_count = check_set(points, span)
        cases += window_count
        vertex_thresholds += threshold_count
    assert cases == 52206
    print(f"Verified {2**span - 1} nonempty subsets, {cases} window/row-threshold cases, "
          f"and {vertex_thresholds} vertex-trimming thresholds.")


if __name__ == "__main__":
    main()
