"""Check decimal-block forcing for the first M positive multiples of an irrational.

Run e.g. python3 block_graph.py 77 492 493
All interval endpoints are exact rationals. Endpoints themselves are irrelevant
because a decimal shift of an irrational never equals a rational endpoint.
"""
import argparse
from bisect import bisect_left, bisect_right
from collections import Counter
from fractions import Fraction


def safe_intervals(block, limit):
    scale = 10 ** len(block)
    value = int(block)
    forbidden = sorted(
        (Fraction(scale * j + value, scale * m),
         Fraction(scale * j + value + 1, scale * m))
        for m in range(1, limit + 1)
        for j in range(m)
    )
    gaps = []
    end = Fraction(0)
    for left, right in forbidden:
        if end < left:
            gaps.append((end, left))
        end = max(end, right)
    if end < 1:
        gaps.append((end, Fraction(1)))

    # Each piece has one leading digit and one affine branch of T(x) = {10x}.
    tenths = [Fraction(d, 10) for d in range(1, 10)]
    pieces = []
    for left, right in gaps:
        cuts = [left] + [d for d in tenths if left < d < right] + [right]
        pieces.extend(zip(cuts, cuts[1:]))
    return pieces


def exact_pieces(block, limit):
    """Subdivide safe gaps along the forward orbits of active rational endpoints."""
    scale, value = 10 ** len(block), int(block)
    pieces = [(Fraction(i, 10), Fraction(i + 1, 10)) for i in range(10)]
    for m in range(1, limit + 1):
        remaining = []
        for left, right in pieces:
            start = left
            for j in range(int(m * left), min(m - 1, int(m * right)) + 1):
                a = Fraction(j * scale + value, m * scale)
                if right <= a:
                    break
                b = Fraction(j * scale + value + 1, m * scale)
                if start < b:
                    if start < a:
                        remaining.append((start, a))
                    start = b
            if start < right:
                remaining.append((start, right))
        pieces = remaining

    starts = [a for a, b in pieces]
    cuts = {x for piece in pieces for x in piece}
    todo = list(cuts)
    while todo:
        y = (10 * todo.pop()) % 1
        i = bisect_right(starts, y) - 1
        if y not in cuts and i >= 0 and y < pieces[i][1]:
            cuts.add(y)
            todo.append(y)
    cuts = sorted(cuts)
    refined = []
    for a, b in pieces:
        i, j = bisect_left(cuts, a), bisect_left(cuts, b)
        refined.extend(zip(cuts[i:j], cuts[i + 1:j + 1]))
    return refined


def transition_graph(pieces):
    starts = [a for a, b in pieces]
    ends = [b for a, b in pieces]
    graph = {}
    for i, (a, b) in enumerate(pieces):
        digit = int(10 * a)
        lo, hi = 10 * a - digit, 10 * b - digit
        graph[i] = set(range(bisect_right(ends, lo), bisect_left(starts, hi)))
    return graph


def recurrent_core(graph):
    live = set(graph)
    while True:
        with_successor = {i for i in live if graph[i] & live}
        with_predecessor = {j for i in live for j in graph[i]}
        keep = with_successor & with_predecessor
        if keep == live:
            return {i: graph[i] & live for i in sorted(live)}
        live = keep


def reachable(graph, start):
    seen = {start}
    todo = [start]
    while todo:
        new = graph[todo.pop()] - seen
        seen.update(new)
        todo.extend(new)
    return seen


def strongly_connected_components(graph):
    reverse = {i: set() for i in graph}
    for i, successors in graph.items():
        for j in successors:
            reverse[j].add(i)
    remaining = set(graph)
    while remaining:
        start = min(remaining)
        component = reachable(graph, start) & reachable(reverse, start)
        remaining -= component
        yield component


def classify(block, limit, exact):
    pieces = exact_pieces(block, limit) if exact else safe_intervals(block, limit)
    core = recurrent_core(transition_graph(pieces))
    cycles = Counter()
    branching = []
    for component in strongly_connected_components(core):
        representative = min(component)
        if any(len(core[i] & component) > 1 for i in component):
            branching.append(component)
        elif len(component) > 1 or representative in core[representative]:
            cycles[len(component)] += 1
    return pieces, core, cycles, branching


def threshold(block):
    # Bugeaud, Theorem 8.11, for a fixed decimal word of length len(block).
    lo, hi = 0, 11 * 10 ** len(block) - 1
    while hi - lo > 1:
        mid = (lo + hi) // 2
        branching = classify(block, mid, exact=True)[3]
        if branching:
            lo = mid
        else:
            hi = mid
    return hi


def report(block, limit, exact=False):
    pieces, core, cycles, branching = classify(block, limit, exact)
    print(f"block={block} limit={limit} intervals={len(pieces)} core={len(core)}")
    print(f"simple cyclic components by length: {dict(sorted(cycles.items()))}")
    print(f"branching component sizes: {sorted(map(len, branching))}")
    if branching:
        for component in branching:
            if len(component) <= 20:
                for i in sorted(component):
                    a, b = pieces[i]
                    print(f"  {i}: digit={int(10*a)}  ({a}, {b}) -> {sorted(core[i] & component)}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("block", help="decimal word, including any leading zeros")
    parser.add_argument("limits", type=int, nargs="*", help="maximum multipliers to check")
    parser.add_argument("--exact", action="store_true", help="refine the partition so branching also proves failure")
    parser.add_argument("--threshold", action="store_true", help="compute the least forcing multiplier bound")
    args = parser.parse_intermixed_args()
    if not args.block.isascii() or not args.block.isdigit() or any(limit < 0 for limit in args.limits):
        parser.error("supply a nonempty decimal word and nonnegative limits")
    if args.threshold:
        print(f"block={args.block} threshold={threshold(args.block)}")
    elif not args.limits:
        parser.error("give one or more limits, or use --threshold")
    for limit in args.limits:
        report(args.block, limit, args.exact)
