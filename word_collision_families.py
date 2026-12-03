"""Measure mixed word-sum collisions and their simultaneous shifts in sqrt(2)."""

import argparse
from collections import Counter, defaultdict
from decimal import Decimal, Inexact, ROUND_FLOOR, localcontext
from itertools import combinations
from math import comb


def certified_digits(length):
    with localcontext() as ctx:
        ctx.prec = length + 25
        ctx.Emax = max(ctx.Emax, 2 * length + 10)
        scale = Decimal(1).scaleb(length)
        prefix = (Decimal(2).sqrt() * scale).to_integral_value(rounding=ROUND_FLOOR)
        ctx.prec = 2 * length + 10
        ctx.traps[Inexact] = True
        if not prefix**2 <= 2 * scale**2 < (prefix + 1)**2:
            raise ArithmeticError("sqrt(2) prefix failed its exact square bounds")
        return format(prefix, "f")[1:]


def find_collisions(digits, width, starts):
    mod = 10**width
    m = width - len(str(40 * width - 1))
    first = {}
    repetitions = {}
    for index in range(starts):
        word = int(digits[index:index + width])
        previous = first.setdefault(word, index)
        if previous != index:
            repetitions.setdefault(word, [previous]).append(index)
    labels = [int(digits[i:i + width]) for i in range(m)]
    if len(set(labels)) != m:
        raise ValueError("prefix labels must be distinct for this position count")
    groups = defaultdict(int)
    far = set()
    for i, j in combinations(range(m), 2):
        offset = (labels[i] - labels[j]) % mod
        bits = (1 << i) | (1 << j)
        for left, first_left in first.items():
            right = left + offset
            if right >= mod:
                right -= mod
            first_right = first.get(right)
            if first_right is None:
                continue
            groups[(labels[i] + left) % mod] |= bits
            if left == labels[j]:
                continue  # The two word values just exchange places.
            for I in repetitions.get(left, (first_left,)):
                for J in repetitions.get(right, (first_right,)):
                    if min(I, J) >= m:
                        far.add((i, j, I, J))
    multiplicities = Counter(bin(mask).count("1") for mask in groups.values())
    excess = sum((r-1)*count for r, count in multiplicities.items()) - comb(m, 2)
    return len(first), m, excess, multiplicities, far


def shape(row):
    i, j, I, J = row
    return (j-i, I-i, J-i)


def shift(row, by):
    return tuple(i+by for i in row)


def summarize(far):
    runs = Counter()
    for row in far:
        if shift(row, -1) in far:
            continue
        length = 1
        while shift(row, length) in far:
            length += 1
        runs[length] += 1
    return len({shape(row) for row in far}), sorted(runs.items())


def components(rows_by_width):
    """Connect observed one-digit extensions, suffixes and simultaneous shifts."""
    unseen = {(n, row) for n, rows in rows_by_width.items() for row in rows}
    histogram = Counter()
    largest = []
    while unseen:
        stack = [unseen.pop()]
        component = []
        while stack:
            n, row = stack.pop()
            component.append((n, row))
            left, right = shift(row, -1), shift(row, 1)
            for other in ((n, left), (n, right), (n-1, row), (n-1, right),
                          (n+1, row), (n+1, left)):
                if other in unseen:
                    unseen.remove(other)
                    stack.append(other)
        histogram[len(component)] += 1
        if len(component) >= len(largest):
            component.sort()
            if len(component) > len(largest) or component < largest:
                largest = component
    return sorted(histogram.items()), largest


def report(digits, starts, widths, examples):
    print("starts", starts)
    previous = None
    previous_width = None
    previous_m = None
    rows_by_width = {}
    union = set()
    for n in widths:
        words, m, excess, multiplicities, far = find_collisions(digits, n, starts)
        shapes, runs = summarize(far)
        print(f"n={n} m={m} words={words} extra={excess} r>=3="
              f"{sum(v for r,v in multiplicities.items() if r>=3)} "
              f"far={len(far)} shapes={shapes} runs={runs}")
        if previous_width == n-1:
            # At a common index both widths use the same sample of decimal digits.
            comparable = {row for row in previous if min(row[2:]) >= m}
            preserved = comparable & far
            common_shapes = {shape(row) for row in previous} & {shape(row) for row in far}
            projectable = {shift(row, 1) for row in far
                           if row[1]+1 < previous_m and max(row[2:])+1 < starts}
            projected = projectable & previous
            suffix_sums = {(int(digits[i:i+n-1]) + int(digits[I:I+n-1])) % (10**(n-1))
                           for i, j, I, J in projected}
            print(f"  right_extension={len(preserved)}/{len(comparable)} "
                  f"common_shapes={len(common_shapes)} "
                  f"suffix_observed={len(projected)}/{len(projectable)} "
                  f"distinct_suffix_sums={len(suffix_sums)}")
        if examples:
            for row in sorted(far)[:examples]:
                i, j, I, J = row
                total = (int(digits[i:i+n]) + int(digits[I:I+n])) % (10**n)
                print(f"  ({i},{I})=({j},{J}) sum={total:0{n}d}")
        union.update(map(shape, far))
        rows_by_width[n] = far
        previous, previous_width, previous_m = far, n, m
    print("distinct_shapes_across_widths", len(union))
    histogram, largest = components(rows_by_width)
    print("component_sizes", histogram)
    print("largest_component", largest)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--starts", type=int, nargs="+", default=[50_000, 300_000])
    parser.add_argument("--widths", type=int, nargs="+", default=list(range(9, 15)))
    parser.add_argument("--examples", type=int, default=0)
    args = parser.parse_args()
    widths = sorted(set(args.widths))
    if min(widths) < 5 or min(args.starts) < max(widths) or args.examples < 0:
        parser.error("use widths >= 5, starts >= maximum width and examples >= 0")
    digits = certified_digits(max(args.starts) + max(widths))
    for starts in args.starts:
        report(digits, starts, widths, args.examples)
