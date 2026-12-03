"""Exact maxima for single quadratic images covering positions of 7 in sqrt(2).

Positions are 1-based decimal places. All integer inputs and all genuinely
quadratic polynomials integer-valued on Z are included.

Run "python3 quadratic_digit_seven_cover.py" for both certified prefixes.
For N=1000 the 104 target positions have maxima 9, 9, 14, 11 for upward
squares, downward squares, upward quadratics, and downward quadratics.
For N=5000 the 484 positions give 16, 15, 22, 21 in the same order.
The final summary counts disjoint pairs of 7s separated solely by 9s.
Jointly choosing the quadratic and a matching among the remaining 7s gives
maximal scores 20 and 59, and at least 84 and 425 bare readback failures.
For covered targets C inside the full target set S, the score is |C|
plus the matching size on S minus C. The true missed set contains S minus C.
Adding any missed vertex increases its size by one and its matching size by
at most one, so |S| minus the score lower-bounds failures when the terminal
digit guards the last run. Without that guard the script deducts one.

The polynomial's value at 0 and its first two forward differences at 0
are integers, giving the binomial-basis coefficients c, b, a below.
Vertical reflection changes the sign of a and reflects the target set.
With a positive, translate the input so an integer minimum occurs at 0.
The two first steps away from that point are nonnegative and sum to a.
Reflection of the input interchanges them. This leaves finitely many
branch shapes for any proposed record, as bounded in quadratic_cover.
"""

import argparse
from collections import Counter
from dataclasses import dataclass
from math import isqrt


def read_sevens(length):
    scale = 10**length
    square = 2 * scale**2
    prefix = isqrt(square)
    assert prefix**2 < square < (prefix + 1)**2
    fraction = prefix - scale
    blocks = []
    for end in range(length, 0, -1000):
        width = min(1000, end)
        fraction, block = divmod(fraction, 10**width)
        blocks.append(str(block).zfill(width))
    digits = "".join(reversed(blocks))
    return digits, [i for i, digit in enumerate(digits, 1) if digit == "7"]


def seven_positions(length):
    return read_sevens(length)[1]


def seven_pair_edges(digits, positions):
    return [
        (left, right) for left, right in zip(positions, positions[1:])
        if all(digit == "9" for digit in digits[left:right - 1])
    ]


def matching_size(edges, excluded=frozenset()):
    """Maximum matching on the paths remaining after deleting excluded vertices."""
    matching = 0
    last_matched = 0
    for left, right in edges:
        # A maximum matching can take the leftmost available edge,
        # exchanging the next edge if necessary.
        if left > last_matched and left not in excluded and right not in excluded:
            matching += 1
            last_matched = right
    return matching


def paired_sevens(digits, positions):
    edges = seven_pair_edges(digits, positions)
    return len(edges), matching_size(edges)


@dataclass(frozen=True)
class Quadratic:
    """The map t -> a*binom(t,2) + b*t + c, with a != 0."""

    a: int
    b: int
    c: int

    def contains(self, position):
        linear = 2 * self.b - self.a
        discriminant = linear**2 + 8 * self.a * (position - self.c)
        if discriminant < 0:
            return False
        root = isqrt(discriminant)
        return root**2 == discriminant and any(
            (numerator - linear) % (2 * self.a) == 0 for numerator in (root, -root)
        )

    def reflected(self, length):
        return Quadratic(-self.a, -self.b, length + 1 - self.c)


def translate_counts(points, offsets, min_center=None):
    """Count distinct target values, with each offset supplied exactly once."""
    counts = Counter()
    for offset in offsets:
        counts.update(
            y - offset for y in points if min_center is None or y - offset >= min_center
        )
    return counts


def square_cover(points):
    if not points:
        return 0, Quadratic(2, 1, 0)
    width = points[-1] - points[0]
    counts = translate_counts(points, (k**2 for k in range(isqrt(width) + 1)))
    center, count = counts.most_common(1)[0]
    if len(points) >= 2:
        # With h hits and largest input magnitude k, their span is at least
        # k^2-(k-h+1)^2. Search every image reaching the provisional maximum.
        h = max(2, count)
        last = (width + (h - 1)**2) // (2 * (h - 1))
        counts = translate_counts(points, (k**2 for k in range(last + 1)))
        other, other_count = counts.most_common(1)[0]
        if other_count >= count:
            center, count = other, other_count
    return count, Quadratic(2, 1, center)


def curvature_limit(width, hits):
    # Any three hits at i<j<k give a <= 2*width/((j-i)*(k-j)) by
    # differencing secant slopes. At least ceil(hits/2) distinct values
    # hit one branch. Its consecutive gaps increase by a.
    gaps = (hits + 1) // 2 - 1
    return 2 * width // max(1, gaps * (gaps - 1))


def shape_counts(points, a, b, hits):
    # With at least three hits, one branch has at least gaps+1. If its
    # first hit has index k, the span is >= a*k*gaps. The two branch
    # slopes are b and a-b, so the first offset is <= a*k*(k+1)/2.
    gaps = (hits + 1) // 2 - 1
    first = (points[-1] - points[0]) // (a * gaps)
    min_center = points[0] - a * first * (first + 1) // 2
    limit = points[-1] - min_center
    offsets = set()
    for slope in (b, a - b):
        k = 0
        while (offset := a * k * (k - 1) // 2 + slope * k) <= limit:
            offsets.add(offset)
            k += 1
    return translate_counts(points, sorted(offsets), min_center)


def quadratic_cover(points, square_result):
    """Normalize by changing the input origin and, if needed, its sign."""
    best, witness = square_result
    if len(points) <= 2:
        if len(points) == 2:
            witness = Quadratic(1, points[1] - points[0], points[0])
        return len(points), witness
    low, high = points[0], points[-1]
    middle = points[1]
    seed = Quadratic(high + middle - 2 * low, low - middle, middle)
    seed_count = sum(seed.contains(y) for y in points)
    if seed_count > best:
        best, witness = seed_count, seed
    width = high - low
    for a in range(1, curvature_limit(width, best + 1) + 1):
        if a > curvature_limit(width, best + 1):
            break
        # At its integer minimum c, choose orientation so the shorter first
        # step is b in [0,a/2]. Both branches have offsets
        # a*binom(k,2) + slope*k, k>=0, with slopes b and a-b.
        for b in range(a // 2 + 1):
            center, count = shape_counts(points, a, b, best + 1).most_common(1)[0]
            if count > best:
                best, witness = count, Quadratic(a, b, center)
    return best, witness


@dataclass(frozen=True)
class JointRecord:
    model: Quadratic
    hits: int
    remaining_matching: int

    @property
    def score(self):
        return self.hits + self.remaining_matching


def joint_record(model, targets, edges):
    covered = {y for y in targets if model.contains(y)}
    return JointRecord(model, len(covered), matching_size(edges, covered))


def joint_cover(targets, length, edges, witnesses):
    best = max((joint_record(f, targets, edges) for f in witnesses), key=lambda r: r.score)
    # A curve hitting k targets scores at most k+nu. Hence a better curve
    # must hit at least best.score-nu+1. If this is below 3, any one or
    # two target values extend to a set of three attained by one quadratic
    # (interpolate the three values in nonmonotone order at 0,1,2).
    # Adding covered vertices never decreases the score, since deleting one
    # vertex from a graph reduces its maximum matching by at most one.
    threshold = max(3, best.score - matching_size(edges) + 1)
    histogram = Counter()
    if len(targets) < threshold:
        return best, threshold, histogram
    width = targets[-1] - targets[0]
    for sign in (1, -1):
        points = targets if sign == 1 else [length + 1 - y for y in reversed(targets)]
        for a in range(1, curvature_limit(width, threshold) + 1):
            for b in range(a // 2 + 1):
                for c, count in shape_counts(points, a, b, threshold).items():
                    if count >= threshold:
                        model = Quadratic(a, b, c)
                        if sign == -1:
                            model = model.reflected(length)
                        record = joint_record(model, targets, edges)
                        assert record.hits == count
                        histogram[count] += 1
                        if record.score > best.score:
                            best = record
    return best, threshold, histogram


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lengths", type=int, nargs="*", default=[1000, 5000])
    args = parser.parse_args()
    for length in args.lengths:
        if length < 1:
            parser.error("prefix lengths must be positive")
        digits, actual = read_sevens(length)
        print(f"N={length} seven_positions={len(actual)}", flush=True)
        max_quadratic = 0
        witnesses = []
        for sign in (1, -1):
            points = actual if sign == 1 else [length + 1 - y for y in reversed(actual)]
            square = square_cover(points)
            quadratic = quadratic_cover(points, square)
            max_quadratic = max(max_quadratic, quadratic[0])
            for kind, (count, model) in (("square", square), ("quadratic", quadratic)):
                if sign == -1:
                    model = model.reflected(length)
                hits = [y for y in actual if model.contains(y)]
                assert len(hits) == count
                print(f"  {kind:9} sign={sign:+d} max={count} {model} hits={hits}", flush=True)
                witnesses.append(model)
        edges = seven_pair_edges(digits, actual)
        matching = matching_size(edges)
        # A final unchecked charge is possible only if changing the last
        # successful block by +1 or -1 can alter a 7. Its last true digit
        # must then be 7, or a trailing 0/9 involved in the carry.
        terminal_guard = digits[-1] not in "079"
        missed = len(actual) - max_quadratic
        wide_failures = max(0, missed - int(not terminal_guard))
        print(f"  seven-pair edges={len(edges)} maximum_matching={matching}"
              f" last_digit={digits[-1]} terminal_guard={terminal_guard}")
        print(f"  any single quadratic: missed_sevens>={missed}"
              f" bare_failures>={max(0, wide_failures - matching)}"
              f" strengthened_failures>={wide_failures}", flush=True)
        joint, threshold, histogram = joint_cover(actual, length, edges, witnesses)
        joint_failures = max(0, len(actual) - joint.score - int(not terminal_guard))
        print(f"  joint: max_score={joint.score} curve_hits={joint.hits}"
              f" remaining_matching={joint.remaining_matching} {joint.model}"
              f" bare_failures>={joint_failures}")
        print(f"  enumeration: minimum_hits={threshold}"
              f" normalized_polynomials_by_hits={dict(sorted(histogram.items()))}", flush=True)


if __name__ == "__main__":
    main()
