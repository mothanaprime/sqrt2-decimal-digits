"""Count short-lag hits and signed runs from a certified decimal prefix."""

from argparse import ArgumentParser
from collections import Counter, defaultdict, deque
from dataclasses import dataclass
from math import isqrt

from entropy_prefix import certified_digits
from pell_collisions import grid_points


@dataclass
class Profile:
    total: int
    runs: dict
    lag_hits: Counter
    shared_anchor_pairs: int
    max_at_anchor: int
    primitive_hits: int
    same_label_pairs: int


def label_period(word, winding):
    """Period of the pure decimal rational with numerator int(word) + winding."""
    if winding:
        carry_digit, fill = ("9", "0") if winding > 0 else ("0", "9")
        head = word.rstrip(carry_digit)
        if not head:
            raise ArithmeticError("nearest numerator outside the circle interval")
        word = head[:-1] + chr(ord(head[-1]) + winding) + fill * (len(word) - len(head))
    return (word + word).find(word, 1)


def tail_order(digits, i, j):
    """Compare the unscanned tails using the first certified unequal digit."""
    while j < len(digits):
        if digits[i] != digits[j]:
            return 1 if digits[j] > digits[i] else -1
        i += 1
        j += 1
    raise ArithmeticError("more certified digits are needed to decide a grid boundary")


def run_profile(k, horizon, width, digits):
    """Profile maximal runs in each y_d prefix ending at digit N-d+k-1."""
    size, period = 10**k, 10**width
    if not 1 <= horizon <= size or not 1 <= k <= width or len(digits) < size + width - 1:
        raise ValueError("invalid horizon, grid width, or prefix length")
    radius = period // size
    bins = defaultdict(deque)
    recent = deque()
    last = {}
    runs = {1: Counter(), -1: Counter()}
    lag_hits = Counter()
    simultaneous_pairs = max_at_anchor = primitive_hits = same_label_pairs = 0

    for j, value in enumerate(grid_points(size, width, digits)):
        if len(recent) == horizon:
            old_bin, anchor_hits, _ = recent.popleft()
            bins[old_bin].popleft()
            if not bins[old_bin]:
                del bins[old_bin]
            simultaneous_pairs += anchor_hits * (anchor_hits - 1) // 2
            max_at_anchor = max(max_at_anchor, anchor_hits)
        cell = value // radius
        for neighbor in ((cell - 1) % size, cell, (cell + 1) % size):
            for i, old, anchor in bins.get(neighbor, ()):
                delta = (value - old + period // 2) % period - period // 2
                if abs(delta) > radius:
                    continue
                sign = 1 if delta > 0 else -1
                if delta == 0 or abs(delta) == radius:
                    order = tail_order(digits, i + width, j + width)
                    if delta == 0:
                        sign = order
                    elif order == sign:
                        continue
                d = j - i
                lag_hits[d] += 1
                winding = (value - old - delta) // period
                g = label_period(digits[i:j], winding)
                primitive_hits += (g == d)
                if anchor[2] is None:
                    anchor[2] = Counter()
                same_label_pairs += anchor[2][g]
                anchor[2][g] += 1
                anchor[1] += 1
                end, previous, length = last.get(d, (-2, 0, 0))
                if i == end + 1 and sign == previous:
                    last[d] = (i, sign, length + 1)
                else:
                    if length:
                        runs[previous][k + length - 1] += 1
                    last[d] = (i, sign, 1)
        anchor = [cell, 0, None]
        recent.append(anchor)
        bins[cell].append((j, value, anchor))

    for _, hits, _ in recent:
        simultaneous_pairs += hits * (hits - 1) // 2
        max_at_anchor = max(max_at_anchor, hits)
    for _, sign, length in last.values():
        runs[sign][k + length - 1] += 1
    total = sum(lag_hits.values())
    by_runs = sum((length - k + 1) * n for hist in runs.values() for length, n in hist.items())
    if total != by_runs:
        raise ArithmeticError("lag counts disagree with run-length counts")
    return Profile(total, runs, lag_hits, simultaneous_pairs, max_at_anchor, primitive_hits, same_label_pairs)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("k", nargs="+", type=int)
    args = parser.parse_args()
    if min(args.k) < 1:
        parser.error("k must be positive")
    width = max(args.k) + 8
    digits = certified_digits(10**max(args.k) + width + 8)
    for k in args.k:
        horizon = isqrt(10**k)
        stats = run_profile(k, horizon, width, digits)
        print(f"k={k} H={horizon} L={stats.total} occupied_lags={len(stats.lag_hits)} "
              f"shared_anchor_pairs={stats.shared_anchor_pairs} max_at_anchor={stats.max_at_anchor} "
              f"primitive_hits={stats.primitive_hits} same_label_pairs={stats.same_label_pairs}")
        for sign, name in ((1, "zero"), (-1, "nine")):
            print(name, sorted(stats.runs[sign].items()))
