"""Certify the preselected row for sqrt(2) at decimal scales and one fixed late offset."""

import argparse
from collections import Counter

from word_collision_families import certified_digits


def measure(scales, offset, width=18):
    digits = certified_digits(scales + offset + width)
    denominator = 10**width
    good = Counter()
    hits = Counter()
    examples = []
    uncertain_scale = uncertain_hit = 0
    for j in range(scales + 1):
        early = int(digits[j : j + width])
        lift, lower = divmod(9 * early, denominator)
        upper = lower + 9
        if upper > denominator:
            uncertain_scale += 1
            continue

        if 36 * upper <= 5 * denominator:
            target_lift = 7
        elif 36 * lower >= 11 * denominator:
            target_lift = 6
        elif 36 * lower >= 5 * denominator and 36 * upper <= 11 * denominator:
            continue
        else:
            uncertain_scale += 1
            continue

        row = (target_lift - lift) % 9
        good[row] += 1
        late = int(digits[offset + j : offset + j + width])
        modulus = 9 * denominator
        residue = (9 * (late - early) - row * denominator) % modulus
        distance = min(residue, modulus - residue)
        if 1620 * (distance + 9) <= modulus:
            if digits[offset + j] != '7':
                raise ArithmeticError(f"predicted seven missing at scale {j}")
            hits[row] += 1
            if len(examples) < 6:
                examples.append((j, row, offset + j + 1))
        elif 1620 * (distance - 9) < modulus:
            uncertain_hit += 1
    return good, hits, examples, uncertain_scale, uncertain_hit


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scales", type=int, default=100000)
    parser.add_argument("--offset", type=int, default=1000000)
    args = parser.parse_args()
    if min(args.scales, args.offset) < 0:
        parser.error("scales and offset must be nonnegative")
    good, hits, examples, scale_gaps, hit_gaps = measure(args.scales, args.offset)
    print("scale counts by row", [good[s] for s in range(9)], "total", sum(good.values()))
    print("late hits by row", [hits[s] for s in range(9)], "total", sum(hits.values()))
    print("first (scale, row, decimal position)", examples)
    print("undecided scale and hit tests", scale_gaps, hit_gaps)
