"""Count branches of the forward Beatty test by sweeping exact quadratic endpoints."""

import argparse
from collections import defaultdict
from math import isqrt

DIGITS = tuple(d for d in range(10) if d != 7)


def floor_beta(b):
    """floor(b/sqrt(2)), including negative b."""
    if b < 0:
        return -1 - floor_beta(-b)
    return isqrt(b * b // 2)


class Circle:
    """A point (a,b) stands for (a+b/sqrt(2))/denominator modulo one."""

    def __init__(self, denominator):
        self.denominator = denominator

    def wrap(self, a, b):
        turns = (a + floor_beta(b)) // self.denominator
        return a - turns * self.denominator, b

    def ordered(self, points):
        points = set(points)
        precision = 10**14
        while True:
            def key(pair):
                a, b = pair
                return (a * precision + floor_beta(b * precision)) // self.denominator

            ranked = sorted((key(p), p) for p in points)
            if all(v != w for (v, _), (w, _) in zip(ranked, ranked[1:])):
                return [p for _, p in ranked]
            precision *= 100

    def forbidden_test(self, horizon):
        scale = 10**horizon
        step = self.denominator // scale
        changes = defaultdict(int)
        for v in range(scale):
            if '7' not in str(v):
                changes[0, v * step] += 1
                changes[0, (v + 1) * step] -= 1
        return {p: d for p, d in changes.items() if d}

    def advance(self, changes, left, test):
        denominator = self.denominator
        pull = defaultdict(int)
        for (a, b), value in changes.items():
            assert a % 10 == b % 10 == 0
            for j in range(10):
                pull[(a + j * denominator)//10, b//10] += value
        ordered = self.ordered(set(pull) | set(test))
        live = 0
        score = left
        product = 0
        filtered = {}
        for p in ordered:
            live += test.get(p, 0)
            score += pull.get(p, 0)
            new_product = live * score
            if new_product != product:
                filtered[p] = new_product - product
            product = new_product
        assert live == 0 and product == 0 and score == left

        total = defaultdict(int)
        anchors = [self.wrap(0, -d * denominator) for d in DIGITS]
        for d in DIGITS:
            for (a, b), magnitude in filtered.items():
                total[self.wrap(a, b + d * denominator)] += magnitude
        points = self.ordered(set(filtered) | set(anchors))
        values_left = {}
        current = 0
        for p in points:
            values_left[p] = current
            current += filtered.get(p, 0)
        assert current == 0
        new_left = sum(values_left[p] for p in anchors)
        return {p: d for p, d in total.items() if d}, new_left

    def extrema(self, changes, left):
        current = smallest = largest = left
        for p in self.ordered(changes):
            current += changes[p]
            smallest = min(smallest, current)
            largest = max(largest, current)
        assert current == left
        return smallest, largest


def anchor_scores(circle, changes, left, prefixes):
    anchors = [circle.wrap(0, -10 * p * circle.denominator) for p in prefixes]
    wanted = set(anchors)
    values = {}
    current = left
    for x in circle.ordered(set(changes) | wanted):
        current += changes.get(x, 0)
        if x in wanted:
            values[x] = current
    return [values[x] for x in anchors]


def branch_counts(horizon, depth, checks=0):
    circle = Circle(10**(horizon + depth))
    test = circle.forbidden_test(horizon)
    changes, left = {}, 1
    result = []
    for n in range(1, depth + 1):
        changes, left = circle.advance(changes, left, test)
        result.append(circle.extrema(changes, left))
        if checks:
            scores = anchor_scores(circle, changes, left, range(checks))
            assert scores == [brute(p, horizon, n) for p in range(checks)]
    return result


def brute(prefix, horizon, depth):
    """Independent integer recursion on prefixes, without circle endpoints."""
    if depth == 0:
        return 1
    total = 0
    for d in DIGITS:
        nxt = 10 * prefix + d
        multiple = -floor_beta(-nxt)
        scale = 10**horizon
        predicted = isqrt(2 * (multiple * scale)**2) - nxt * scale
        if 0 <= predicted < scale and '7' not in str(predicted):
            total += brute(nxt, horizon, depth - 1)
    return total


def check_dead_arc():
    circle = Circle(10**6)
    changes, left = circle.advance({}, 1, circle.forbidden_test(5))
    low = (339069, 0)
    high = (339070, 0)
    ordered = circle.ordered(set(changes) | {low, high})
    current = left
    inside = False
    for p in ordered:
        current += changes.get(p, 0)
        if p == low:
            inside = True
        if inside:
            assert current == 0
        if p == high:
            return
    raise AssertionError("The upper endpoint is absent")


def check_target_and_class():
    checks = 0
    for p in range(101):
        k = -floor_beta(-p)
        for scale in (1, 10, 1000):
            word = isqrt(2 * (scale * k)**2) - p * scale
            for modulus in (1, 3, 10, 17):
                for residue in range(modulus):
                    turns = (residue + floor_beta(-p)) // modulus
                    lifted = residue - modulus * turns
                    arc_word = isqrt(2 * (scale * lifted)**2) - p * scale
                    matches = 0 <= word < scale and k % modulus == residue
                    assert matches == (0 <= arc_word < scale)
                    if matches:
                        assert word == arc_word
                    checks += 1
    return checks


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--extended", action="store_true",
                        help="Include the three-step, four-future-digit sweep")
    parser.add_argument("--real-anchors", action="store_true",
                        help="Verify two actual zero-degree square-root prefixes")
    options = parser.parse_args()
    expected = {
        0: [(6, 7), (36, 47), (224, 303)],
        1: [(4, 7), (22, 44), (124, 261)],
        2: [(3, 7), (15, 43), (75, 238)],
        3: [(2, 7), (8, 40), (36, 207)],
        4: [(1, 7), (2, 39)],
        5: [(0, 7)],
    }
    if options.extended:
        expected[4].append((5, 187))
    for horizon, target in expected.items():
        counts = branch_counts(horizon, len(target), checks=80)
        assert counts == target
        print(horizon, counts)
    check_dead_arc()
    print(f"Verified {check_target_and_class()} multiplier classes and target blocks.")
    if options.real_anchors:
        for j, word in [(111697, "799858"), (133583, "031437")]:
            scale = 10**j
            radical = 2 * scale**2
            prefix = isqrt(radical)
            assert prefix**2 < radical < (prefix + 1)**2
            six_digits = isqrt(radical * 10**12) - prefix * 10**6
            assert six_digits == int(word) and brute(prefix, 5, 1) == 0
            print(f"After position {j}, zero children; next six digits {word}.")
    print(f"Compared {80*sum(map(len,expected.values()))} integer-anchor counts and the whole closed dead arc.")


if __name__ == '__main__':
    main()
