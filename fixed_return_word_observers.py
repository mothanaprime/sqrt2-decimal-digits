"""Verify exact circle observers and the main gap of single-word survivor sets."""

import argparse
from bisect import bisect_left
from fractions import Fraction as F


def state_after(word, digits):
    """Longest proper prefix of word that is a suffix of digits."""
    for size in range(min(len(word) - 1, len(digits)), 0, -1):
        if digits.endswith(word[:size]):
            return size
    return 0


def greedy_fraction(word, prefix, high):
    state = state_after(word, prefix)
    seen = {}
    tail = []
    while state not in seen:
        seen[state] = len(tail)
        for char in ("98" if high else "01"):
            suffix = word[:state] + char
            if not suffix.endswith(word):
                tail.append(char)
                state = state_after(word, suffix)
                break
    split = seen[state]
    prefix_value = int("".join(tail[:split]) or "0")
    cycle_value = int("".join(tail[split:]))
    return (prefix_value + F(cycle_value, 10**(len(tail)-split)-1)) / 10**split


def main_gap(word):
    width, value = len(word), int(word)
    base = 10**width
    if value == 0:
        return F(0), greedy_fraction(word, "", False)
    if value == base - 1:
        return greedy_fraction(word, "", True), F(1)
    left = greedy_fraction(word, str(value - 1).zfill(width), True)
    right = greedy_fraction(word, str(value + 1).zfill(width), False)
    return (value - 1 + left) / base, (value + 1 + right) / base


def distance(x, y):
    residue = (x-y) % 1
    return min(residue, 1-residue)


def verify_cylinder(word, phases, antipodes=False):
    width, value = len(word), int(word)
    a, b = F(value, 10**width), F(value+1, 10**width)
    i = bisect_left(phases, (a+b)/2)
    l, r = phases[i-1], phases[i]
    radii = b-l, r-a
    endpoints = sorted({F(0), F(1), a, b, (l-radii[0]) % 1, (r+radii[1]) % 1})
    samples = endpoints[:-1] + [(x+y)/2 for x,y in zip(endpoints, endpoints[1:])]
    for x in samples:
        if antipodes:
            checks = []
            for center, radius in zip((l, r), radii):
                if center in (F(1, 2), F(5, 6)):
                    checks.append(distance(x, center-F(1, 2)) > F(1, 2)-radius)
                else:
                    checks.append(distance(x, center) < radius)
            observed = all(checks)
        else:
            observed = distance(x,l) < radii[0] and distance(x,r) < radii[1]
        if observed != (a < x < b):
            raise ArithmeticError(f"Incorrect cylinder at {word}, x={x}")


def sqrt2_example(n):
    from prime_probe_overlap import tails

    scale = 10**18
    coords = tails(n, scale)

    def hit(v, center, radius):
        m = center.denominator
        period = m*scale
        residue = (m*v - center.numerator*scale) % period
        gap = min(residue, period-residue)
        delta = gap*radius.denominator - period*radius.numerator
        if abs(delta) <= m*radius.denominator:
            raise ArithmeticError("Higher precision needed near a return threshold")
        return delta < 0

    left_count = right_count = both = 0
    shifted_sign = -1
    for value in coords:
        left = hit(value, F(6,9), F(2,15))
        right = hit(value, F(7,9), F(7,90))
        if (left and right) != (value // (scale//10) == 7):
            raise ArithmeticError("Simultaneous returns disagree with a digit of sqrt(2)")
        # T^n(7/9)=7/9; the sign is obtained only by propagation from n=0.
        modulus = 9*scale
        residue = (9*value - 7*scale) % modulus
        gap = min(residue, modulus-residue)
        sector, remainder = divmod(20*gap, modulus)
        if min(remainder, modulus-remainder) <= 180:
            raise ArithmeticError("Higher precision needed for the sign update")
        radius = F(7,90) if shifted_sign < 0 else F(1,45)
        signed_hit = hit(value, F(7,9), radius)
        if signed_hit != (value // (scale//10) == 7):
            raise ArithmeticError("The one-bit shifted observer disagrees with a digit")
        shifted_sign *= (-1)**sector
        left_count += left
        right_count += right
        both += left and right
    print("sqrt2 checked positions, left, right, joint:", n, left_count, right_count, both)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-length", type=int, default=3)
    parser.add_argument("--sqrt2", type=int, default=1000)
    args = parser.parse_args()
    fixed = []
    for width in range(1, args.max_length+1):
        for w in range(10**width):
            word = str(w).zfill(width)
            left, right = main_gap(word)
            if (9*(left+right)).denominator == 1:
                fixed.append(word)
            verify_cylinder(word, [F(0),F(1,3),F(2,3),F(1)])
            verify_cylinder(word, [F(0),F(1,3),F(1,2),F(5,6),F(1)], True)
    if args.max_length < 1 or fixed != ["0", "9"]:
        raise ArithmeticError(f"Unexpected fixed main-gap parameters: {fixed}")
    print("checked words", sum(10**i for i in range(1, args.max_length+1)), "fixed", fixed)
    if args.sqrt2:
        sqrt2_example(args.sqrt2)


if __name__ == "__main__":
    main()
