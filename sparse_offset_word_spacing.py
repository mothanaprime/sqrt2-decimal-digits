"""Smallest top exponent for two different power corrections and a common real phase."""
from bisect import bisect_left
from math import isqrt
import sys


def sqrt2_digits(count):
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    radicand = 2 * 10 ** (2 * count)
    root = isqrt(radicand)
    assert root * root < radicand < (root + 1) ** 2
    return str(root)[1:]


def witness(prefixes, guard, h, top):
    """First two candidates are assigned the 7- and 8-words respectively."""
    scale = 10 ** guard
    radius = 10 ** (guard - h)
    center = ((10 ** h - 1) // 9) * radius
    points = prefixes[:top + 1]
    ordered = sorted((a, j) for j, a in enumerate(points))
    boundary = False
    for j, a in enumerate(points):
        target = (a + center) % scale
        for shift in (0, -scale, scale):
            mid = target + shift
            i = bisect_left(ordered, (mid - radius, -1))
            while i < len(ordered) and ordered[i][0] <= mid + radius:
                value, k = ordered[i]
                if k != j:
                    distance = abs(value - mid)
                    if distance < radius:
                        return j, k
                    boundary = True
                i += 1
    if boundary:
        raise ArithmeticError("Increase guard digits to separate a boundary pair.")
    return None


def first_real_high(points, guard, h, pair):
    """Search genuine high exponents, resolving a rounding boundary by squaring."""
    high_unit = 10 ** h
    radius = 10 ** (guard - h)
    repunit = (high_unit - 1) // 9

    def first_word(t, j):
        lower = points[t] + points[j]
        if lower // radius == (lower + 1) // radius:
            return lower // radius % high_unit
        n = (10 ** t + 10 ** j) * high_unit
        return isqrt(2 * n * n) % high_unit

    j, k = pair
    return next((t for t in range(max(pair) + 1, len(points))
                 if first_word(t, j) == 7 * repunit and
                 first_word(t, k) == 8 * repunit), None)


def certify(limit, max_h, guard=25):
    if guard <= max_h:
        raise ValueError("Guard precision must exceed the target length.")
    digits = sqrt2_digits(limit + guard)
    points = [int(digits[j:j + guard]) for j in range(limit + 1)]
    for h in range(1, max_h + 1):
        upper = 1
        while upper < limit and witness(points, guard, h, upper) is None:
            upper = min(2 * upper, limit)
        if witness(points, guard, h, upper) is None:
            print(f"h={h}: no pair through {limit}", flush=True)
            continue
        lower = 0
        while upper - lower > 1:
            mid = (upper + lower) // 2
            if witness(points, guard, h, mid) is None:
                lower = mid
            else:
                upper = mid
        pair = witness(points, guard, h, upper)
        assert max(pair) == upper
        assert witness(points, guard, h, upper - 1) is None
        t = first_real_high(points, guard, h, pair)
        print(f"h={h}: J={upper}, 7 at j={pair[0]}, 8 at k={pair[1]}, first real t={t}", flush=True)


if __name__ == "__main__":
    certify(40000, 9)
