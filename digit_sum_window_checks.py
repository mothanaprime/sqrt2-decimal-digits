"""Exact checks for the integer-tail and separated-position estimates."""

from itertools import combinations, product
from math import isqrt


def cube_root_floor(value):
    low, high = 0, 1 << ((value.bit_length() + 2) // 3)
    while low + 1 < high:
        middle = (low + high) // 2
        if middle**3 <= value:
            low = middle
        else:
            high = middle
    return low


def truncated_product(left, right):
    size = len(left)
    return [sum(left[i] * right[s-i] for i in range(s+1)) for s in range(size)]


def check_tails(whole_prefix, polynomial):
    digits = [int(c) for c in str(whole_prefix)]
    coefficients = [0] * len(digits)
    coefficients[0] = polynomial[-1]
    for scalar in reversed(polynomial[:-1]):
        coefficients = truncated_product(coefficients, digits)
        coefficients[0] += scalar
    tails = [-coefficients[0]]
    for coefficient in coefficients[1:]:
        tails.append(10 * tails[-1] - coefficient)
    windows = 0
    for start, initial in enumerate(tails[:-1]):
        left, right = max(1, abs(initial)), 1
        for end in range(start+1, len(tails)):
            if tails[end-1]:
                left *= 10
            right *= 1 + abs(coefficients[end])
            assert left <= right * max(1, abs(tails[end]))
            windows += 1
    return windows, tails


def check_strict_pairs():
    windows = 0
    for mask in product((False, True), repeat=9):
        positions = [i for i, present in enumerate(mask, 1) if present]
        if not positions:
            continue
        strict = {a+b for a, b in combinations(positions, 2)}
        for end in range(1, 19):
            for start in range(end):
                singles = sum(start < a <= end for a in positions)
                diagonals = sum(start < 2*a <= end for a in positions)
                distinct = sum(start < s <= end for s in strict)
                assert singles <= distinct + positions[0] + 1
                assert diagonals <= distinct + 1
                windows += 1
    return windows


if __name__ == "__main__":
    scale = 10**160
    square = isqrt(2 * scale**2)
    cube = cube_root_floor(2 * scale**3)
    assert square**2 < 2 * scale**2 < (square+1)**2
    assert cube**3 < 2 * scale**3 < (cube+1)**3
    first, square_tails = check_tails(square, (-2, 0, 1))
    second, cubic_tails = check_tails(3*scale - cube - 1, (-25, 27, -9, 1))
    assert min(square_tails) > 0
    assert min(cubic_tails) < 0
    print(f"{first + second} integer-tail windows verified")
    print(f"{check_strict_pairs()} windows verified for strictly distinct positive positions")
