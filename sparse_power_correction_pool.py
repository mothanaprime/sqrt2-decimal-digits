"""Certify decimal correction pools for sqrt(2), sqrt(3), and their translates."""

from math import isqrt, prod
import sys


LAST_EXPONENT = 16_500
GUARD = 12


def scaled_phases(root, grid, coefficient):
    """Return floor(grid * {coefficient * 10**j * sqrt(d)}) at every j."""
    # root brackets sqrt(d) at LAST_EXPONENT + GUARD decimal places.
    factor = grid * coefficient
    guard_scale = 10**GUARD
    lower = factor * root // guard_scale
    upper = (factor * (root + 1) - 1) // guard_scale
    assert lower == upper
    digits = str(lower)
    residue = int(digits[:-LAST_EXPONENT]) % grid
    phases = [residue]
    for digit in digits[-LAST_EXPONENT:]:
        residue = (10 * residue + int(digit)) % grid
        phases.append(residue)
    return phases


def first_cover(start, grids, phases):
    """Keep the first exponent in every cell and stop at the first full cover."""
    first = {}
    target = prod(grids)
    for j in range(start, LAST_EXPONENT + 1):
        cell = tuple(axis[j] for axis in phases)
        first.setdefault(cell, j)
        if len(first) == target:
            return j, cell, first
    raise AssertionError(f"Only {len(first)} of {target} cells covered")


def main():
    precision = LAST_EXPONENT + GUARD
    if hasattr(sys, "get_int_max_str_digits"):
        limit = sys.get_int_max_str_digits()
        if 0 < limit < precision + 10:
            sys.set_int_max_str_digits(precision + 10)
    scale = 10**precision
    roots = {}
    for d in (2, 3):
        radicand = d * scale**2
        root = isqrt(radicand)
        assert root**2 < radicand < (root + 1)**2
        roots[d] = root

    # Each axis is (radicand, grid size, coefficient of the correction power).
    cases = [
        (0, ((2, 20, 1), (3, 20, 1)), 2424, (0, 9)),
        (1000, ((2, 20, 1), (3, 20, 1)), 3923, (13, 16)),
        (1000, ((2, 90, 9), (3, 20, 9)), 15447, (55, 12)),
        (1000, ((2, 200, 1),), 1983, (15,)),
        (1000, ((2, 2000, 1),), 15472, (687,)),
        (1000, ((3, 200, 1),), 2003, (165,)),
        (1000, ((3, 2000, 1),), 16493, (993,)),
    ]
    tables = {}
    weighted_pool = {}
    for start, axes, end, expected_cell in cases:
        for d, grid, coefficient in axes:
            key = (d, grid, coefficient)
            if key not in tables:
                tables[key] = scaled_phases(roots[d], grid, coefficient)
        grids = tuple(axis[1] for axis in axes)
        j, cell, first = first_cover(start, grids, [tables[key] for key in axes])
        assert j == end and cell == expected_cell
        print(f"axes={axes}  j={start}..{j}  cells={len(first)}  last={cell}")
        if axes[0][2] == 9:
            weighted_pool = first

    # At the first high exponent covered by the 1800-cell proof, select both
    # directions at 7/9. Integer endpoints verify the resulting three digits.
    high = 15_448
    high_phase2 = scaled_phases(roots[2], 90, 1)[high]
    high_phase3 = tables[(3, 20, 1)][high]
    for left_ninetieths, target_shifted in ((63, 9), (70, 0)):
        cell = ((left_ninetieths - high_phase2) % 90, (6 - high_phase3) % 20)
        j = weighted_pool[cell]
        k = 10**high + 9 * 10**j
        observed = []
        for d, factor in ((2, 90), (3, 10)):
            lo = factor * k * roots[d] // scale
            hi = (factor * k * (roots[d] + 1) - 1) // scale
            assert lo == hi
            observed.append(lo)
        digits = (observed[0] // 9 % 10,
                  (observed[0] - 70 * k) // 9 % 10, observed[1] % 10)
        assert digits == (7, target_shifted, 3)
        print(f"high={high}  correction={j}  digits={digits}")


if __name__ == "__main__":
    main()
