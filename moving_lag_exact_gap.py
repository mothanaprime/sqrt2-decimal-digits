"""Exhaust all preimages of a two-digit phase under y -> (10**d + 1)*y mod 1.

Run with python3 moving_lag_exact_gap.py [--phase {78,89,98}] [positive_odd_d ...].
An input d requires exactly 10**d + 1 preimages. Positions start at 1.
Distances are measured on the image circle, with target phase/99 (default 78/99).
"""

import argparse
from dataclasses import dataclass
from fractions import Fraction


def first_seven(numerator, denominator):
    """Long division up to the first 7. The denominator is coprime to 10."""
    remainder = numerator
    position = 0
    while True:
        digit, remainder = divmod(10 * remainder, denominator)
        position += 1
        if digit == 7:
            return position, remainder
        # Multiplication by 10 permutes the remainders. Returning to the
        # starting remainder proves that the full expansion avoids 7.
        if remainder == numerator:
            raise ArithmeticError(f"preimage {numerator}/{denominator} avoids 7")


@dataclass
class Minimum:
    numerator: int
    denominator: int
    index: int
    count: int = 1

    def distance(self):
        return Fraction(self.numerator, self.denominator)


def consider(ranking, numerator, denominator, index):
    """Keep the two smallest distinct distances, with multiplicities."""
    for rank, entry in enumerate(ranking):
        difference = numerator * entry.denominator - entry.numerator * denominator
        if difference == 0:
            entry.count += 1
            return
        if difference < 0:
            ranking.insert(rank, Minimum(numerator, denominator, index))
            del ranking[2:]
            return
    if len(ranking) < 2:
        ranking.append(Minimum(numerator, denominator, index))


def predictions(phase, a, d):
    # Each row gives 99 * preimage index, first-7 position and remainder
    # after the 7 with denominator 99*(a+1). Rows are in distance order.
    if phase == 78:
        return [(16*a - 61, 11*d + 2, 17*a - 83)]
    if phase == 89:
        return [(26*a - 62, 9*d + 2, 27*a - 73),
                (81*a - 18, 9*d + 1, 17*a + 117)]
    return [(18*a - 81, 9*d + 2, 17*a + 117),
            (62*a - 26, 9*d + 1, 27*a - 73)]


def check_early_starts(phase=98):
    """Eliminate j = 7*d + s using the phase in lowest terms (75 for d >= 3)."""
    if phase == 75:
        denominator, residue = 33, 31
        lower, upper = -12, 24
        period, final_moduli = 60, (271, 41, 2161, 13, 101)
        expected = [0, 0, 0, 2, 9]
    elif phase in (89, 98):
        denominator, residue = 99, 1
        lower, upper = -280, 90
        period, final_moduli = 30, (271, 41, 7, 2161, 37, 241)
        expected = [0, 1, 1, 3, 26]
    else:
        raise ValueError("early-start bounds are for 75, 89 and 98")
    initial_moduli = (2048, 3125)
    squares = {m: {x*x % m for x in range(m)} for m in initial_moduli + final_moduli}
    assert all(pow(10, period, m) == 1 for m in final_moduli)
    counts = []
    for s in range(-2, 3):
        scale = 10**(s + 2)
        least = (lower * scale) // 100 + 1
        greatest = (upper * scale - 1) // 100
        candidates = [n for n in range(least, greatest + 1)
                      if n % denominator == residue and all(n % m in squares[m] for m in initial_moduli)]
        counts.append(len(candidates))
        for r in range(1, period, 2):
            y = denominator * 10**(7*r + s) * (10**r + 1)
            for n in candidates:
                value = n + 2*y*y
                if all(value % m in squares[m] for m in final_moduli):
                    raise AssertionError(f"surviving early start: s={s}, r={r}, n={n}")
    assert counts == expected
    print(f"{phase}/99 early-start norm candidates for s=-2..2: {tuple(counts)}, surviving triples=0")


def check(d, phase=78):
    if d < 1 or d % 2 == 0:
        raise ValueError("d must be positive and odd")
    if phase not in (78, 89, 98):
        raise ValueError("phase must be 78, 89 or 98")
    a = 10**d
    denominator = 99 * (a + 1)
    left, right = [], []
    grid_denominators = [99]
    latest_position, latest_index, latest_count = 0, -1, 0
    safe_nine_blocks = 0

    for index in range(a + 1):
        numerator = phase + 99 * index
        position, remainder = first_seven(numerator, denominator)
        while len(grid_denominators) <= position:
            grid_denominators.append(10 * grid_denominators[-1])
        projected_denominator = grid_denominators[position]
        # The first forbidden digit puts y in an open gap of width 1/grid.
        # Both endpoints have an expansion avoiding 7: on the left end in
        # 6999..., on the right in 8000.... Projecting multiplies distances
        # by a+1, leaving the common denominator factor 99 below.
        consider(left, remainder, projected_denominator, index)
        consider(right, denominator - remainder, projected_denominator, index)
        if position > 9 * d:
            safe_nine_blocks += 1
        if position > latest_position:
            latest_position, latest_index, latest_count = position, index, 1
        elif position == latest_position:
            latest_count += 1

    # The predictions enter only after the exhaustive scan.
    expected = predictions(phase, a, d)
    exponent = 10 if phase == 78 else 8
    scale = a**exponent
    target = Fraction(phase, 99)
    assert (latest_position, latest_index, latest_count) == (
        expected[0][1], expected[0][0] // 99, 1)
    if phase != 78:
        assert safe_nine_blocks == 2
    print(f"phase={phase}/99  d={d}  preimages={a + 1}"
          f"  unique index for all three={latest_index}  latest first 7={latest_position}")
    for rank, (index_numerator, position, remainder) in enumerate(expected):
        index, residue = divmod(index_numerator, 99)
        assert residue == 0
        grid = 10**position
        left_hit, right_hit = left[rank], right[rank]
        assert left_hit.index == right_hit.index == index
        assert left_hit.count == right_hit.count == 1
        assert first_seven(phase + 99 * index, denominator) == (position, remainder)
        assert left_hit.distance() == Fraction(remainder, 99 * grid)
        assert right_hit.distance() == Fraction(denominator - remainder, 99 * grid)

        # Independently project the two actual endpoints from this preimage.
        prefix = (phase + 99 * index) * grid // denominator
        assert prefix % 10 == 7
        image_left = Fraction((a + 1) * prefix, grid) % 1
        image_right = Fraction((a + 1) * (prefix + 1), grid) % 1
        assert (target - image_left) % 1 == left_hit.distance()
        assert (image_right - target) % 1 == right_hit.distance()
        if rank:
            print(f"  second-nearest index={index}  first 7={position}")
        print(f"  10^({exponent}d) * distance on the left  = {scale * left_hit.distance()}")
        print(f"  10^({exponent}d) * distance on the right = {scale * right_hit.distance()}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--phase", type=int, choices=(78, 89, 98), default=78)
    parser.add_argument("lags", metavar="d", type=int, nargs="*", default=[1, 3, 5])
    args = parser.parse_args()
    if any(d < 1 or d % 2 == 0 for d in args.lags):
        parser.error("each lag must be positive and odd")
    if args.phase in (89, 98):
        check_early_starts(args.phase)
    for d in args.lags:
        check(d, args.phase)
