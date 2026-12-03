"""Finite integer checks for the mixed counts and periodic references."""

from collections import Counter
from itertools import product
from math import gcd, prod


RESIDUES = (0, 2, 4, 7, 9, 13, 15, 18)


def half_support(radices, parity):
    place = 1
    options = []
    for index, base in enumerate(radices):
        if index % 2 == parity:
            options.append(range(0, base*place, place))
        place *= base
    return {sum(digits) for digits in product(*options)}


def check_counts(radices, width):
    low_base = radices[0]
    assert radices[1] == low_base and 2*width < low_base
    even = {1+x+d for x in half_support(radices, 0) for d in range(width)}
    odd = {2+y+d for y in half_support(radices, 1) for d in range(width)}
    direct = Counter(x+y for x in even for y in odd)
    pulse = Counter((h+g) % low_base for h in range(width-1) for g in range(width))
    scale = prod(radices)
    middle = range(scale//9 + 1, scale//3 + 1)
    for s in middle:
        assert direct[s] == width + pulse[(s-3) % low_base]
    return len(middle), pulse


def check_denominators(low_base, width, pulse):
    period = 21 * low_base
    for leading in (1, 3, 10**21-1):
        numerator = 0
        for s in range(1, period+1):
            coeff = sum(
                width + pulse[((s-r-d)//21-3) % low_base]
                for r in RESIDUES for d in RESIDUES if (s-r-d) % 21 == 0
            )
            numerator = 10*numerator + 8*leading*coeff
        full_denominator = 10**period-1
        reduced = full_denominator // gcd(numerator, full_denominator)
        assert reduced > 1 and gcd(reduced, 10) == 1


def main():
    assert len({(r+d) % 21 for r in RESIDUES for d in RESIDUES}) == 21
    with_optional = set(RESIDUES) | {11}
    assert all((d+1) % 21 not in with_optional for d in with_optional)
    assert all("7" not in f"{2*m:02}" for m in range(1, 35))
    cases = [(4*(m,), k) for m, k in ((12, 3), (14, 4), (18, 5), (24, 3))]
    cases.extend([((12, 12, 6, 6), 3), ((14, 14, 8, 8), 4)])
    total = 0
    for radices, width in cases:
        count, pulse = check_counts(radices, width)
        check_denominators(radices[0], width, pulse)
        total += count
    print(f"{total} exact mixed counts and {3*len(cases)} periodic denominators verified")


if __name__ == "__main__":
    main()
