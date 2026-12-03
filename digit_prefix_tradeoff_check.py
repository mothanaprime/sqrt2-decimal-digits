"""Check the finite bounds and all small exceptions in the middle-prefix theorem."""

from fractions import Fraction

from sqrt2_prefix_exceptions import exact_digits


def check_prefixes(base, anchors, exceptions):
    digits = exact_digits(base, anchors[-1][0])
    sums = [0]
    for digit in digits:
        sums.append(sums[-1] + int(digit))

    first = anchors[0][0]
    failures = []
    for n in range(1, first):
        if 4 * sums[n] ** 2 > 9 * (base - 1) * n:
            continue
        middle = range(max(1, n // 6), 5 * n // 6 + 1)
        if all(100 * sums[m] ** 2 <= 271 * (base - 1) * m for m in middle):
            failures.append(n)
    assert failures == exceptions

    through = first - 1
    for n, digit_sum in anchors:
        assert n <= through + 1 and sums[n] == digit_sum
        right = (4 * digit_sum**2 - 1) // (9 * (base - 1))
        assert right >= n
        through = max(through, right)
    assert through >= 10**8
    print(f"base {base}: {len(anchors)} anchors cover {first}..{through}, exceptions {failures}")


def main():
    # Use pi < 355/113 and 20/49 < sqrt(1/6) in the integral estimate.
    assert 6 * 20**2 < 49**2
    v = Fraction(1, 6)
    tail_factor = (v / 3 + v**2 / 10) * Fraction(20, 49)
    integral_bound = Fraction(27, 10) * (Fraction(355, 113) / 8 - tail_factor)
    assert integral_bound == Fraction(63027, 63280)
    margin = 1 - Fraction(271, 270) * integral_bound
    assert margin == Fraction(587, 1898400)
    assert margin > Fraction(3, 10**4) + Fraction(2, 10**8)

    check_prefixes(
        2,
        [(17, 7), (22, 10), (45, 26), (301, 153), (10404, 5225), (32000, 15978)],
        [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16],
    )
    check_prefixes(
        10,
        [(3, 9), (4, 11), (6, 15), (12, 41), (84, 407), (8181, 37279), (10500, 47623)],
        [1, 2],
    )


if __name__ == "__main__":
    main()
