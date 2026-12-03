"""Certify the finite range for the sqrt(2) decimal digit-seven inequality."""

from fractions import Fraction

from sqrt2_prefix_exceptions import exact_digits


TARGET = Fraction(3299, 100)
ROOT_THRESHOLD = 500_000
LAST_ANCHOR = 650_000


def main():
    # The analytic estimate is W² ≥ 33N − 830C − 500, where W ≥ C.
    slope = Fraction(23, 4)
    assert TARGET < slope**2
    assert (33 - TARGET) * ROOT_THRESHOLD > 830 * slope + Fraction(500, ROOT_THRESHOLD)

    digits = exact_digits(10, LAST_ANCHOR)
    # For N ≥ 2 in the finite range, the unweighted complement sum C suffices.
    total = 0
    exceptions = []
    for n, digit in enumerate(digits[:32], 1):
        total += 9 - int(digit)
        if TARGET.denominator * total**2 < TARGET.numerator * n:
            exceptions.append(n)
    assert exceptions == [1] and digits[0] == "4"  # Thus W(1) = C(1) = 5.
    print("Checked N=1..32; only exception: N=1, W(1)=5.")

    n = 32
    while True:
        # For n ≤ N ≤ right, W(N) ≥ C(n) ≥ sqrt(TARGET * N).
        right = TARGET.denominator * total**2 // TARGET.numerator
        assert right >= n
        print(f"n={n}, C(n)={total}, certified through {right}.")
        if right >= ROOT_THRESHOLD**2:
            break
        next_anchor = min(right + 1, LAST_ANCHOR)
        assert n < next_anchor <= right + 1
        total += sum(9 - int(digit) for digit in digits[n:next_anchor])
        n = next_anchor
    print(f"The analytic estimate applies from {ROOT_THRESHOLD**2}.")


if __name__ == "__main__":
    main()
