"""Rational endpoint checks for the degree-independent Fourier mass bound."""

from fractions import Fraction

from binary_sqrt2_fourier_check import COSINE, SINE_BOUND, SINE_ODD


def inverse_root_bounds(x, degree):
    """Enclose x**(-1/degree) by testing rational powers."""
    lo, hi = Fraction(1), Fraction(4)
    assert x * lo**degree <= 1 <= x * hi**degree
    for _ in range(32):
        mid = (lo + hi) / 2
        if x * mid**degree <= 1:
            lo = mid
        else:
            hi = mid
    return lo, hi


def main():
    e = Fraction(1821, 20000)
    t = e / (1 + e)
    even = sum(max(h, 0) for h in COSINE[2::2])
    c_lower = Fraction(226, 355) * sum(
        Fraction(b, j) for j, b in zip(range(1, 31, 2), SINE_ODD)
    )
    assert c_lower - COSINE[0] > (COSINE[0] + SINE_BOUND + even) * e
    intervals = [(1, 5000, 6673), (3, 1110, 2781), (5, 332, 2003)]
    for degree, targets in [(3, (19990, 17960, 5320)), (5, (23370, 18370, 3250))]:
        t_hi = inverse_root_bounds(t, degree)[1]
        for (j, left, right), target in zip(intervals, targets):
            lo, hi = Fraction(left, 10000), Fraction(right, 10000)
            assert lo <= (Fraction(6366, 10000 * j) - e) / (1 + e)
            assert hi >= (Fraction(637, 1000 * j) + e) / (1 + e)
            for x in (lo, hi):
                if degree == 5 and x < t:
                    ratio = 1
                else:
                    x_lo = inverse_root_bounds(x, degree)[0]
                    ratio = (x_lo - 1) / (t_hi - 1)
                assert COSINE[j] * x * ratio >= target
        assert sum(targets) > even * t
        print(degree, "endpoint contributions:", targets, "sum:", sum(targets))


if __name__ == "__main__":
    main()
