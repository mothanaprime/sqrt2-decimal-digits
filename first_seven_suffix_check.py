"""Check the normalized Pell permutation and exact winning suffixes."""

from math import isqrt

from first_seven_decimal_divisibility import unit_power
from sqrt2_seven_scale_extrema import Surd


def check_permutation(digits):
    period = 10**digits
    denominator = 9 * 10**4
    modulus = denominator * period
    seed = unit_power(6000)
    u, v = seed.a % modulus, seed.b % modulus
    x, y = 1, 0
    seen = set()
    for _ in range(period):
        value, remainder = divmod(7*y, denominator)
        assert remainder == 0
        seen.add(value % period)
        x, y = (u*x + 2*v*y) % modulus, (v*x + u*y) % modulus
    assert y == 0 and len(seen) == period
    print(f"All {period} suffixes attained, period closes modulo {modulus}.")


def check_sample(index, digits):
    state = unit_power(6000*index)
    lower = 10**digits
    assert Surd(lower) < state and state.scaled(7) < Surd(16, 9).scaled(lower)
    k, remainder = divmod(7*state.b, 9)
    assert remainder == 0 and k % 10**4 == 0
    actual_word = isqrt(2*(k*lower)**2) % lower
    assert actual_word == 7*(lower-1)//9
    print(f"t={index}, h={digits}, F(h) mod 10^8={k % 10**8:08d}")


if __name__ == "__main__":
    for length in range(1, 5):
        check_permutation(length)
    # h is supplied separately. The inequalities certify the real winning arc.
    for t, h in [(2, 4593), (10, 22966)]:
        check_sample(t, h)
