"""Check first-hit norm costs via reduced norm orbits and modular powers.

For interior digits the orbit lower bound uses only 2^r. Explicit upper
witnesses are checked modulo the stronger 10^r. There is no decimal sampling.
"""

from fractions import Fraction
from functools import cache


def positive(x, y):
    """Return the sign test x + y sqrt(2) > 0 over integers."""
    if x >= 0 and y >= 0:
        return x + y > 0
    if x <= 0 and y <= 0:
        return False
    return x * x > 2 * y * y if x > 0 else x * x < 2 * y * y


def multiply(left, right, modulus):
    x, y = left
    z, w = right
    return ((x * z + 2 * y * w) % modulus, (x * w + y * z) % modulus)


def power(unit, exponent, modulus):
    result = (1, 0)
    while exponent:
        if exponent % 2:
            result = multiply(result, unit, modulus)
        unit = multiply(unit, unit, modulus)
        exponent //= 2
    return result


@cache
def unit_orbit(modulus):
    powers = [(1, 0)]
    while True:
        pair = multiply(powers[-1], (3, 2), modulus)
        if pair == powers[0]:
            return powers
        powers.append(pair)


def reduced_seeds(max_norm=64):
    # 1 <= U < 3+2 sqrt(2) < 6 and |U'| <= max_norm.
    bound = (6 + max_norm) // 2
    for x in range(-bound, bound + 1):
        for y in range(-bound, bound + 1):
            norm = x * x - 2 * y * y
            if not 0 < abs(norm) <= max_norm:
                continue
            if positive(1 - x, -y) or not positive(3 - x, 2 - y):
                continue
            yield (x, y), norm


def fraction_cost(digit, norm):
    denominator = digit if norm > 0 else 9 - digit
    return Fraction(abs(norm), denominator)


def interior_lower_bounds(r):
    modulus = 9 * 2**r
    bounds = {digit: Fraction(digit) for digit in range(1, 9)}
    for seed, norm in reduced_seeds():
        for unit in unit_orbit(modulus):
            x, y = multiply(seed, unit, modulus)
            digit = x % 9
            if y == 0 and digit:
                bounds[digit] = min(bounds[digit], fraction_cost(digit, norm))
    return bounds


def seven_mod_sixteen():
    modulus = 9 * 16
    minimum = {}
    for seed, norm in reduced_seeds(112):
        for unit in unit_orbit(modulus):
            p, q = multiply(seed, unit, modulus)
            if p % 9 != 7 or q % 9:
                continue
            residue = q // 9
            cost = fraction_cost(7, norm)
            if residue not in minimum or cost < minimum[residue]:
                minimum[residue] = cost
    return [minimum[r] for r in range(16)]


def check_interior_upper_bounds(r, bounds):
    modulus = 9 * 10**r
    for digit, target in bounds.items():
        if target == digit:
            # The rational seed digit + 0 sqrt(2) is always available.
            continue
        if r == 0 and digit in (4, 5):
            seed = (140, 99)  # residue 5 and norm -2
            if digit == 4:
                seed = multiply(seed, power((1, 1), 12, modulus), modulus)
            norm = -2
        else:
            s = 9 - digit
            x, y = power((1, 1), 12 * 5**r, modulus)
            seed = (s * x, s * y)
            norm = s * s
        assert seed[0] % 9 == digit and seed[1] % modulus == 0
        assert fraction_cost(digit, norm) == target


def lift_negative_norm(r, n):
    modulus = 10 ** (r + 1)
    for digit in range(10):
        candidate = n + digit * 3 * 10 ** (r - 1)
        pair = multiply((1, 4), power((3, 2), candidate, modulus), modulus)
        if pair[1] == 0:
            assert (pair[0] ** 2 + 31) % modulus == 0
            return candidate
    raise AssertionError("negative norm lift failed")


def main():
    thresholds = (1, 4, 16, 31, 31, 31)
    expected = [
        ["1", "2", "3", "2/5", "1/2", "3/2", "4/7", "1/8"],
        ["1", "2", "3", "4", "16/5", "3/2", "4/7", "1/8"],
        ["1", "2", "3", "4", "16/5", "3/2", "4/7", "1/8"],
        ["1", "2", "3", "4", "16/5", "6", "4/7", "8"],
        ["1", "2", "3", "4", "16/5", "6", "7", "8"],
        ["1", "2", "3", "4", "5", "6", "7", "8"],
    ]
    for r in range(6):
        bounds = interior_lower_bounds(r)
        assert [str(value) for value in bounds.values()] == expected[r]
        check_interior_upper_bounds(r, bounds)
        small_modulus = (1, 10, 20, 40, 40, 40)[r]
        modulus = 2 * small_modulus**2
        squares = {x*x % modulus for x in range(modulus)}
        least_negative = next(d for d in range(1, 32) if -d % modulus in squares)
        assert least_negative == thresholds[r]
        if r <= 2:
            _, y = power((1, 1), (1, 3, 15)[r], max(2, 10**r))
            assert (2**r * y) % 10**r == 0
            assert 2**(2*r) == least_negative
        assert ((1, 0), 1) in reduced_seeds()  # positive-norm endpoint
    assert [7*cost for cost in seven_mod_sixteen()] == [
        49,94,49,31,112,31,49,103,4,103,49,31,112,31,49,94
    ]
    n = 2  # (1+4 sqrt(2)) * (3+2 sqrt(2))^2 = 113+80 sqrt(2)
    for r in range(1, 81):
        n = lift_negative_norm(r, n)
    print("60 table entries and 16 residue classes checked; norm -31 lifted through 81 trailing zeroes.")


if __name__ == "__main__":
    main()
