"""Verify normalized endpoint cutoffs of sqrt(2) by exact integer convolution."""

from collections import Counter
from itertools import product
from math import isqrt

from marker_span_verification import power_mod_monomial


def signed_digits(shift, length):
    # One extra decimal digit determines rounding even at the last tested index.
    scale = 10 ** (length + 1)
    prefix = isqrt(2 * (10**shift * scale) ** 2)
    integer, fraction = divmod(prefix, scale)
    digits = [int(c) for c in str(fraction).zfill(length + 1)]
    upper = [int(d >= 5) for d in digits]
    residual = [d - 9 * e for d, e in zip(digits, upper)]
    coeffs = [integer + upper[0]]
    for j in range(length):
        coeffs.append(upper[j + 1] - upper[j] + residual[j])

    # Independently round each prefix, without using the extracted digits.
    rounded = [(isqrt(8 * 10 ** (2 * (shift + j))) + 1) // 2
               for j in range(length + 1)]
    assert coeffs[0] == rounded[0]
    for j, f in enumerate(coeffs[1:]):
        assert f == rounded[j + 1] - 10 * rounded[j] and abs(f) <= 5
        assert f != 0 or digits[j] in (0, 9)
    return coeffs[:length], rounded[:length]


def integer_cutoffs(coeffs, exponent, square):
    """Horner cutoffs of G**exponent - square**((exponent-1)/2) * G."""
    power = power_mod_monomial(coeffs, exponent, len(coeffs))
    factor = square ** ((exponent - 1) // 2)
    current = 0
    result = []
    for a, f in zip(power, coeffs):
        current = 10 * current + a - factor * f
        result.append(current)
    return result


def check_real(shift, length):
    coeffs, rounded = signed_digits(shift, length)
    square = 2 * 10 ** (2 * shift)
    cutoffs = {m: integer_cutoffs(coeffs, m, square) for m in (1, 3, 9, 27, 11)}
    assert not any(cutoffs[1])
    rows = []
    for p, q in ((3, 3), (3, 9), (3, 27), (11, 11)):
        h = q // p
        sign = -1 if pow(2, (p - 1) // 2, p) == p - 1 else 1
        assert pow(square, (q - h) // 2, q) == sign % q
        weights = [pow(10, -j, q) for j in range(length)]
        state = [w * a % q for w, a in zip(weights, rounded)]
        both_divisible = both_zero = 0
        for j in range(length):
            i = j // p
            high, low = cutoffs[q][j], cutoffs[h][i]
            lhs = weights[j] * high + pow(square, (q - 1) // 2, q) * state[j]
            rhs = weights[i] * low + pow(square, (h - 1) // 2, q) * state[i]
            assert (lhs - rhs) % q == 0, (shift, q, j)
            if high % q == 0 and low % q == 0:
                assert (state[j] - sign * state[i]) % q == 0
                both_divisible += 1
                both_zero += int(high == low == 0)
        rows.append((q, length, both_divisible, both_zero))
    return rows


def check_shells(levels):
    """Use e_(j+1) = floor(log_3(j)) mod 2 for j >= 1, with e_1 = 0."""
    bits = [0]
    shell_ones = 0
    for m in range(1, levels + 1):
        count = 2 * 3 ** (m - 1)
        bit = (m - 1) % 2
        bits.extend([bit] * count)
        shell_ones += bit * count
        expected = 3 * (3**m - 1) if m % 2 == 0 else 3**m - 3
        assert len(bits) == 3**m and 4 * shell_ones == expected
    failures = [j for j, bit in enumerate(bits) if (1 + bit + 1 + bits[j // 3]) % 3]
    assert failures == [0, 1, 2]
    return len(bits), failures, shell_ones


def check_sampling_profiles():
    """Check quarter-period pairs and square-root words on exact periodic grids."""
    profiles = 0
    for half_length in (2, 4, 6, 8):
        for first_half in product((0, 1), repeat=half_length):
            period = first_half + tuple(1 - bit for bit in first_half)
            size = len(period)
            pairs = Counter((bit, period[(j + size // 4) % size])
                            for j, bit in enumerate(period))
            assert len(pairs) == 4 and set(pairs.values()) == {size // 4}
            for length in range(1, 7):
                # On each unit cell all the step functions D(t/2**i) are constant.
                cells = size * 2 ** (length - 1)
                counts = Counter(tuple(period[(j // 2**i) % size]
                                       for i in range(length)) for j in range(cells))
                assert len(counts) == 2**length and set(counts.values()) == {half_length}
            profiles += 1
    return profiles


if __name__ == '__main__':
    print('L N q cutoffs both_divisible_by_q both_exactly_zero')
    for shift, length in ((0, 120), (2, 240), (7, 480), (11, 120)):
        for row in check_real(shift, length):
            print(shift, length, *row)
    for levels in (9, 10):
        total, failures, ones = check_shells(levels)
        print(f'shells={levels} indices={total} sign_failures={failures} ones={ones}/{total}')
    print(f'exact sampling profiles={check_sampling_profiles()} word lengths=1..6')
