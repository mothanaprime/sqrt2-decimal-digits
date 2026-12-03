"""Certify the moving high-address mesh with rational bounds from integer square roots."""

from math import isqrt


def first_convergent_above(numerator, denominator, threshold):
    prev, cur = 1, 0
    while denominator:
        a, remainder = divmod(numerator, denominator)
        prev, cur = cur, a * cur + prev
        if cur > threshold:
            return cur
        numerator, denominator = denominator, remainder
    raise ValueError("Need more tail digits.")


def certify(t, h):
    scale = 10**h
    threshold = 4 * scale
    guard = 24
    unit = 10**guard
    exponent = t + guard
    true_num = isqrt(2 * 10**(2 * exponent))
    assert true_num**2 < 2 * 10**(2 * exponent) < (true_num + 1)**2

    for j in range((t+2)//3, (2*t)//3-h-2):
        lower = (true_num // (10**(t-j))) % unit
        # The true fractional part lies in [lower/unit, (lower+1)/unit).
        if any(12 * threshold * min(q * lower % unit, (-q * lower) % unit) <=
               unit + 12 * threshold * q for q in range(1, threshold + 1)):
            continue
        count = first_convergent_above(lower, unit, threshold)
        if count >= 12 * threshold:
            continue
        circular = sorted((d * lower) % unit for d in range(1, count+1))
        gaps = [b-a for a, b in zip(circular, circular[1:])]
        gaps.append(unit + circular[0] - circular[-1])
        # Moving each mesh point by at most count/unit can open a gap by at most twice that.
        assert scale * (max(gaps) + 2*count) < unit
        observed = set()
        divisor = 10**exponent
        for d in range(1, count+1):
            k = 10**t + d * 10**j
            first = (scale * k * true_num) // divisor
            last = (scale * k * (true_num+1) - 1) // divisor
            assert first == last
            observed.add(first % scale)
        assert len(observed) == scale
        return j, count
    raise AssertionError("No certified common mesh in the sample interval.")


def certify_seven_side(t, h, j, coefficient, side):
    # floor((sqrt(2) - 7/9) * scale) can be recovered by integer division
    # after taking the square root at nine times the scale.
    k = 10**t + coefficient * 10**j
    unit = 10**h
    scale = k * unit
    assert k % 9 == 1
    assert isqrt(2 * scale**2) % unit == 7 * ((unit - 1) // 9)
    shifted_word = ((isqrt(2 * (9 * scale)**2) - 7 * scale) // 9) % unit
    assert shifted_word == side * ((unit - 1) // 9)


def certify_concentrated_modulus():
    t, first, last = 80, 20, 60
    modulus = 154385025916020543778803
    count = (10**(last - first + 1) - 1) // modulus + 1
    assert count == 647731212315863554
    assert modulus % 2 and modulus % 5
    grid = 10**100
    top = isqrt(2 * (10**t * grid)**2)
    phase = top % grid
    first_phase = (top // 10**(t - first)) % grid
    residue = (modulus * first_phase) % grid
    # Multiplying the one-step error by count - 1 bounds every allowed phase.
    radius = (count - 1) * (min(residue, grid - residue) + modulus)
    assert radius * 10**9 < 526 * grid
    assert 10 * (phase - radius) >= 8 * grid
    assert 10 * (phase + 1 + radius) < 9 * grid
    print(f"t={t}, modulus={modulus}, all {count} corrections give 8")


def count_prime_seven_sides():
    limit = 400000
    sieve = bytearray([1]) * (limit + 1)
    sieve[:2] = bytes(2)
    for d in range(2, isqrt(limit) + 1):
        if sieve[d]:
            sieve[d*d::d] = bytes((limit - d*d) // d + 1)
    counts = [0, 0]
    top, low = 10**700, 9 * 10**234
    for p in range(limit // 2 + 1, limit + 1):
        if not sieve[p]:
            continue
        scale = 1000 * (top + p * low)
        root = isqrt(2 * (9 * scale)**2)
        if root // 9 % 1000 == 777:
            second = (root - 7 * scale) // 9 % 1000
            if second == 0:
                counts[0] += 1
            elif second == 999:
                counts[1] += 1
    assert counts == [2, 11]
    print("200000 < p <= 400000: 2 prime corrections give (777,000), 11 give (777,999).")


if __name__ == "__main__":
    count_prime_seven_sides()
    certify_concentrated_modulus()
    for t, h in ((100, 1), (250, 2), (700, 3)):
        j, v = certify(t, h)
        print(f"t={t}, h={h}, j={j}, {v} positive corrections, all {10**h} words")
    for t, h, j, above, below in ((100, 1, 36, 243, 27),
                                  (250, 2, 85, 171, 3789),
                                  (700, 3, 234, 23715, 7956)):
        certify_seven_side(t, h, j, above, 0)
        certify_seven_side(t, h, j, below, 9)
        print(f"t={t}, h={h}, j={j}, certified both sides of 7/9")
    for prime, side in ((281959, 0), (5531, 9)):
        assert all(prime % divisor for divisor in range(2, isqrt(prime) + 1))
        certify_seven_side(700, 3, 234, 9 * prime, side)
    print("Prime corrections at t=700: 281959 gives (777,000), 5531 gives (777,999).")
