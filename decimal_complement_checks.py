"""Recompute the complement carries, interval anchors, and Fourier error allowance."""

from fractions import Fraction
from math import isqrt

from sqrt2_prefix_exceptions import MAIN_COEFFICIENT, PUBLISHED_COEFFICIENT, exact_digits


def check_carries(digits):
    length = len(digits)
    block_bytes = 3
    assert 81 * length < 2 ** (8 * block_bytes)
    u = [0, *digits]
    packed = int.from_bytes(b"".join(d.to_bytes(block_bytes, "little") for d in u), "little")
    raw = (packed * packed).to_bytes((2 * length + 1) * block_bytes, "little")
    r = [
        int.from_bytes(raw[s * block_bytes:(s + 1) * block_bytes], "little")
        for s in range(length + 1)
    ]
    for s in range(1, min(400, length) + 1):
        assert r[s] == sum(u[i] * u[s - i] for i in range(1, s))
    carry = -2
    zeros = []
    for s in range(1, length + 1):
        carry = 10 * carry - r[s] + 4 * u[s]
        if carry == 0:
            zeros.append(s)
    assert (zeros, min(r[3:]), sum(digits), carry) == ([1], 80, 225043, 112616)
    print(f"first {length} complement digits: zeros {zeros}, final carry {carry}")


def main():
    digits = [9 - int(c) for c in exact_digits(10, 1060000)]
    check_carries(digits[:50000])
    target = 9 * PUBLISHED_COEFFICIENT
    for n in range(1, 33):
        assert sum(digits[:n]) ** 2 >= target * n
    right = 32
    for n in (32, 1162, 1060000):
        assert n <= right + 1
        total = sum(digits[:n])
        right = total**2 // target
        print(f"length {n}, complement sum {total}, covers through {right}")
    threshold = 2**40
    assert right == 1155952336033 and right >= threshold
    # Upper bound for all normalized losses for N >= threshold under a violation.
    loss = Fraction(195 * 9, 4 * isqrt(threshold)) + Fraction(245, threshold) + Fraction(90, 500000)
    assert loss < 9 * (MAIN_COEFFICIENT - PUBLISHED_COEFFICIENT)
    print("verified the one-per-500000 zero-carry allowance")


if __name__ == "__main__":
    main()
