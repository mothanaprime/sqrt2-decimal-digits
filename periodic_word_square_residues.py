"""Check cyclic square residues and the finite mismatch bound for decimal words."""

from fractions import Fraction
from itertools import product
from math import isqrt


def cyclic_square(word):
    q = 10 ** len(word) - 1
    initial = int(word) ** 2 % q
    r = initial
    total = reconstruction = 0
    for _ in word:
        centered = r if 2 * r < q else r - q
        total += abs(centered)
        r = 10 * r % q
        following = r if 2 * r < q else r - q
        carry, remainder = divmod(10 * centered - following, q)
        assert not remainder and abs(carry) <= 5
        reconstruction = 10 * reconstruction + carry
    assert r == initial and reconstruction % q == initial
    return Fraction(total, len(word) * q)


def check_distance(word, digits):
    p, n = len(word), len(digits)
    k = sum(d != word[i % p] for i, d in enumerate(digits))
    lower = p * cyclic_square(word) * (max(0, n - 2 * p) // p)
    upper = Fraction(20, 9) * k * k + (p + 2) * k + Fraction(1, 3)
    assert lower <= upper


def main():
    # Integer version of (11/10) * 100**(1/100) < 7/6.
    assert 100 * 66**100 < 70**100
    for p in (3, 4, 5):
        for alphabet in ("012345689", "34568"):
            small = zeros = 0
            for letters in product(alphabet, repeat=p):
                value = cyclic_square("".join(letters))
                small += value < Fraction(1, 1100)
                zeros += value == 0
            print(f"p={p}, alphabet={alphabet}: {small}/{len(alphabet)**p} below 1/1100, {zeros} zero")

    for m in (2, 3, 10, 99, 3456):
        n = 256
        scaled_square = m * 10 ** (2 * n)
        root = isqrt(scaled_square)
        assert root**2 <= scaled_square < (root + 1)**2
        digits = str(root)[-n:]
        for word in ("00", "99", "34", "456", "1414", "00001", digits[:8]):
            if m <= 10 ** (2 * len(word)):
                for end in (len(word), 23, 128, n):
                    check_distance(word, digits[:end])
    print("Checked finite mismatch bounds against integer square-root prefixes.")


if __name__ == "__main__":
    main()
