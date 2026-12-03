"""Evaluate the large-lag automatic target and check witnesses without expanding it."""

from math import isqrt, prod
from random import Random


U, V = "0802765191", "4621857000"


def color_primes():
    primes = []
    n = 23
    while len(primes) < 90:
        if all(n % k for k in range(2, isqrt(n) + 1)):
            primes.append(n)
        n += 1
    return dict(zip(range(10, 100), primes))


PERIODS = color_primes()
Q = 11 * prod(list(PERIODS.values())[-8:])
C = 9 * (2 * Q + 12)
D = 101 * C


def cell(n):
    digits = str(n)
    color = int(digits[:2])
    stop = (color + 1) * 10 ** (len(digits) - 2)
    return color, stop


def digit(n):
    if n <= C:
        return (U + "5")[n % 11]
    color, _ = cell(n)
    i = n % PERIODS[color]
    return (U + "5" + V + "5")[i] if i < 22 else "5"


def longest_cell(d, left, stop):
    cuts = {left, stop}
    for i in range(1, 9):
        _, edge = cell(i * d + left)
        if edge < i * d + stop:
            cuts.add(edge - i * d)
            assert cell(edge)[1] >= i * d + stop
    cuts = sorted(cuts)
    return max(zip(cuts, cuts[1:]), key=lambda gap: gap[1] - gap[0])


def progression(d, left, stop, prefix):
    """First start, common difference and number of entire guarded witnesses."""
    r, p = 0, 1
    for i in range(9):
        n = i * d + left
        if i == 0 and prefix:
            mod = 11
        else:
            c, edge = cell(n)
            assert edge >= i * d + stop
            mod = PERIODS[c]
        residue = (11 * (i % 2) - i * d) % mod
        r += p * (((residue - r) * pow(p, -1, mod)) % mod)
        p *= mod
    first = left + (r - left) % p
    count = (stop - 11 - first) // p + 1
    assert count >= 1
    return first, p, count


def read_witness(d, s):
    for i in range(9):
        n = i * d + s
        actual = "".join(digit(n + j) for j in range(11))
        assert actual == (V if i % 2 else U) + "5", (d, i, s, actual)


def bulk(d, h):
    t = 10 ** (len(str(h // 10000)) - 1)
    assert h < 100000 * t and 10000 * t <= h <= d and 10 * t > C
    occupied = {cell(i * d + s)[0]
                for i in range(1, 9) for s in (10 * t, 27 * t - 1)}
    a = next(a for a in range(10, 27) if a not in occupied)
    left, stop = longest_cell(d, a * t, (a + 1) * t)
    first, step, count = progression(d, left, stop, False)
    assert count * 18 * 100000 * prod(list(PERIODS.values())[-9:]) >= h
    for j in {0, 1, count // 2, count - 1}:
        assert j < count
        read_witness(d, first + j * step)
    return count


def main():
    rng = Random(39251)
    lags = {D, D + 1, 10**60, 10**110 + 1}
    scale = 10 ** (len(str(D)) + 1)
    for a in range(10, 100):
        for i in range(1, 9):
            # Put a true decimal color switch at the start, middle or end.
            for shift in (1, C // 2, C):
                lags.add((a * scale - shift) // i)
    lags.update(rng.randrange(D, D ** 3) for _ in range(200))
    for d in lags:
        left, stop = longest_cell(d, 1, C + 1)
        assert stop - left >= 2 * Q + 12
        s, _, _ = progression(d, left, stop, True)
        read_witness(d, s)
        assert s + 10 <= C
    count = 0
    for j in range(200):
        h = rng.randrange(10**45, 10**70)
        d = h if j % 2 == 0 else rng.randrange(h, h**2)
        count += bulk(d, h)
    print(f"large lags {len(lags)}; bulk intervals 200; C={C}; D={D}")
    print(f"total certified disjoint groups over bulk cases {count}")
    left, stop = longest_cell(D, 1, C + 1)
    print(f"first witness for d=D in chosen stable interval: s={progression(D, left, stop, True)[0]}")


if __name__ == "__main__":
    main()
