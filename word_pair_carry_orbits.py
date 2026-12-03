"""Exact residue, real square-root row, and neighboring-background checks."""

from fractions import Fraction
from math import gcd, isqrt, lcm


def parameters(base, background):
    head = Fraction(background, base - 1)
    p, q = head.as_integer_ratio()
    r = -(p * p) * pow(2, -1, q) % q
    g = gcd((base - 1) // q, q)
    return p, q, r, g


def check_permutation(base, c):
    _, q, r, g = parameters(base, c)
    period = q // g
    seeds = {r + q * j for j in range(q)}
    smallest = None
    orbits = 0
    while seeds:
        x = next(iter(seeds))
        path = [x]
        y = base * x % q**2
        while y != x:
            path.append(y)
            y = base * y % q**2
        j = ((x - r) // q) % g
        assert sorted(path) == [r + q * (j + g * i) for i in range(period)]
        seeds.difference_update(path)
        mean = Fraction(sum(path), q**2 * period)
        smallest = mean if smallest is None else min(mean, smallest)
        orbits += 1
    assert orbits == g
    assert smallest == Fraction(r, q**2) + Fraction(q - g, 2 * q)
    return orbits


def check_root(base, c, length=36):
    p, q, r, _ = parameters(base, c)
    n = isqrt(2 * base ** (2 * length))
    digits = []
    for _ in range(length):
        n, value = divmod(n, base)
        digits.append(value)
    v = [0] + [value - c for value in reversed(digits)]
    head = q * n + p
    tail = 2 * q**2 - head**2
    modulus = 2 * q**2
    for j in range(1, length + 1):
        old_tail = tail
        row = sum(v[i] * v[j - i] for i in range(1, j))
        tail = base * tail - q**2 * row - 2 * q * head * v[j]
        assert tail % q == -(p**2) % q
        if j % 2 or v[j // 2] % 2 == 0:
            assert tail % 2 == 0 and (tail // 2) % q == r
        if v[j] == 0 and (j % 2 or v[j // 2] == 0):
            assert (base * old_tail - tail) % modulus == 0
    return length


def check_neighbors(base):
    m = base - 1
    for t in range(base):
        choices = [c for c in (t - 1, t + 1) if 0 < c < m]
        periods = []
        for c in choices:
            _, q, _, g = parameters(base, c)
            periods.append(q // g)
        assert lcm(*periods) == m and max(periods)**2 >= m
        if m % 9 == 0:
            assert max(periods) >= 9
    return base


def check_gauge_lattice():
    checks = 0
    for period in (*range(1, 46, 2), 111, 999):
        for penalty in {Fraction(1), Fraction(5, 3), Fraction(8), Fraction(max(1, period - 1))}:
            corner = penalty / (1 + penalty)
            remainder = (period * corner) % 1
            bound = (corner / 2 -
                     (1 + penalty) * remainder * (1 - remainder) / (2 * period**2))
            for offset in (0, Fraction(1, 7), Fraction(1, 2), Fraction(6, 7), 1):
                phases = [(j + Fraction(offset)) / period for j in range(period)]
                mean = sum(min(x, penalty * (1 - x)) for x in phases) / period
                assert mean >= bound
                if offset in (0, 1) or remainder == 0:
                    assert mean == bound
                checks += 1
    return checks


def main():
    samples = [(base, c) for base in sorted(set(range(4, 110, 2)) | {1000})
               for c in range(1, base - 1)]
    cycles = sum(check_permutation(base, c) for base, c in samples)
    rows = sum(check_root(base, c) for base, c in samples)
    targets = sum(check_neighbors(base) for base in (10, 100, 1000, 10000))
    p, q, r, g = parameters(1000, 888)
    assert (p, q, r, g) == (8, 9, 4, 3)
    assert 2 * 999 * (Fraction(r, q**2) + Fraction(q-g, 2*q)) == Fraction(2294, 3)
    print(f"{len(samples)} backgrounds, {cycles} cycles, {rows} exact square-root rows, "
          f"{targets} neighboring-target checks, {check_gauge_lattice()} finite gauge means")


if __name__ == "__main__":
    main()
