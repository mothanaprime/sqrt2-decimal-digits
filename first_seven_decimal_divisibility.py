"""Exact checks for the trailing zeros of the least multiplier giving h sevens."""

from math import isqrt

from sqrt2_seven_first_multiplier import first_multiplier
from sqrt2_seven_scale_extrema import (
    HIGH, INVERSE, LAMBDA, LOW, ONE, Surd, enumerate_segments,
)


def unit_power(exponent):
    power, base = ONE, LAMBDA
    while exponent:
        if exponent % 2:
            power = power * base
        base = base * base
        exponent //= 2
    return power


def valuation(number, prime):
    assert number > 0
    count = 0
    while number % prime == 0:
        count += 1
        number //= prime
    return count


def scan_table():
    power, previous = ONE, INVERSE
    states = set()
    survivors = []
    table = []
    for n in range(24):
        intervals = enumerate_segments(n, power, previous)
        table.append(intervals)
        for arc in intervals:
            vector = power.scaled(arc.winner.a) + previous.scaled(arc.winner.b)
            k, rem = divmod(vector.b, 9)
            assert rem == 0
            states.add((vector.a, k))
            if k % 8 == 0:
                survivors.append((n, arc.left, arc.right, vector))
        power, previous = power * LAMBDA, power
    assert sum(map(len, table)) == 41 and len(states) == 19
    middle = Surd(39202, 27720)
    assert [(n, z) for n, _, _, z in survivors] == (
        [(0, Surd(7))] + [(n, middle) for n in range(9, 15)]
        + [(23, power.scaled(7))]
    )
    assert survivors[0][1:3] == (LOW, HIGH)
    assert survivors[-1][1:3] == (LOW, Surd(4, 14))
    assert middle.a % 2 == 0 and (middle.b // 9) % 16 == 8
    assert power == Surd(768398401, 543339720)
    return table


def winner(table, n, scale):
    power, previous = unit_power(n), unit_power(n-1)
    point = power.scaled(14)
    arcs = [arc for arc in table[n % 24]
            if arc.left.scaled(scale) < point < arc.right.scaled(scale)]
    (arc,) = arcs
    vector = power.scaled(arc.winner.a) + previous.scaled(arc.winner.b)
    return vector.b // 9


def main():
    table = scan_table()
    for h in range(1, 33):
        k, n, _, _ = first_multiplier(h)
        assert k == winner(table, n, 10**h)
    print("41 exact phase intervals, 19 integer seeds, 32 independent first hits")
    for r, m, h, n in [(4, 500, 4593, 12000), (5, 2500, 22966, 59999)]:
        scale = 10**h
        element = unit_power(24*m)
        assert Surd(scale) < element and element.scaled(7) < Surd(16, 9).scaled(scale)
        k = winner(table, n, scale)
        assert k == 7*element.b//9
        assert valuation(k, 2) == 3+valuation(m, 2)
        assert valuation(k, 5) == 1+valuation(m, 5)
        assert min(valuation(k, 2), valuation(k, 5)) == r
        assert isqrt(2*(k*scale)**2) % scale == 7*(scale-1)//9
        print(f"h={h}, m={m}, last zeros={r}, 7 divides multiplier; prefix certified")


if __name__ == "__main__":
    main()
