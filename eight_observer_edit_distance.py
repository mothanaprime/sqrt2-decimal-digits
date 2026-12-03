"""Finite checks and exact distance to reports avoiding 7 inside a window."""
import argparse
from collections import defaultdict
from functools import lru_cache

from hidden_seven_observers import LABELS


def seven(cell):
    return 707 <= cell < 808


def report(phase, cell):
    return sum(1 << i for i, r in enumerate(LABELS)
               if seven((cell + 10 ** (phase + 1) * r) % 1010))


TABLE = [[report(h, c) for c in range(1010)] for h in range(4)]


def check_last_two():
    for h in range(4):
        possible = defaultdict(set)
        for cell in range(1010):
            for digit in range(10):
                nxt = (10 * cell + digit) % 1010
                key = TABLE[h][cell], TABLE[(h + 1) % 4][nxt]
                possible[key].add(2 * seven(cell) + seven(nxt))
        for bits in possible.values():
            assert all(3 - b not in bits for b in bits)


def check_edits():
    def triple(h, c):
        return tuple(TABLE[(h + i) % 4][c // scale % 1010]
                     for i, scale in enumerate((100, 10, 1)))

    def cost(h, c, other):
        early = abs(c // 1000 - other // 1000)
        return early + sum(a != b for a, b in zip(triple(h, c), triple(h, other)))

    for h in range(4):
        for c in range(101000):
            if c // 101 % 10 == 7:
                assert min(cost(h, c, c - 101), cost(h, c, c + 101)) <= 2


@lru_cache(maxsize=4096)
def step(h, observed, costs):
    # Entry state floor(101*x), exit state c mod 101. Keep the minimum
    # over every realization. Normalize to reuse identical subproblems.
    out = [None] * 101
    for c, actual in enumerate(TABLE[h]):
        before = costs[c // 10]
        if seven(c) or before is None:
            continue
        val = before + (actual != observed)
        dest = c % 101
        if out[dest] is None or val < out[dest]:
            out[dest] = val
    offset = min(x for x in out if x is not None)
    return offset, tuple(None if x is None else x - offset for x in out)


def distance(reports, start=0):
    cost = 0
    states = (0,) * 101
    for j, item in enumerate(reports, start):
        offset, states = step(j % 4, item, states)
        cost += offset
    return cost


def periodic(word):
    denominator = 10 ** len(word) - 1
    numerator = int(word)
    result = []
    for j in range(len(word)):
        result.append(TABLE[j % 4][1010 * numerator // denominator])
        numerator = 10 * numerator % denominator
    return result


def sample():
    from gmpy2 import isqrt, mpz
    start, end = 1_000_000, 2_000_000
    square = 2 * (101 * mpz(10) ** end) ** 2
    root = isqrt(square)
    assert root ** 2 <= square < (root + 1) ** 2
    digits = root.digits()
    state = int(digits[:3]) % 101
    truth = 0
    reports = []
    for j, digit in enumerate(digits[3:]):
        cell = 10 * state + int(digit)
        state = cell % 101
        if j >= start:
            reports.append(TABLE[j % 4][cell])
            truth += seven(cell)
    result = distance(reports, start)
    print(len(reports), truth, result)
    assert (len(reports), truth, result) == (end - start, 99970, 97290)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--sample', action='store_true', help='requires gmpy2')
    args = parser.parse_args()
    check_last_two()
    check_edits()
    assert periodic('2038') == [16, 24, 32, 64]
    assert periodic('7037') == [1, 24, 32, 64]
    assert distance(periodic('33275112')[:4]) == 2
    print('Two-column ambiguity, single edits and sharp examples verified.')
    if args.sample:
        sample()
