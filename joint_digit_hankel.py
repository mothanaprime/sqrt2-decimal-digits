"""Certify joint rational recurrence orders by ranks modulo a prime."""
from math import isqrt


def rank(rows, p=1000000007):
    pivots = {}
    for row in rows:
        for j in range(len(row)):
            a = row[j]
            if not a:
                continue
            if j not in pivots:
                inv = pow(a, -1, p)
                pivots[j] = [b*inv % p for b in row]
                break
            row = [(b-a*c) % p for b, c in zip(row, pivots[j])]
    return len(pivots)


def check(n, starts):
    length = max(starts)+n
    digits = list(map(int, str(isqrt(2*10**(2*length)))[1:]))
    def positions(order):
        return sorted({i for start in starts for i in range(start, start+n-order)})
    r = next(j for j in range(n+1) if len(positions(j)) <= j)
    def rows(order, width):
        return [digits[i:i+width] for i in positions(order)]
    low = rank(rows(r-1, r))
    high = rank(rows(r, r))
    assert low == r and high == len(positions(r))
    print(n, starts, r, low, high)


if __name__ == "__main__":
    for n in (48, 90, 120):
        for t in (2, 3, 4):
            check(n, [i*n for i in range(t)])
    check(120, [101, 700, 1001])
    for gap in (10, 20, 30, 40, 50):
        check(120, [0, gap])
