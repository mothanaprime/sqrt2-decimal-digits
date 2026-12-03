"""Longest shared decimal prefix of powers of two actual sqrt(2) tails."""
from math import isqrt


def words(tail, scale, places, degree):
    result = []
    for a in range(1, degree + 1):
        den = scale**a
        low = tail**a * 10**places // den
        high = ((tail + 1)**a * 10**places - 1) // den
        if low != high:
            raise ArithmeticError("Increase guard precision")
        result.append(str(low).zfill(places))
    return result


def main(limit=10000, degree=8, places=80, guard=120):
    scale = 10**guard
    digits = isqrt(2 * 10**(2 * (2 * limit + guard)))
    # At descending n, left and right end guard places after n and 2n.
    left, right = digits // 10**limit, digits
    best, hits = -1, []
    for n in range(limit, 0, -1):
        x = words(left % scale, scale, places, degree)
        y = words(right % scale, scale, places, degree)
        for a, u in enumerate(x, 1):
            for b, v in enumerate(y, 1):
                h = next(i for i in range(places) if u[i] != v[i])
                if h > best:
                    best, hits = h, []
                if h == best:
                    hits.append((n, a, b, u[:h+1], v[:h+1]))
        left //= 10
        right //= 100
    print(limit * degree**2, best, len(hits), hits[:4])


if __name__ == "__main__":
    main()
