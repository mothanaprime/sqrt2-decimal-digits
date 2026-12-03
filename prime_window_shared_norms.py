"""Check the common norm construction on all even 2,5-smooth g <= 10 N.

No decimal prime hits are assumed. All continued fractions, factorizations
and coprimality checks below use integer arithmetic.
"""
import argparse
from math import gcd, isqrt


def primes_through(limit):
    sieve = bytearray([1]) * (limit + 1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes(len(range(p*p, limit+1, p)))
    return [p for p, is_prime in enumerate(sieve) if is_prime]


def shared_norm(n, g):
    if g >= n:
        return 4
    limit = isqrt(n // g)
    radicand = 2*g*g
    base = isqrt(radicand)
    shift, divisor = 0, 2
    prev_x, x, prev_y, y = 0, 1, 1, 0
    while True:
        digit = (base + shift) // divisor
        next_y = digit*y + prev_y
        if next_y > limit:
            break
        prev_x, x = x, digit*x + prev_x
        prev_y, y = y, next_y
        shift = digit*divisor - shift
        divisor = (radicand - shift*shift) // divisor
    assert gcd(x, y) == 1 and y > 0
    # |2x - g*y*sqrt(2)| <= 2/limit; compare both sides by squaring.
    target = 2*(g*y*limit)**2
    assert max(0, 2*x*limit-2)**2 <= target <= (2*x*limit+2)**2
    value = 4*x*x - 2*(g*y)**2
    assert value and value % 3
    return value


def distinct_factors(value, primes):
    value = abs(value)
    for p in primes:
        if p*p > value:
            break
        if value % p == 0:
            yield p
            while value % p == 0:
                value //= p
    if value > 1:
        yield value


def summarize(k):
    if k < 1:
        raise ValueError("k must be a positive integer")
    n = 10**k
    horizon = isqrt(n)
    r = 1
    while (r+1)**10 <= n:
        r += 1
    norms = []
    two_part = 2
    while two_part <= 10*n:
        g = two_part
        while g <= 10*n:
            norms.append(shared_norm(n, g))
            g *= 5
        two_part *= 2
    primes = primes_through(max(horizon//r, isqrt(max(map(abs, norms)))))
    candidates = [q for q in primes if horizon//(2*r) < q <= horizon//r]
    divisors = {p for value in set(norms) for p in distinct_factors(value, primes)}
    # Removing these q certifies every t simultaneously, including t beyond r.
    excluded = [q for q in candidates if any(p == q or (p-1) % q == 0 for p in divisors)]
    return len(norms), len(candidates), excluded


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("k", type=int, nargs="*", default=[6, 8, 10, 12])
    for k in parser.parse_args().k:
        conductors, candidates, excluded = summarize(k)
        print(f"k={k} conductors={conductors} candidates={candidates} "
              f"excluded={excluded} certified={candidates-len(excluded)}")
