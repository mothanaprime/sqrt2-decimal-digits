"""First twelve sqrt(2) prefixes: ordinary order and shortest signed triple.

A witness (j, i, a, b) means 10**j + a*10**i + b = 0 modulo q,
where 0 <= i <= j and a,b are signs. Repetitions are allowed. An odd
number of signed decimal powers cannot sum to zero over the integers:
factor out the lowest power, then check the units digit (if two lowest
terms cancel, a single nonzero term remains).
"""

from math import isqrt


def prime_divisors(n):
    p = 2
    while p*p <= n:
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
        p = 3 if p == 2 else p + 2
    if n > 1:
        yield n


def order(q):
    h = q
    for p in prime_divisors(q):
        h = h // p * (p - 1)
    for p in prime_divisors(h):
        while h % p == 0 and pow(10, h//p, q) == 1:
            h //= p
    assert pow(10, h, q) == 1
    assert all(pow(10, h//p, q) != 1 for p in prime_divisors(h))
    return h


def local_obstruction(q):
    # A failed test modulo any divisor rules out all spans modulo q.
    # Include the mixed divisor needed for n=11. Its orbit has only 66 terms.
    divisors = []
    for p in prime_divisors(q):
        d = p
        while q % d == 0 and d <= 1000:
            divisors.append(d)
            d *= p
    if q % (7*23*67) == 0:
        divisors.append(7*23*67)
    for d in divisors:
        orbit = {1}
        r = 10 % d
        while r != 1:
            orbit.add(r)
            r = 10*r % d
        if all((-a*x-b) % d not in orbit for x in orbit
               for a in (-1, 1) for b in (-1, 1)):
            return d
    return None


def shortest(q, h):
    # Loop over spans, keeping all middle powers through the current one.
    # If a triple exists, reducing both exponents modulo h and reordering
    # gives one of span < h. We stop as soon as a witness is found.
    signs = [(1, 1)] if q % 3 == 0 else [
        (a, b) for a in (-1, 1) for b in (-1, 1)
    ]
    earlier = {}
    power = 1
    for j in range(h):
        earlier[power] = j
        for a, b in signs:
            i = earlier.get((-a*(power+b)) % q)
            if i is not None:
                assert (pow(10, j, q) + a*pow(10, i, q) + b) % q == 0
                return j, i, a, b
        power = 10*power % q
    return None


def main():
    print("n q ord triple(j,i,a,b) or obstruction")
    for n in range(1, 13):
        q = isqrt(2*10**(2*n))
        for p in (2, 5):
            while q % p == 0:
                q //= p
        h = order(q)
        d = local_obstruction(q)
        if d is not None:
            result = f"none modulo {d}"
        else:
            result = shortest(q, h) or "none over full period"
        print(n, q, h, result)


if __name__ == "__main__":
    main()
