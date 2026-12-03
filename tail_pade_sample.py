"""Exact finite tests for polynomial relations in a moving sqrt(2) digit tail.

F(z) = sum(d[n+i] z^i, i=1..n), with d[1] the first fractional digit.
The columns z^a F^j modulo z^(n+1) for a < D and j <= k test all
relations of z-degree strictly below D. For D = floor((n+1)/(k+1)),
allowing a = D forces a rational dependence by dimension. Full column
rank for a < D modulo one prime proves the exact minimum over Q is D.
Failure of the modular check alone would give no rational upper bound.
"""

from math import isqrt

PRIME = 65537
DEGREES = (1, 2, 3, 5, 8)


def digit_tail(n):
    radicand = 2 * 10**(4*n)
    root = isqrt(radicand)
    assert root*root <= radicand < (root+1)**2
    digits = str(root % 10**n).zfill(n)
    return [0] + list(map(int, digits))


def powers(f, k):
    """Ordinary integer convolution, retaining all coefficients through n."""
    n = len(f)-1
    result = [[1] + [0]*n]
    for _ in range(k):
        prev = result[-1]
        result.append([sum(f[i]*prev[j-i] for i in range(1, j+1))
                       for j in range(n+1)])
    return result


def columns(fs, k, d):
    for f in fs[:k+1]:
        for a in range(d):
            yield [0]*a + f[:len(f)-a]


def rank_mod(cols, p):
    basis = {}
    for col in cols:
        v = [x % p for x in col]
        for i in range(len(v)):
            if v[i] == 0:
                continue
            if i not in basis:
                inv = pow(v[i], -1, p)
                basis[i] = [x*inv % p for x in v[i:]]
                break
            c = v[i]
            v[i:] = [(x-c*y) % p for x, y in zip(v[i:], basis[i])]
    return len(basis)


def main():
    assert all(PRIME % i for i in range(2, isqrt(PRIME)+1))
    print("n k D columns rank_mod_%d" % PRIME)
    for n in (60, 120, 240):
        fs = powers(digit_tail(n), max(DEGREES))
        for k in DEGREES:
            d = (n+1)//(k+1)
            size = (k+1)*d
            assert size <= n+1 < size+k+1
            rank = rank_mod(columns(fs, k, d), PRIME)
            print(n, k, d, size, rank, flush=True)
            if rank != size:
                raise ArithmeticError("insufficient rank to certify the minimum")


if __name__ == '__main__':
    main()
