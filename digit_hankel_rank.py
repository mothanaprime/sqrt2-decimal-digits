"""Exact certificates for Q-linear complexity of prefixes of sqrt(2).

Let d[0] be the first fractional digit. H_j = (d[u+v])_{0<=u,v<j}.
If all H_j through j=m are nonsingular modulo one prime, they are
nonsingular over Q. For N=2j-1 or 2j, a recurrence of order <j would
make H_j singular. Conversely the j or j-1 equations for an order-j
recurrence can be solved over Q: the first j or j-1 columns of the
system give H_j or H_{j-1}, respectively (H_0 has determinant 1).
Thus L_Q(N)=ceil(N/2) simultaneously through N=2m.

Cross-check every length using Berlekamp-Massey over a second prime
and the first 100 integer determinants by fraction-free elimination.
Only the first-prime minors are needed to prove the rational assertion.
"""

from math import isqrt

P, Q = 1_000_000_007, 998_244_353


def digits(count):
    square = 2 * 10**(2 * count)
    z = isqrt(square)
    assert z*z <= square < (z+1)**2
    s = str(z)
    assert len(s) == count + 1 and s[0] == '1'
    return list(map(int, s[1:]))


def leading_mod(d, m, p):
    # Store the symmetric matrix's lower triangle. No row swaps.
    a = [d[i:2*i+1] for i in range(m)]
    det = 1
    for k in range(m):
        pivot = a[k][k]
        assert pivot, ('zero modular minor', k+1)
        det = det * pivot % p
        yield det
        inv = pow(pivot, -1, p)
        col = [0]*k + [row[k] for row in a[k:]]
        for i in range(k+1, m):
            t = col[i] * inv % p
            row = a[i]
            for j in range(k+1, i+1):
                row[j] = (row[j] - t * col[j]) % p


def leading_integer(d, m):
    # Bareiss elimination on the full matrix.
    a = [d[i:i+m] for i in range(m)]
    old = 1
    for k in range(m):
        pivot = a[k][k]
        assert pivot
        yield pivot
        for row in a[k+1:]:
            for j in range(k+1, m):
                row[j], rem = divmod(pivot * row[j] - row[k] * a[k][j], old)
                assert rem == 0
        old = pivot


def bm(d, p):
    # C[0]=1, discrepancy at n is sum_i C[i] d[n-i].
    c, b = [1], [1]
    length, shift, prev = 0, 1, 1
    for n, x in enumerate(d):
        delta = (x + sum(c[i]*d[n-i] for i in range(1, len(c)))) % p
        if delta:
            factor = delta * pow(prev, -1, p) % p
            old = c[:]
            c.extend([0] * (len(b)+shift-len(c)))
            for i, bi in enumerate(b):
                c[i+shift] = (c[i+shift] - factor*bi) % p
            if 2*length <= n:
                length, b, prev, shift = n+1-length, old, delta, 0
        shift += 1
        yield length


def main():
    for p in (P, Q):
        assert all(p % j for j in range(2, isqrt(p)+1))
    m = 500
    d = digits(2*m)
    mod = list(leading_mod(d, m, P))
    integer = list(leading_integer(d, 100))
    assert [v % P for v in integer] == mod[:100]
    assert list(bm(d, Q)) == [(n+1)//2 for n in range(1, 2*m+1)]
    print('j   det(H_j) mod', P)
    for j in (1, 2, 3, 5, 10, 20, 50, 100, 200, 500):
        print(j, mod[j-1])
    print('det(H_100) =', integer[-1])
    print('All 500 leading minors nonzero. L_Q(N)=ceil(N/2) for 1<=N<=1000.')
    print('Checked 100 full integer determinants. Checked 1000 BM lengths modulo', Q)


if __name__ == '__main__':
    main()
