"""Certify one Padé minimum simultaneously over the complex projective line.

Replace each occurrence of 7 by t. Infinity keeps only its 0/1 mask.
Two homogeneous maximal minors with nonzero resultant mod p have no common
projective zero over C. No floating arithmetic or algebra packages needed.
"""
from tail_pade_sample import digit_tail, powers, columns, PRIME as p


def det(a):
    out = 1
    for i in range(len(a)):
        j = next((j for j in range(i, len(a)) if a[j][i] % p), None)
        if j is None:
            return 0
        if j != i:
            a[i], a[j] = a[j], a[i]
            out = -out
        row = a[i]
        out = out * row[i] % p
        inv = pow(row[i], -1, p)
        for j in range(i+1, len(a)):
            factor = a[j][i] * inv % p
            if factor:
                a[j][i:] = [(u-factor*v) % p for u, v in zip(a[j][i:], row[i:])]
    return out


def interpolate(values):
    # Newton forward differences and binomial polynomials
    f = [0] * len(values)
    b = [1]
    for i in range(len(f)):
        for j, x in enumerate(b):
            f[j] = (f[j] + values[0]*x) % p
        b = [((y-i*x)*pow(i+1, -1, p)) % p
             for x, y in zip(b+[0], [0]+b)]
        values = [(y-x) % p for x, y in zip(values, values[1:])]
    return f


def trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def coprime(f, g):
    f, g = trim(f[:]), trim(g[:])
    while g:
        while len(f) >= len(g):
            c = f[-1]*pow(g[-1], -1, p) % p
            for i, v in enumerate(reversed(g)):
                f[-1-i] = (f[-1-i]-v*c) % p
            trim(f)
        f, g = g, f
    return len(f) == 1


def certify(n, k):
    d = (n+1)//(k+1)
    degree = d*k*(k+1)//2
    assert n+1 > d*(k+1) and degree+1 < p
    digits = digit_tail(n)

    def minors(t):
        f = ([int(a == 7) for a in digits] if t is None else
             [a if a != 7 else t for a in digits])
        cols = list(columns(powers(f, k)[1:], k-1, d))
        # First d rows already pivot on 1,z,...,z^(d-1).
        rows = list(zip(*cols))[d:]
        return [det([list(r) for r in rows[start:start+k*d]]) for start in [0, 1]]

    f, g = map(interpolate, zip(*[minors(t) for t in range(degree+1)]))
    assert [f[-1], g[-1]] == minors(None)
    assert (f[-1] or g[-1]) and coprime(f, g)
    print(f'n={n}, k={k}, D={d}, degree={degree}, infinity={f[-1],g[-1]}, gcd=1',
          flush=True)


if __name__ == '__main__':
    assert all(p % i for i in range(2, int(p**.5)+1))
    for n, k in [(60,1),(60,2),(60,3),(120,1),(120,2),(120,3)]:
        certify(n, k)
