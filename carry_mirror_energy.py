"""Exact checks of the mirror-energy identities for the two actual phases."""
from math import isqrt

B, D, a, d = 100, 99, 24, 4


def conv(f, h, n):
    return sum(f[k]*h[n-k] for k in range(n+1))


def check(s, n=512):
    # p_j=floor(D B^j X) determines every shifted prefix and every
    # comparison with an outer endpoint. Multiplication by B changes
    # a denominator-D shift by the explicitly subtracted integer.
    p = [isqrt(2*(D*10**s*B**j)**2) for j in range(n+1)]
    def shifted(A, mirror=False):
        pref = [((-t-1 if mirror else t) + A*B**j)//D
                for j, t in enumerate(p)]
        g = [D*pref[0]-A]+[D*(pref[j]-B*pref[j-1]) for j in range(1, n)]
        carry = []
        for j in range(n):
            carry.append(conv(g, g, j)+(B*carry[-1] if j else -2*D**2*10**(2*s)))
        return g, carry
    def diff(mirror):
        rows = [shifted(A, mirror) for A in
                ((D-a-d, D-a, D-a+d) if mirror else (a-d, a, a+d))]
        u,v,w = [c for g,c in rows]
        return rows[1][0], [u[j]-2*v[j]+w[j]-2*d*d*(j+1-B*j) for j in range(n)]
    g,e = diff(False)
    _,ee = diff(True)
    W = [(1 if D-a-d<=t%D<D-a else -1 if D-a<=t%D<D-a+d else 0) for t in p]
    S = list(map(abs,W))
    sw = 0
    last = 0
    exits = 0
    for j in range(n):
        assert ee[j]-e[j] == -2*D*(-D*W[j]+D*D*sw)
        sw += W[j]
        u = D*D*(conv(S,S,j)+conv(W,W,j))-4*d*D*sum(S[:j+1])
        assert 2*e[j] == u-B*last+4*D*conv(g,W,j)
        last = u
        if W[j] and W[j]!=W[j+1]:
            # floor(D B^(j+1) X) tests distance >= d/(BD) exactly.
            outer = D-a-W[j]*d
            dist = p[j+1]-B*(p[j]//D*D+outer)
            assert dist >= d if W[j]>0 else dist < -d
            exits += 1
    print('phase',s,'coefficients',n,'hits',sum(S[:n]),'exits',exits)


if __name__=='__main__':
    for phase in (0,1):
        check(phase)
