"""An integer lower bound for each individual decimal digit, using unnamed bins."""
from collections import Counter
from math import isqrt


def rows(start, end):
    # (3+2 sqrt(2))^j = p+q sqrt(2)
    p,q = 1,0
    t,n = 1,0
    for j in range(1,end+1):
        p,q = 3*p+4*q,2*p+3*q
        while t<=2*p*q:
            t *= 10
            n += 1
        if j>=start:
            yield p,q,t,n


def score(start,end,M=24,D=1200,verify=False):
    # X is the residue bin, Y the phase cell. Error < 1/D.
    # Usable arc length .1-1/M-1/D. Drop one further cell for rounding.
    L = D//10 - (D+M-1)//M - 2
    assert L>0
    tab = [[0]*D for _ in range(M)]
    ix = []
    for p,q,t,n in rows(start,end):
        assert p*p-2*q*q==1 and 10*D<p*p
        assert not ix or n+1>ix[-1]
        ix.append(n+1)
        x = M*((t%q)*p%q)//q
        y = (D*t//(2*p*q))%D
        tab[x][y] += 1
    scores = []
    for a in tab:
        window = best = sum(a[:L])
        for j in range(D-1):
            window += a[(j+L)%D]-a[j]
            best = min(best,window)
        scores.append(best)
    total = sum(scores)
    print(start,end,ix[0],ix[-1],L,total,scores)
    if verify:
        s = str(isqrt(2*10**(2*ix[-1])))[1:]
        c = Counter(s[j-1] for j in ix)
        assert all(c[str(i)]>=total for i in range(10))
        print([c[str(i)] for i in range(10)])
    return total


if __name__=='__main__':
    import sys
    if hasattr(sys,'set_int_max_str_digits'):
        sys.set_int_max_str_digits(0)
    score(10,1009,verify=True)
    score(1010,4009,verify=True)
