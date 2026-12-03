"""Exact gap tests in Z[sqrt(2)] and the first one-digit-short counterexample."""
from functools import cmp_to_key
from math import isqrt
from folded_field_check import hits


def cmp(x,y):
    a,b = x[0]-y[0], x[1]-y[1]
    if a*b >= 0:
        return (a+b>0)-(a+b<0)
    return ((a>0)-(a<0)) * ((a*a>2*b*b)-(a*a<2*b*b))


def mul(x,y):
    a,b=x
    c,d=y
    return a*c+2*b*d,a*d+b*c


def gaps(k):
    x=(1,0)
    points=[]
    for _ in range(k):
        points.append(x)
        x=mul(x,(10,0))
        while cmp(x,(1,1))>=0:
            x=mul(x,(-1,1))
        assert cmp(x,(1,0))>=0
    points.sort(key=cmp_to_key(cmp))
    return list(zip(points,points[1:]+[(1,1)]))


def good(n):
    p,q=1,1
    T=10**n
    while p+q<=4*T:
        p,q=p+2*q,p+q
    # |p-q sqrt(2)|=1/(p+q sqrt(2)).
    return cmp((p,q),(5*T,0))<0


def check():
    assert all(cmp(mul(y,(83,0)),mul(x,(88,0)))<0 for x,y in gaps(18))
    # Full limiting arc has ratio 5*(1+sqrt(2))/(8*sqrt(2)).
    assert any(cmp(mul(y,(0,8)),mul(x,(5,5)))>0 for x,y in gaps(17))
    s=str(isqrt(2*10**58))[1:]
    bad=[]
    for n in range(1,15):
        w=s[n:2*n+1]
        if '7' in w and all(hits(n,w.replace('7',d)) for d in '68'):
            bad.append(n)
    assert bad==[14]
    for v,d in zip((-80413789017356,-19300007291709),'68'):
        assert -10**14<v<=10**14
        assert (-isqrt(2*(v*10**15)**2)-1)%10**15==int(s[14:29].replace('7',d))
    print('first false positive for joint fit',bad)
    print('Pell-certified starts through 100:',[n for n in range(1,101) if good(n)])


if __name__=='__main__':
    check()
