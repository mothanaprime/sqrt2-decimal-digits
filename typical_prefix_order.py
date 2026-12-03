"""Exact finite checks. The test range 10n is independent of the asymptotic cutoff."""
from math import gcd, isqrt


def strip(d):
    for p in (2,5):
        while d%p == 0:
            d //= p
    return d


def check(n):
    T = 10**n
    P = isqrt(2*T*T)
    worst = (0,)
    closest = (10**200,)
    for c in range(-2,3):
        D = P+c
        q = strip(D)
        z = 1
        for h in range(1,10*n+1):
            z = 10*z%D
            assert z%q != 1
            for a in range(1,10):
                if h>=n:
                    r = a*z%D
                    closest = min(closest,(min(r,D-r),c,h,a))
                for b in range(-9,10):
                    if b:
                        worst = max(worst,(gcd(q,a*z-b),c,h,a,b))
            if h>=n:
                e,s = next((e,(e-h)%n) for e in (n//4,3*n//4)
                           if n<=5*((e-h)%n)<=4*n)
                d=(h+s-e)//n-1
                assert h+s==(d+1)*n+e and d>=0
                v=q//gcd(q,z-1)
                if 10**s%(D//q)==0:
                    assert (v*10**s*(10**h-1))%D==0
    r,c,h,a=closest
    print(n,'max gcd, c,h,a,b',worst,'min numerator, D, h,a',r,P+c,h,a)


if __name__=='__main__':
    for n in (20,40,80):
        check(n)
