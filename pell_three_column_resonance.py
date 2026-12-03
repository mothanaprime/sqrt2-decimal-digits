"""Exact Pell triple, uniform finite-cell implications, and Fourier constants."""
from fractions import Fraction
from math import isqrt
from digit_residue_states import digits

DIRECTIONS=((1,0),(4,3),(6,5))
K=(1,-5,14)

def rows(N):
    p,q,t=1,0,1
    for n in range(1,N+1):
        t*=10
        while 2*(p*p+2*q*q)-1<25*t:
            p,q=3*p+4*q,2*p+3*q
        out=[]
        for a,b in DIRECTIONS:
            u,v=a*p+2*b*q,a*q+b*p
            assert u*u-2*v*v==a*a-2*b*b
            out.append(Fraction(t*u%v,v))
        yield n,out

def constants():
    v=[18,36,53,67,80,90,96,100]*1
    v+=v[::-1]
    def w(j):
        return sum(a*b for a,b in zip(v,v[j:]))
    a=[50000*(w(abs(j-1))+w(j+1))-95106*w(j) for j in range(17)]
    assert a[0]==271901592 and 2*sum(map(abs,a[1:]))==5436460008
    assert 4894*sum(v)**2==5708361600
    assert 20*a[0]>2*sum(map(abs,a[1:]))
    # cos(pi/10)^2=(5+sqrt(5))/8
    assert (8*95106**2-5*10**10)**2>5*10**20
    assert {i*i%80 for i in range(80)} & set(range(1,18))=={1,4,9,16}

def check(N):
    constants()
    raw=digits(N+10)
    hits=[0]*3
    truth=[0]*3
    for n,r in rows(N):
        z=sum(k*x for k,x in zip(K,r))
        assert (10*z//1)%10==raw[n+2]
        for i,m in enumerate((0,1,3)):
            if n<=m:
                continue
            t=10**m
            a=sum(k*(1000*t*x//1) for k,x in zip(K,r))%1000
            ok=706<=a<=785
            real=raw[n+m+2]==7
            assert not ok or real
            hits[i]+=ok
            truth[i]+=real
    print('rows',N,'depths 0,1,3','certified',hits,'actual',truth)
if __name__=='__main__':
    import sys
    check(int(sys.argv[1]) if len(sys.argv)>1 else 3000)
