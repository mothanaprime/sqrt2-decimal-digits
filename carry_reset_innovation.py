"""Rigorous lower bound for every finite completion of the first million W.
All arithmetic used for certification is integral. See carry-reset-innovation.md.
"""
from math import isqrt
import sys

A = 1 << 100
M = 45_000
N = 1_000_000
Q = 1 << 20

def first():
    if hasattr(sys, 'set_int_max_str_digits'):
        sys.set_int_max_str_digits(0)
    t = 2 * 10**(2*N+2)
    p = isqrt(t)
    assert p*p < t < (p+1)**2
    s = str(p)[1:]
    assert len(s) == N+1
    a = [0]*Q
    power = A
    k = w = 0
    for j in range(N):
        if s[j] == '7':
            sign = 1 if s[j+1] < '5' else -1
            a[j] = sign*power
            k += 1
            w += sign
        power = power*(M-1)//M
    assert (k,w) == (100008,156)
    assert 10**5*M*(power+N) < 2*A  # tail < .00002
    return a

def fft(a):
    """Decimation in time with integer fixed-point butterfly and root powers."""
    b = [0]*Q
    j = 0
    for i in range(1,Q):
        bit = Q//2
        while j & bit:
            j ^= bit
            bit //= 2
        j ^= bit
        if i < j:
            a[i],a[j] = a[j],a[i]
    c,s = -A,0
    h = 1
    while h < Q:
        u,v = A,0
        for j in range(h):
            for i in range(j,Q,2*h):
                x,y = a[i+h],b[i+h]
                p,t = (x*u-y*v)//A,(x*v+y*u)//A
                a[i+h],b[i+h] = a[i]-p,b[i]-t
                a[i],b[i] = a[i]+p,b[i]+t
            u,v = (u*c-v*s)//A,(u*s+v*c)//A
        h *= 2
        c,s = isqrt(A*(A+c)//2),isqrt(A*(A-c)//2)
    return zip(a,b)

def product(a):
    while len(a)>1:
        a = [a[i]*a[i+1] for i in range(0,len(a),2)]
    return a[0]

if __name__ == '__main__':
    low = [(10_000*isqrt(x*x+y*y))//A - 1 for x,y in fft(first())]
    print('minimum lower numerator',min(low),flush=True)
    assert min(low)>0
    total = product(low)
    for k in (34,35,36,37):
        print(k, total > (10_000*k)**Q, flush=True)
    assert total > (10_000*35)**Q
    assert 35**1000 > (2*M)*34**999
