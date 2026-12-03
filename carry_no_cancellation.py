"""Exact finite arithmetic for carry-no-cancellation.md."""
from fractions import Fraction
from math import isqrt
from decimal import Decimal

def counts(s,n):
    # floor(99*100^(n-1)*10^s*sqrt(2)), with an integer part then n-1 blocks.
    scale=99*10**s*100**(n-1)
    v=isqrt(2*scale*scale)
    digits=str(Decimal(v))
    cut=len(digits)-2*(n-1)
    r=int(digits[:cut])%99
    lo=hi=0
    for i in range(n):
        if i:
            j=cut+2*(i-1)
            r=(r+int(digits[j:j+2]))%99
        lo+=71<=r<75
        hi+=75<=r<79
        if i<300:
            assert r==isqrt(2*(99*10**s*100**i)**2)%99
    return lo,hi

if __name__=='__main__':
    tower=sum(14*91**j*(Fraction(1,100**(j+1))-Fraction(4,100**12-1)) for j in range(11))
    assert tower>Fraction(10021,10000)
    print('return sum',tower)
    for n in (10000,500000):
        for s in range(2):
            lo,hi=counts(s,n)
            print('blocks, phase, lower, upper, recurrent bound',n,s,lo,hi,2*99**2*(4*(lo+hi)+1),flush=True)
