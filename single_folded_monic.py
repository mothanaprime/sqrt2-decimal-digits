"""Exact integer checks for the single folded monic test, indexed by skipped digits."""
from math import isqrt
from digit_residue_states import digits

def extra(i):
    # ceil(log10(1/||2*10^i sqrt(2)||)), using strict irrational endpoints
    m = isqrt(8*10**(2*i))
    j = 0
    while True:
        t = 10**j
        v = 8*10**(2*i)*t*t
        if (m*t+1)**2 < v < ((m+1)*t-1)**2:
            return j
        j += 1

def sample(n=1000):
    w = [extra(i) for i in range(n+3)]
    sizes = [i+5+max(w[i:i+2]) for i in range(n+2)]
    a = digits(max(i+h for i,h in enumerate(sizes)))
    bad = set()
    prefix = 1
    for i in range(1,n+2):
        prefix = 10*prefix+a[i]
        h = sizes[i]
        block = a[i+1:i+1+h]
        p = int(''.join(str(6 if d==7 else d) for d in block))
        t = 10**h
        r = (p*p+2*prefix*p*t)%(t*t)
        if min(r,t*t-r)>4*10**i*t:
            assert 7 in block
            bad.add(i)
    hits = [i for i in range(1,n+1) if a[i+1]==7]
    assert all(i in bad or i+1 in bad for i in hits)
    print(n,len(hits),len(bad),max(h-i for i,h in enumerate(sizes)))
if __name__=='__main__':
    sample()
