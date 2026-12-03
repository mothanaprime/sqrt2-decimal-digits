"""Exact one-bit sweep. No floating point or external packages."""
from math import isqrt
from collections import defaultdict


def seventh_root(z):
    lo, hi = 0, 1 << ((z.bit_length()+6)//7)
    while lo+1 < hi:
        m = (lo+hi)//2
        if m**7 <= z:
            lo = m
        else:
            hi = m
    return lo


def recover(p, n, prefix, bits):
    """Return the left endpoint of a minimum-Hamming arc cell, as num/den."""
    t = 10**n
    d = 10**((3*n+6)//7)
    den = 20*p*d*d
    # Flipping from off to on costs 1-2*bit. Count off/on at the origin
    # directly, then jump over events at zero (already included).
    jumps = defaultdict(int)
    loss = 0
    for c, bit in enumerate(bits, 1):
        z = t*(d*c-prefix)**2 % den
        loss += bit != (7*den//10 <= z < 8*den//10)
        jumps[(7*den//10-z) % den] += 1-2*bit
        jumps[(8*den//10-z) % den] -= 1-2*bit
    best, num = loss, 0
    for x in sorted(jumps):
        if x:
            loss += jumps[x]
            if loss < best:
                best, num = loss, x
    return num, den, best


def check(n):
    t = 10**n
    p = isqrt(2*t*t)
    d = 10**((3*n+6)//7)
    prefix = isqrt(2*(t*d)**2)-p*d
    h = seventh_root(t*t)
    assert h**7 <= t*t < (h+1)**7
    bits = [t**3//(p+c)%10 == 7 for c in range(1,h+1)]
    k = max(1,n//7)
    b = 10**k
    actual = isqrt(2*(t*t*b//10)**2) % b
    for flips in (0, h//1000):
        received = [v ^ (i < flips) for i,v in enumerate(bits)]
        x, m, loss = recover(p,n,prefix,received)
        # Independent check of the fitted Hamming loss at the selected shift.
        assert loss == sum(v != (10*((x+t*(d*c-prefix)**2)%m)//m == 7)
                           for c,v in enumerate(received,1))
        fit = b*x//m
        print(n,h,sum(bits),flips,loss,f'{actual:0{k}d}',f'{fit:0{k}d}')


if __name__ == '__main__':
    print('n H ones flips min_loss true fitted')
    for n in (7,10,12,14,16,18):
        check(n)
