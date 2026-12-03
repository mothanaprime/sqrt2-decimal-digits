"""Integer-only late-window exclusion. Index i represents decimal place i+1."""
from math import isqrt
from carry_reset_mirror import direct


def floors(n, d, a, b):
    total = 0
    while True:
        q, a = divmod(a, d)
        total += q*n*(n-1)//2
        q, b = divmod(b, d)
        total += q*n
        n, b = divmod(a*n+b, d)
        if not n:
            return total
        a, d = d, a


def candidates(n, m, block):
    h = len(block)
    assert 0 <= m <= n and h
    den = 10**(n+h+10)
    a = 800*10**(n-m)*isqrt(2*den**2)
    target = sum(t*10**(h-1-i) for i,t in enumerate(block))*(den//10**(h-1))
    radius = 60000*(n+h+2)*(den//10**h)
    assert 2*radius < den
    bound = (10**(m+1)-1)//9

    def count(lo, hi):
        b = a*lo-target
        size = hi-lo+1
        return floors(size,den,a,b+radius)-floors(size,den,a,b-radius-1)

    lo, hi = -bound, bound
    total = count(lo, hi)
    if total != 1:
        return total, None
    while lo < hi:
        mid = (lo+hi)//2
        if count(lo, mid):
            hi = mid
        else:
            lo = mid+1
    return 1, lo


if __name__ == '__main__':
    for a in range(-9,10):
        for b in range(-20,21):
            assert floors(17,13,a,b) == sum((a*i+b)//13 for i in range(17))
    a = [isqrt(800*100**j) for j in range(1000)]
    _, data = direct(a,5)
    for n in (20,70,170,370):
        m, h = n,n+30
        result = candidates(n,m,data[n:n+h])
        print(n,m+2,n+h,result)
        assert result == (0,None)
    # An artificial exact algebraic value with a known signed code,
    # checking the inverse search even when a solution exists.
    n = m = 70
    h = 100
    for code in (0,10**m-101,1-10**m):
        den = 10**(n+h+30)
        z = (800*code*isqrt(2*den**2)) % den
        block = [0]+[int(x) for x in str(z*10**(h-1)//den).zfill(h-1)]
        assert candidates(n,m,block) == (1,code)
