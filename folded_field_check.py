"""Exact cylinder counts in Q(sqrt(2)), without comparing the two reports."""
from math import isqrt
from folded_quadratic_test import floor_sum


def hits(n, word):
    T, q, w = 10**n, 10**len(word), int(word)
    # Legal roots are {b sqrt(2)}, -T < b <= T.
    # For 0 < |k| <= q*T, ||k sqrt(2)|| > 1/(4*q*T).
    D = 8*(q*T)**2
    P = isqrt(2*D*D)
    def below(h):
        v = q*P
        left = v*(1-T)
        return (floor_sum(2*T,q*D,v,left)
                -floor_sum(2*T,q*D,v,left-h*D))
    return below(w+1)-below(w)


def check(N=100):
    digits = str(isqrt(2*10**(4*N+4)))[1:]
    both = []
    one = []
    for n in range(1,N+1):
        word = digits[n:2*n+2]
        assert hits(n,word)
        counts = [hits(n,word.replace('7',d)) for d in '68']
        assert all(counts)==('7' not in word)
        if all(counts):
            both.append(n)
        elif any(counts):
            one.append(n)
    print(N, 'both nonempty',both,'exactly one nonempty',one)
    for n in (1,2):
        T = 10**n
        q = 10**(n+2)
        bins = [0]*q
        for b in range(1-T,T+1):
            j = isqrt(2*(q*b)**2)
            bins[(j if b>=0 else -j-1)%q] += 1
        for w,v in enumerate(bins):
            assert hits(n,str(w).zfill(n+2))==v


if __name__=='__main__':
    check()
