"""Integer and rational checks of the weighted cyclic-window avoidance bound."""

from fractions import Fraction
from functools import lru_cache
from random import Random


def fits(k,r):
    seam = (k-1)*(4*r-3)
    return (2*r+1+seam)**k <= 10**k*seam**(k-1)


def check_cycle(d,k,r):
    p, q = Fraction(2*r+1,10**k), Fraction(4*r-3,10**k)
    weight = [q if i < k-1 else p for i in range(d)]
    closed = [sum(1 << j for j in range(d) if min((i-j)%d,(j-i)%d)<k)
              for i in range(d)]

    @lru_cache(None)
    def polynomial(mask):
        if mask == 0:
            return Fraction(1)
        bit = mask & -mask
        i = bit.bit_length()-1
        return polynomial(mask-bit)-weight[i]*polynomial(mask & ~closed[i])

    assert all(polynomial(mask) > 0 for mask in range(1 << d))
    if d <= 2*k-1:
        full = 1-sum(weight)
    else:
        path = {n:Fraction(1) for n in range(1-k,1)}
        for n in range(1,d-k+2):
            path[n] = path[n-1]-p*path[n-k]
        full = path[d-k+1]-(k-1)*q*path[d-2*k+1]
    assert polynomial((1 << d)-1) == full
    return 1 << d


def check_decimal_words():
    rng = Random(66741)
    d,k,r = 2,2,11
    a = 10**d
    modulus = a**(r+1)
    targets = [0,a**r-1,int("07"*r),int("77"*r)]
    targets.extend(rng.randrange(a**r) for _ in range(8))
    for target in targets:
        seen_by_word = [[set() for _ in range(d)] for _ in range(10**k)]
        for t in range(a):
            j = (a*target+t)*pow(a+1,-1,modulus) % modulus
            assert (a+1)*j % modulus == a*target+t
            digits = f"{j:0{d*(r+1)}d}"
            for i in range(len(digits)-k+1):
                word = int(digits[i:i+k])
                seen_by_word[word][i%d].add(t)
        for inside, crossing in seen_by_word:
            assert len(inside) <= 2*r+1
            assert len(crossing) <= 4*r-3
            assert len(inside | crossing) < a
    print(len(targets)*10**k, "target/forbidden-word pairs checked against all free blocks")


if __name__ == "__main__":
    sizes = [11,63,449,3468,28223,237932,2056535,18108795,161765737]
    for k,r in enumerate(sizes,2):
        assert fits(k,r) and not fits(k,r+1)
    tested = sum(check_cycle(d,k,r)
                 for k,r in enumerate(sizes[:4],2) for d in range(k,13))
    print(tested, "weighted induced subgraphs, block counts", sizes)
    check_decimal_words()
