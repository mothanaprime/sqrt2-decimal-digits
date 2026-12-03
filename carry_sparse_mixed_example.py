"""Finite integer checks accompanying carry-sparse-mixed-example.md."""
from collections import Counter
from fractions import Fraction


def mark(m):
    return 36 * sum((((m >> i) & 1) + 9 * (((m*m) >> i) & 1)) * 81**i
                    for i in range((m*m).bit_length()))


def cantor(depth, digits):
    s = [0]
    for _ in range(depth):
        s = [9*a+b for a in s for b in digits]
    return s


def conv(a, b):
    return [sum(a[i]*b[n-i] for i in range(n+1)) for n in range(len(a))]


def digits(x, n):
    q, r = divmod(x.numerator, x.denominator)
    a = [q]
    for _ in range(n):
        q, r = divmod(100*r, x.denominator)
        a.append(q)
    return a


def second(x, n):
    # Each column is computed from its own ordinary expansion and square.
    def column(k):
        g = [99*d for d in digits(x+Fraction(k,99), n)]
        g[0] -= k
        g2 = conv(g, g)
        g2[0] -= 2*99**2
        for j in range(1, n+1):
            g2[j] += 100*g2[j-1]
        return g2
    return [a-2*b+c-32*(100-99*(i+1))
            for i,(a,b,c) in enumerate(zip(*(column(k) for k in (20,24,28))))]


def main():
    U = {mark(m) for m in range(1,257)}
    assert len(U) == 256
    P = {x+1 for x in cantor(5, (0,1,2))}
    Q = {x+1 for x in cantor(5, (0,3,6))}
    assert {i+j for i in P for j in Q} == set(range(2,9**5+2))
    assert max(Counter(i+j for i in U for j in U).values()) == 2
    for T in (P,Q):
        assert len({i+j for i in U for j in T}) == len(U)*len(T)
    guard = {i-1 for i in U}
    A = P | Q | U | guard
    assert max(Counter(i+j for i in U for j in A).values()) <= 6
    n = 850
    # The next block is 80, followed by 79 forever, so all comparisons through
    # the sampled prefix use exact rational tails with no boundary ambiguity.
    a = [78 if j in U else 80 if j in guard else 80+(j%2) if j in A else 79
         for j in range(1,n+1)]
    x = (Fraction(79,99)+80)/100
    for d in reversed(a):
        x = (x+d)/100
    u = [int(j+1 in U) for j in range(n)]
    y = x
    for flag in u:
        assert y >= Fraction(75,99)
        assert (y < Fraction(79,99)) == bool(flag)
        y = (100*y)%1
    b = [1]+[d-79+4*h for d,h in zip(a,u)]
    u.append(0)  # The sentinel 80
    assert digits(x+Fraction(24,99),n) == [1]+[d-75 for d in a]
    ub, uu = conv(u,b), conv(u,u)
    rhs = [99*(-198*ub[i]+40*u[i]+99*uu[i]-(9108*uu[i-1] if i else 0))
           for i in range(n+1)]
    assert second(x,n) == rhs
    assert second(10*x,n) == [0]*(n+1)
    assert max(map(abs,rhs)) < 116*2*99**2
    print('codes',len(U),'sums',9**5,'rows per phase',n+1,
          'max |E|',max(map(abs,rhs)))


if __name__ == '__main__':
    main()
