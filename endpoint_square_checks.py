"""Exact finite examples for endpoint-separated-switches.md. Standard library."""
from math import isqrt
from itertools import product


def pieces(word, cap):
    # Shortening a periodic piece preserves its period bound, so taking
    # the longest allowed first piece cannot increase the remaining optimum.
    i = count = 0
    while i < len(word):
        end = i
        for p in range(1, min(cap, len(word)-i)+1):
            j = i+p
            while j < len(word) and word[j] == word[j-p]:
                j += 1
            end = max(end, j)
        i = end
        count += 1
    return count


def slow(w, cap):
    dp = [0]
    for j in range(1, len(w)+1):
        dp.append(1+min(dp[i] for i in range(j)
                        if any(w[i+p:j] == w[i:max(i,j-p)]
                               for p in range(1, cap+1))))
    return dp[-1]


def carries(s, shift, n):
    # floor(100^(n-1)*(10^s sqrt(2)+shift/99)), exactly.
    t = 100**(n-1)
    k = (isqrt(2*(99*t*10**s)**2)+shift*t)//99
    g = [0]*n
    for i in range(n-1, 0, -1):
        k, d = divmod(k, 100)
        g[i] = 99*d
    g[0] = 99*k-shift
    # Pack nonnegative coefficients in large enough binary slots for g^2.
    width = (n*max(g)**2).bit_length()
    square = sum(a << (i*width) for i, a in enumerate(g))**2
    c = 0
    for i in range(n):
        u = square & ((1 << width)-1)
        square >>= width
        if i < 100:
            assert u == sum(g[j]*g[i-j] for j in range(i+1))
        c = 100*c+u-(2*99**2*10**(2*s) if not i else 0)
        assert abs(c) <= n*max(g)**2
        yield c


def main():
    for w in product(range(2), repeat=9):
        for cap in range(1, 5):
            assert pieces(w, cap) == slow(w, cap)
    n = 10000
    start = isqrt(n)-1
    cap = isqrt(isqrt(n))
    # Avoid decimal string length limits.
    t = isqrt(2*10**(2*n))
    digits = []
    for _ in range(n//4):
        t, d = divmod(t, 10000)
        digits.append(f'{d:04d}')
    w = ''.join(reversed(digits))[start:]
    print('digits', len(w), pieces(w, cap), w.count('7'))
    for s in (0, 1):
        triples = zip(*(carries(s, a, n) for a in (20, 24, 28)))
        e = [a-2*b+c-32*(100-99*j) for j,(a,b,c) in enumerate(triples,1)]
        assert all(v % 99 == 0 for v in e)
        j = max(range(start, n), key=lambda i: abs(e[i]))
        print('phase', s, pieces(e[start:], cap), j+1, e[j])


if __name__ == '__main__':
    main()
