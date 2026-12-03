"""Independent integer checks for carry-signed-pair-digits.md."""
from math import gcd, isqrt
from carry_shift_order import stream

B = 100


def grid():
    for q in (3, 9, 11, 33, 99):
        m = q // gcd(q, 99 // q)
        mod = 2*q*q
        bad = 0
        for a in range(1, q):
            if gcd(a, q) != 1:
                continue
            for s in range(q):
                t = [(-pow(B,j,mod)*a*a+2*q*a*s)%mod for j in range(1,m+2)]
                assert len(set(t)) == m and t[-1] == t[0]
                assert all((B*x)%mod for x in t)
                bad = max(bad, sum(B*x//mod in (0,99) for x in t[:-1]))
        print('q, period, max boundary digits',q,m,bad)
        assert bad*11 <= m


def cost(n):
    return max(0,n,-1-n)


def direct(s, A, h, N):
    d0 = isqrt(2*10**(2*s)*99**2)
    D = (isqrt(2*10**(2*s)*99**2*B**(2*N))+A*B**N)//99
    d = [0]*(N+1)
    for j in range(N,0,-1):
        D, x = divmod(D,B)
        d[j] = x-h
    assert D == (d0+A)//99
    d[0] = D
    g,c = stream(s,A,N+1)
    assert all(g[i] == 99*(d[i]+h) for i in range(1,N+1))
    den = gcd(A-h,99)
    a, q = (A-h)//den,99//den
    # Verify the squared identity to within a rigorous geometric tail.
    t = B**N
    y = sum(x*B**(N-j) for j,x in enumerate(d))
    u = sum(d[i]*d[j]*B**(2*N-i-j) for i in range(N+1) for j in range(i))
    assert 2*u == y*y-sum(x*x*B**(2*N-2*j) for j,x in enumerate(d))
    assert abs(q*q*y*y-2*a*q*t*y+(a*a-2*q*q*10**(2*s))*t*t) < 40*q*q*t
    # Verify all interval right and left endpoints on the finite word.
    for V in range(1,N+1):
        coeff = [0]*(V+1)
        count = [0]*(V+1)
        for k in range(1,V+1):
            for i in range((k+1)//2):
                w = d[i]*d[k-i]
                if not w:
                    continue
                sign = 1 if w>0 else -1
                for j,c in zip((k-1,k),divmod(abs(w),100)):
                    coeff[j] += sign*c
                    count[j] += bool(c)
        carry = 0
        for k in range(V,0,-1):
            new,digit = divmod(carry+coeff[k],100)
            assert cost(new)+(0<digit<99)<=cost(carry)+count[k]
            carry = new


def base_checks():
    grid()
    for s in range(2):
        for A,h in [(24,21),(24,23),(24,13),(24,0),(24,99),(24,15),(24,57)]:
            direct(s,A,h,64)
    print('14 signed square expansions, 29120 column checks')


def decimal_checks():
    from itertools import product
    from fractions import Fraction
    # Greedy charge averaged by the distribution of unused endpoints.
    t = Fraction(0)
    mean = Fraction(0)
    for L in range(1,6):
        mean += Fraction(4,5)+t/10
        t = Fraction(1,5)-t/10
        total = 0
        for word in product(range(10), repeat=L):
            free = None
            for a in word:
                if 0<a<9:
                    total += 1
                    free = None
                elif free == 9-a:
                    total += 1
                    free = None
                else:
                    free = a
        assert mean*10**L == total
    for p in range(1,4):
        D = 10**p-1
        for v in range(1,D):
            g = gcd(v,D)
            q,a = D//g,v//g
            m = q//gcd(q,D//q)
            mod = 2*q*q
            # Sample a nonzero linear shift. Every full orbit is a coset.
            orbit = [(-pow(10,1+p*j,mod)*(a*a+2*q*a*17))%mod for j in range(m+1)]
            assert orbit[0] == orbit[-1]
            assert len(set(orbit)) == m
            assert all((x-orbit[0])%(mod//m)==0 for x in orbit)
    print('111110 matching words, all nonendpoint decimal templates of lengths 1..3')



def short_rotation_checks():
    # Use exact numerators mod 2D². Include an arbitrary earlier linear tail.
    count = 0
    for p in range(1,4):
        D = 10**p-1
        M = 2*D*D
        for v in range(1,D):
            for j in range(1,p+1):
                diff = (-10**j*v*v*D)%M
                r = (-10**j*(v*v+34*v*D))%M
                for step in range(1,10):
                    test = (-pow(10,j+p*step,M)*(v*v+34*v*D))%M
                    assert test == (r+step*diff)%M
                    count += 1
    print(count,'short rotation steps')


if __name__ == '__main__':
    base_checks()
    decimal_checks()
    short_rotation_checks()
