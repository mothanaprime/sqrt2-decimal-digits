"""Count monic quadratic witnesses for a folded decimal word, exactly."""
from math import isqrt
import sys


def floor_sum(n,m,a,b):
    # sum floor((a*i+b)/m), 0<=i<n, m>0
    ans = 0
    while True:
        u,a = divmod(a,m)
        v,b = divmod(b,m)
        ans += u*n*(n-1)//2 + v*n
        y = a*n+b
        if y < m:
            return ans
        n,b = divmod(y,m)
        a,m = m,a


def count(w, q, lo, hi, budget):
    # t=w/q, |t^2+a*t+c|<=budget/q.
    n = hi-lo+1
    return sum(floor_sum(n,q*q,sign*w*q,budget*q+sign*w*(w+lo*q))
               for sign in (-1,1))+n


def test(word,n,lam=3):
    assert len(word)==lam*n
    t,q = 10**n,10**len(word)
    a = isqrt(8*t*t)
    w = int(word)
    return (count(w,q,-a,a,5*t),
            count(w,q,-a-20,a+20,5000*10**lam*t))


def check():
    for q in (2,7,10,23):
        for w in range(q):
            for e in (0,1,q,2*q+1):
                assert count(w,q,-5,7,e)==sum(
                    abs(w*w+a*w*q+c*q*q)<=e*q
                    for a in range(-5,8) for c in range(-20,21))


def sample(N=300):
    check()
    digits = str(isqrt(2*10**(8*N)))[1:]
    for d in ('6','8'):
        folded = digits.replace('7',d)
        passed,miss,many = [],[],[]
        for n in range(1,N+1):
            pair = test(folded[n:4*n],n)
            if pair==(1,1):
                passed.append(n)
            elif not pair[0]:
                miss.append(n)
                assert '7' in digits[n:4*n]
            else:
                many.append(n)
            if n in (10,30,100):
                print(d,n,pair)
        print('fold',d,'passed',len(passed),passed[:15],
              'no inner',len(miss),'other failures',len(many))
    assert all(test(digits[n:4*n],n)==(1,1) for n in range(30,N+1))


def existence_sample(N, critical=False):
    digits = str(isqrt(2*10**(2*max(5*N,4*N+7))))[1:]
    for d in ('6','8'):
        folded = digits.replace('7',d)
        nonempty = []
        for n in range(1,N+1):
            t = 10**n
            a = isqrt(8*t*t)
            length = 3*n+7 if critical else 4*n
            if count(int(folded[n:n+length]),10**length,-a,a,5*t):
                nonempty.append(n)
            else:
                assert '7' in digits[n:n+length]
        print('3n+7' if critical else '4n', 'fold',d,'nonempty',nonempty)


if __name__ == '__main__':
    n = int(sys.argv[1]) if len(sys.argv)>1 else 300
    sample(n)
    existence_sample(n)
    existence_sample(n, critical=True)
