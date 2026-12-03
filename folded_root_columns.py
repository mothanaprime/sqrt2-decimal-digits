"""Pell inversion and exact integer checks for the two folded columns."""
from math import isqrt
from digit_residue_states import digits

def floor_surd(v):
    m = isqrt(2*v*v)
    return m if v >= 0 else -m-1

def roots(w, q, t, p, b):
    assert b > 2*q >= 2*t and abs(p*p-2*b*b) == 1
    inv = pow(p, -1, b)
    ans = []
    for j in range(b*w//q-1, b*(w+1)//q+2):
        v = (j*inv+t-1) % b-t+1
        if v and v <= t and floor_surd(q*v) % q == w:
            ans.append(v)
    return sorted(set(ans))

def check(N):
    s = ''.join(map(str, digits(2*N+2)[1:]))
    for extra in (1,2):
        p,b = 1,1
        bad = []
        counts = [0,0,0]
        for n in range(1,N+1):
            raw = s[n:2*n+extra]
            t,q = 10**n,10**(n+extra)
            while b <= 2*q:
                p,b = p+2*b,p+b
            cols = [int(raw.replace('7',d)) for d in '68']
            rows = [roots(w,q,t,p,b) for w in cols]
            assert all(len(row)<=1 for row in rows)
            if n<=4:
                for w,row in zip(cols,rows):
                    assert row == [v for v in range(1-t,t+1)
                                    if v and floor_surd(q*v)%q==w]
            counts[sum(map(len,rows))] += 1
            if '7' not in raw:
                assert rows==[[t],[t]]
            elif all(rows):
                bad.append(n)
                k = 2*t-sum(row[0] for row in rows)
                a = floor_surd(k)
                assert min(abs(x*x-2*k*k) for x in (a,a+1)) in (1,2)
                if len(bad)==1 and n<150:
                    print('first',n,raw)
                    for w,(v,) in zip(cols,rows):
                        h = floor_surd(v)
                        print('word,v,a,c',w,v,2*h,h*h-2*v*v)
        print('extra',extra,'counts',counts,'false',len(bad),bad[:10],flush=True)
        if extra==2:
            assert not bad

def rotation_check():
    # Cyclic gaps in log base u=1+sqrt(2), as ratios in Q(sqrt(2)).
    from functools import cmp_to_key
    def sign(a,b):
        if not a or not b or a*b>0:
            return (a+b>0)-(a+b<0)
        return ((a>0)-(a<0))*((a*a>2*b*b)-(a*a<2*b*b))
    def cmp(x,y):
        return sign(x[0]-y[0],x[1]-y[1])
    pts=[]
    for i in range(18):
        a,b=10**i,0
        while cmp((a,b),(1,1))>=0:
            a,b=2*b-a,a-b
        pts.append((a,b))
    for n in (17,18):
        s=sorted(pts[:n],key=cmp_to_key(cmp))
        a,b=s[0]
        gaps=list(zip(s,s[1:]+[(a+2*b,a+b)]))
        if n==18:
            assert all(sign(88*a-83*c,88*b-83*d)>0 for (a,b),(c,d) in gaps)
        else:
            # u*5/(8 sqrt(2)) = (10+5 sqrt(2))/16
            assert any(sign(16*c-10*a-10*b,16*d-10*b-5*a)>0
                       for (a,b),(c,d) in gaps)
    print('17/18 rotation checks passed')

if __name__=='__main__':
    import sys
    check(int(sys.argv[1]) if len(sys.argv)>1 else 1000)
    rotation_check()
