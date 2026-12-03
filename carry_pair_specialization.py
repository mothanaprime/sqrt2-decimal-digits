"""Exact finite exclusion for all pairs. Only the Python standard library."""
from math import isqrt
from itertools import combinations
from carry_shift_order import stream

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def reduce3(x,y,t):
    B=[[1,0,x],[0,1,y],[0,0,t]]
    def sub(i,j,p,q):
        m=(2*p+q)//(2*q)
        B[i]=[a-m*b for a,b in zip(B[i],B[j])]
    while True:
        a,b,c=B
        g=dot(a,a)
        sub(1,0,dot(a,b),g)
        b=B[1]
        k=dot(a,b)
        h=g*dot(b,b)-k*k
        if 4*dot(b,b)<3*g:
            B[0],B[1]=b,a
            continue
        sub(2,1,g*dot(b,c)-k*dot(a,c),h)
        sub(2,0,dot(a,B[2]),g)
        c=B[2]
        if 4*(g*dot(c,c)-dot(a,c)**2)<3*h:
            B[1],B[2]=c,b
            continue
        H=10**70
        assert min(g, h//g, t*t//h)>10*H*H
        return

def verify(s):
    # Round each of the nine carry differences evaluated at 1/100 to
    # within one unit after scaling by T. Each carry has |c_j| <=
    # 9900^2 * sum_{h>=1}(j+h+1)/100^h < 10^7*(j+2).
    T=10**850
    N=450
    assert T*4*10**7*(N+3)*4 < 100**N
    vals=[]
    for A in range(20,30):
        c=stream(s,A,N)[1]
        v=0
        for a in c:
            v=100*v+a
        vals.append(v)
    w=100**(N-1)
    values=[(2*T*(b-a)+w)//(2*w) for a,b in zip(vals,vals[1:])]
    assert all(x<0 for x in values)
    for x,y in combinations(values,2):
        reduce3(x,y,T)
    # The first two blocks in both phases have no crossing.
    t=10**12
    v=isqrt(2*(t*10**s)**2)
    for _ in range(2):
        assert (v%t)*99<70*t
        t//=100
    print('phase',s,'36 independent finite exclusions, bound 10^70')

if __name__=='__main__':
    verify(0)
    verify(1)
