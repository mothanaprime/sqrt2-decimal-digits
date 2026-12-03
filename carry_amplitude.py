"""Decode using only the integer second difference. Indices in this file start at 0."""
from carry_shift_order import stream, conv, D
from math import isqrt
import sys

def mul(a,b,n):
    # Signed product by translating both coefficient lists to nonnegative ones.
    x=max(0,-min(a)); y=max(0,-min(b))
    c=conv([i+x for i in a],[i+y for i in b])
    sa=sb=0
    for i in range(n):
        sa+=a[i]; sb+=b[i]
        c[i]-=x*sb+y*sa+(i+1)*x*y
    return c[:n]

def decode(E):
    n=len(E)
    assert all(x%D==0 for x in E)
    w=[{0:0,40:-1,43:1}[(x//D)%D] for x in E]
    S=list(map(abs,w))
    assert all((x//D)%2==(S[i//2] if i%2==0 else 0) for i,x in enumerate(E))
    h=next(i for i,x in enumerate(w) if x)
    u=[int(x<0) for x in w]; v=[int(x>0) for x in w]
    a=conv(u,u); b=conv(v,v)
    known=[]; m=0
    for i in range(n):
        m+=S[i]
        known.append(D*(a[i]+b[i])-8*m)
    rhs=[E[i]//D-known[i]+(100*known[i-1] if i else 0) for i in range(n)]
    assert not any(rhs[:h]) and all(x%2==0 for x in rhs)
    # Divide w*z^(-h) into rhs/(2*z^h) by incremental convolution.
    N=n-h; g=[x//2 for x in rhs[h:]]
    def solve(l,r):
        if r-l==1:
            g[l]*=w[h]
            return
        m=(l+r)//2
        solve(l,m)
        z=mul(g[l:m]+[0]*(r-m),w[h:h+r-l],r-l)
        for i in range(m,r): g[i]-=z[i-l]
        solve(m,r)
    solve(0,N)
    return h,g

def test(s,n):
    _,a=stream(s,20,n); g,b=stream(s,24,n); _,c=stream(s,28,n)
    E=[x-2*y+z-32*(1-99*i) for i,(x,y,z) in enumerate(zip(a,b,c))]
    h,out=decode(E)
    assert out==g[:n-h]
    # Remove 24/99. Count only unambiguous original fractional blocks.
    p=0
    for v in out: p=100*p+v
    l=p//D; r=(p+D-1)//D
    k=len(out)-1
    while l!=r: l//=100; r//=100; k-=1
    assert l==isqrt(2*(10**s*100**k)**2)
    print('s,n,h,decoded fractional blocks, >=4257, max abs',s,n,h,k,
          sum(abs(x)>=4257 for x in E),max(map(abs,E)))
if __name__=='__main__':
    for s in (0,1): test(s,int(sys.argv[1]) if len(sys.argv)>1 else 10000)
