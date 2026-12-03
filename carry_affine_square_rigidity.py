"""Exact finite checks for carry-affine-square-rigidity.md."""
from fractions import Fraction as F
from math import isqrt

B,D=100,99


def digits(s,A,n):
    T=B**n
    a=(isqrt(2*(D*T*10**s)**2)+A*T)//D
    assert (D*a-A*T)**2<2*(D*T*10**s)**2<(D*(a+1)-A*T)**2
    f=[]
    for _ in range(n):
        a,u=divmod(a,B)
        f.append(u)
    return [a]+f[::-1]


def square(f,n):
    return [sum(f[i]*f[j-i] for i in range(j+1)) for j in range(n)]


def carries(s,A,f,n):
    g=[D*x for x in f]
    g[0]-=A
    v=square(g,n)
    v[0]-=2*(D*10**s)**2
    for j in range(1,n):
        v[j]+=B*v[j-1]
    assert max(map(abs,v))<=10**10*n
    return v


def fit(c):
    n=len(c)
    x=n*(n+1)//2
    xx=n*(n+1)*(2*n+1)//6
    y=sum(c)
    xy=sum((i+1)*v for i,v in enumerate(c))
    a=F(n*xy-x*y,n*xx-x*x)
    b=F(y-a*x,n)
    err=[v-a*(i+1)-b for i,v in enumerate(c)]
    assert sum(err)==sum((i+1)*e for i,e in enumerate(err))==0
    return a,sum(e*e for e in err)/n


def check(s,A,n):
    f=digits(s,A,n)
    c=carries(s,A,f,n)
    a,h2=fit(c)
    # Verify the curvature identity before any asymptotic estimates.
    g=[D*f[0]-A]+[D*v for v in f[1:n]]
    jump=[g[0]]+[b-a for a,b in zip(g,g[1:])]
    curvature=[c[j]-(2*c[j-1] if j else 0)+(c[j-2] if j>=2 else 0)
               for j in range(n)]
    rhs=[curvature[j]-(B*curvature[j-1] if j else 0) for j in range(n)]
    for j,tau in enumerate((1,-2,1)):
        rhs[j]+=tau*2*(D*10**s)**2
    assert square(jump,n)==rhs
    # Fourth moment via both sum and difference coefficients. The identity
    # is valid for arbitrary weights; use an integer tent here.
    m=128
    w=[u*min(m,2*m-j) for j,u in enumerate(jump[:2*m])]
    full=square(w+[0]*len(w),2*len(w))
    ac=[sum(u*v for u,v in zip(w,w[k:])) for k in range(len(w))]
    assert sum(x*x for x in full)==ac[0]**2+2*sum(x*x for x in ac[1:])
    ff=square(f,n)
    fs=0
    linear=[]
    for j in range(n):
        fs+=f[j]
        linear.append(fs)
    for m in range(B):
        if m==A:
            continue
        t=F(A-B*m,D)
        p,q=t.numerator,t.denominator
        T=0
        for j in range(n):
            dj2=ff[j]-2*m*linear[j]+m*m*(j+1)
            qj=q*(q*dj2-2*p*(f[j]-m))
            if not j:
                qj+=p*p-2*(q*10**s)**2
            T=B*T+qj
            assert T%q==p*p%q!=0
            assert 1<=abs(T)<=10**11*n
    print('phase, numerator, n, fitted slope, RMS',s,A,n,round(float(a),3),
          round(float(h2)**.5,3))


if __name__=='__main__':
    for s in (0,1):
        for A in (20,24,28):
            check(s,A,1024)
