"""Check exact signed carry identities for genuine shifted sqrt(2) prefixes."""
from math import isqrt


def check(L,M):
    C=2*10**(2*L)
    n=4*M
    # nearest integer is floor(2x+1)/2 rounded down
    A=[(isqrt(4*C*10**(2*j))+1)//2 for j in range(n+1)]
    a=[A[0]]+[y-10*x for x,y in zip(A,A[1:])]
    assert max(map(abs,a[1:]))<=5
    b=[a[0]**2-C]+[0 if j%2 else a[j//2]**2 for j in range(1,n+1)]
    c=[0]*(n+1)
    c[0]=-C
    for i,x in enumerate(a):
        for k in range(n+1-i):
            c[i+k]+=x*a[k]
    P2=[0]*(2*M+1)
    for i in range(1,M+1):
        for k in range(1,M+1):
            P2[i+k]+=a[i]*a[k]
    def grad(v):
        return sum((x-y)**2 for x,y in zip([0]+v,v+[0]))
    assert 4*grad(P2)>=grad([0]+a[1:M+1])**2
    S=c[0]
    z=[0];f=[0]
    nt=0
    for j in range(1,n+1):
        S=10*S+c[j]
        assert (S-b[j])%2==0
        z.append((S-b[j])//2)
        pairs=[(k,a[j-k]*a[k]) for k in range(j//2+1,j)]
        w=sum(t for k,t in pairs)
        r=sum(abs(t) for k,t in pairs)
        assert z[j]-10*z[j-1]==w+a[0]*a[j]+5*b[j-1]
        f.append(max(r-8,0)+abs(a[0]*a[j])+5*abs(b[j-1]))
        assert 2*abs(z[j-1])<=abs(z[j])+f[j]
        e=max(0,abs(z[j]-10*z[j-1])-9)
        assert (z[j]-z[j-1])**2<=z[j]**2-z[j-1]**2+2*e**2
        if j<=2*M+1:
            u=sum(t for k,t in pairs if k>M)
            t=sum(abs(v) for k,v in pairs if k>M)
            nt+=t
            assert (P2+[0])[j]==2*(w-u)+b[j]
            assert max(0,t-max(0,r-9))**2<=9*t
    R=lambda m:1+sum(x!=0 for x in a[1:m+1])
    assert nt<=25*R(4*M)*(R(4*M)-R(M))
    # Finite geometric average before bounding terminal error.
    v=abs(z[-1])
    for j in range(n-1,-1,-1):
        v+=f[j+1]*2**(n-1-j)
        assert abs(z[j])*2**(n-j)<=v
    return n


if __name__=='__main__':
    print('cuts checked',sum(check(L,M) for L in (0,1,4,7,11) for M in (8,32,128)))
