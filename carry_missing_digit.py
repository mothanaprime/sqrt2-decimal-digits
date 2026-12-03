"""Exact modulo-97 carry checks, including the direction of the Cartier matrices."""
from math import isqrt

p = 97
D = 99
A = 25

def trim(a):
    while a and not a[-1]:
        a.pop()
    return a

def gcd(a,b):
    a,b=trim(a[:]),trim(b[:])
    while b:
        inv=pow(b[-1],-1,p)
        while len(a)>=len(b):
            c=inv*a[-1]%p
            start=len(a)-len(b)
            for j,x in enumerate(b):
                a[start+j]=(a[start+j]-c*x)%p
            trim(a)
        a,b=b,a
    return a

def bm(seq):
    """Return linear complexity at prefix lengths that are powers of two."""
    c,old = [1],[1]
    r,last,d = 0,-1,1
    out=[]
    for n,a in enumerate(seq):
        delta = (a+sum(c[j]*seq[n-j] for j in range(1,len(c))))%p
        if delta:
            save = c[:]
            shift = n-last
            c += [0]*max(0,shift+len(old)-len(c))
            factor = delta*pow(d,-1,p)%p
            for i,x in enumerate(old):
                c[shift+i] = (c[shift+i]-factor*x)%p
            if 2*r<=n:
                r,old,last,d = n+1-r,save,n,delta
        assert len(c)<=r+1 and c[0]==1
        if not ((n+1)&n):
            assert all(sum(c[i]*seq[j-i] for i in range(len(c)))%p==0
                       for j in range(r,n+1))
            assert 2*r<=n+2
            num=trim(mul(c,seq[:r])[:r])
            den=trim(c[:])
            assert max(len(num),len(den)-1)-(len(gcd(num,den))-1)==r
            out.append(r)
    return out

def real(s,n):
    t = 100**(n-1)
    a = (isqrt(2*(10**s*D*t)**2)+A*t)//D
    b=[]
    for _ in range(n):
        a,x=divmod(a,100)
        b.append(x)
    assert a==0
    b.reverse()
    x=isqrt(2*(10**s*t)**2)
    raw=[]
    for _ in range(n):
        x,v=divmod(x,100)
        raw.append(v)
    raw.reverse()
    marks=[j for j in range(1,n) if b[j]%p<3]
    assert all(raw[j]//10==7 for j in marks)
    g=[(D*v)%p for v in b]
    g[0]=(g[0]-A)%p
    c=[]
    carry=-2*D**2*10**(2*s)
    for i in range(n):
        carry=(carry+sum(g[j]*g[i-j] for j in range(i+1)))%p
        c.append(carry)
        carry*=100
    print('phase',s,'ambiguous',len(marks),'orders',bm(c))

def mul(a,b):
    out=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            out[i+j]+=x*y
    return [x%p for x in out]

def cartier(s,N):
    # Auxiliary rational square, chosen to exercise nontrivial successive sections.
    g0=(D*(1 if s==0 else 14)-A)%p
    U=[g0*g0%p,5,12,91]
    V=[1,24,1,3]
    dim=len(U)
    W=[1]
    for _ in range((p-1)//2):
        W=mul(W,mul(U,V))
    def entry(h):
        return g0*pow(U[0],-1,p)%p if h==0 else 0
    def coeff(n):
        row=list(map(entry,range(dim)))
        for i in reversed(list(base_p(n))):
            row=[sum(x*W[k] for j,x in enumerate(row)
                     if 0<=(k:=p*j+i-h)<len(W))%p for h in range(dim)]
        return sum(x*y for x,y in zip(row,U))%p
    def base_p(n):
        while n:
            n,d=divmod(n,p)
            yield d
    g=[g0]
    sq=[U[0]]
    for n in range(1,N):
        rhs=U[n] if n<dim else 0
        sq.append((rhs-sum(V[j]*sq[n-j] for j in range(1,min(dim,n+1))))%p)
        g.append((sq[n]-sum(g[j]*g[n-j] for j in range(1,n)))*pow(2*g0,-1,p)%p)
    assert all(coeff(n)==a for n,a in enumerate(g))

def check_pair(B,modulus):
    from fractions import Fraction
    c=Fraction(B//4,B-1)
    pts={Fraction(0),Fraction(1)}
    for h in (1,10):
        pts.update(((Fraction(j,B)-c)/h)%1 for j in range(B*h))
    obs={}
    for t in sorted(pts)[:-1]:
        a=int(B*((t+c)%1))
        b=int(B*((10*t+c)%1))
        key=a%modulus,b%modulus
        assert obs.setdefault(key,a)==a
    print('base',B,'intervals',len(pts)-1,'reports',len(obs))

if __name__=='__main__':
    check_pair(100,97)
    check_pair(1000,997)
    for s in (0,1):
        cartier(s,500)
        real(s,2048)
