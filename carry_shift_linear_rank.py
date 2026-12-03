"""Integer prefixes and F_97 polynomial checks for carry-shift-linear-rank.md."""
from math import isqrt
from itertools import combinations
from carry_missing_digit import p,D,mul,gcd,trim

def clean(a):
    return trim([x%p for x in a])

def prod(*xs):
    v=[1]
    for x in xs:
        v=trim(mul(v,x)) if v and x else []
    return v

def add(*xs):
    a=[0]*max(map(len,xs))
    for u in xs:
        for i,c in enumerate(u):
            a[i]+=c
    return clean(a)

def fit(s):
    # BM, followed by a separate lower-degree exclusion via coprime fractions
    C,prev,L,at,unit=[1],[1],0,-1,1
    for n,a in enumerate(s):
        d=(a+sum(c*s[n-i] for i,c in enumerate(C[1:],1)))%p
        if not d:continue
        old=C[:]
        C=add(C,[0]*(n-at)+prod([-d*pow(unit,-1,p)],prev))
        if 2*L<=n:
            L,prev,at,unit=n+1-L,old,n,d
    W=trim(prod(C,s[:L])[:L])
    assert len(W)<=L and len(C)<=L+1
    assert trim(prod(C,s)[:len(s)])==W
    # A fit of order <= L-1 would have to be the same rational function.
    if L:
        assert 2*L-1<len(s)
        assert max(len(W),len(C)-1)-(len(gcd(W,C))-1)==L
    return L,W,C

def data(s,g):
    K=2*D*D*10**(2*s)
    co=add(prod(g,g),[-K])
    c=[]
    for j in range(len(g)):
        c.append(((co[j] if j<len(co) else 0)+100*(c[-1] if j else 0))%p)
    r,w,v=fit(c)
    u=add(prod([1,-100],w),prod([K],v))
    assert max(len(u),len(v))<=r+1
    assert trim(prod(g,g,v)[:len(g)])==trim(u[:len(g)])
    return r,u,v

def real(n=512):
    T=100**(n-1)
    for s in (0,1):
        out=[]
        for a in range(20,30):
            v=(isqrt(2*(D*T*10**s)**2)+a*T)//D
            b=[]
            for _ in range(n):
                v,d=divmod(v,100)
                b.append(D*d%p)
            assert not v
            b.reverse()
            b[0]=(b[0]-a)%p
            out.append(data(s,b)[0])
        print('phase',s,'N',n,'orders',out)

def synthetic(n=512):
    # 1.45 77 11 90 08 53 ... repeating the last four blocks
    base=[1,45,77]+([11,90,8,53]*n)[:n]
    fits={}
    for a in range(20,30):
        # Shift by a/99. No wrap decision straddles .747 in this example.
        e=[0]+[int(b>99-a or (b==99-a and base[(i+1 if i+1<len(base) else i-3)]>99-a))
               for i,b in enumerate(base) if i>0]
        g=[(D*(1+e[1])-a)%p]+[(D*(base[i]+a+e[i+1]-100*e[i]))%p
                               for i in range(1,n)]
        fits[a]=g,data(0,g)
    checked=0
    L=[1,-1]
    for a,b in combinations(fits,2):
        g,(r,u,v)=fits[a]
        h,(t,w,y)=fits[b]
        H=trim(prod(L,add(h,prod([-1],g)))[:n])
        assert len(H)<=4 and H[0] and sum(H)%p,(a,b,len(H),H[:10],H[-10:])
        assert 2*(r+t)+4*2+4<n
        P=add(prod(L,L,w,v),prod([-1],L,L,u,y),prod([-1],H,H,v,y))
        Q=prod([2],H,L,v,y)
        assert trim(prod(Q,g)[:n])==P
        assert prod(P,P,v)==prod(Q,Q,u)
        J=add(prod(P,L),prod(Q,H))
        assert prod(J,J,y)==prod(Q,Q,L,L,w)
        checked+=1
    print('synthetic square pairs checked',checked)


# The next functions work on the shifted squares
# (1-z)^2 ((1-100z) C_A + K) in the note.
from functools import lru_cache

@lru_cache(maxsize=64)
def _square(s,N,A):
    T=100**(N-1)
    x=(isqrt(2*(D*T*10**s)**2)+A*T)//D
    g=[]
    for _ in range(N):
        x,d=divmod(x,100)
        g.append(D*d%p)
    assert x==0
    g.reverse()
    g[0]=(g[0]-A)%p
    v=[(x-(g[i-1] if i else 0))%p for i,x in enumerate(g)]
    k=max(1,((N*96**2).bit_length()+7)//8)
    V=int.from_bytes(b''.join(x.to_bytes(k,'little') for x in v),'little')
    w=(V*V).to_bytes(2*N*k,'little')
    return [int.from_bytes(w[i:i+k],'little')%p for i in range(0,N*k,k)]

def columns(s,N,A=20,B=25,C=29):
    a=_square(s,N,A)
    def diff(j):
        return [(x-y)%p for x,y in zip(_square(s,N,j),a)]
    return diff(B),diff(C)

def rank(rows,ncols):
    # Each coefficient occupies 16 bits. After a row addition with a
    # multiplier mod 97, low and high bytes reduce independently.
    lo=bytes(i%p for i in range(256))
    hi=bytes((256*i)%p for i in range(256))
    def reduce(x):
        u=x.to_bytes(2*ncols,'little')
        a=int.from_bytes(u.translate(lo)[::2],'little')
        b=int.from_bytes(u.translate(hi)[1::2],'little')
        # 96+96 < 256.
        w=(a+b).to_bytes(ncols,'little').translate(lo)
        z=bytearray(2*ncols)
        z[::2]=w
        return int.from_bytes(z,'little')
    basis={}
    for row in rows:
        z=bytearray(2*ncols)
        z[::2]=bytes(row)
        x=int.from_bytes(z,'little')
        while x:
            j=((x&-x).bit_length()-1)//16
            a=(x>>(16*j))&255
            if j not in basis:
                basis[j]=reduce(x*pow(a,-1,p))
                break
            x=reduce(x+(p-a)*basis[j])
        if len(basis)==ncols:break
    return len(basis)

def pair_rank(s,N,d,A=20,B=25,C=29):
    b,c=columns(s,N,A,B,C)
    rows=(b[j-d:j+1]+c[j-d:j+1] for j in range(3*d+1,N))
    return rank(rows,2*(d+1))


def plain_rank(rows):
    pivots={}
    for a in rows:
        while any(a):
            i=next(i for i,x in enumerate(a) if x)
            if i not in pivots:
                pivots[i]=[x*pow(a[i],-1,p)%p for x in a]
                break
            a=[(x-a[i]*y)%p for x,y in zip(a,pivots[i])]
    return len(pivots)

def verify_ranks():
    for n in (128,256,512,1024,2048):
        d=(n-3)//5
        both=[pair_rank(s,n,d) for s in range(2)]
        assert both==[2*d+2]*2
        if n<=256:
            for s in range(2):
                b,c=columns(s,n)
                assert plain_rank([b[j-d:j+1]+c[j-d:j+1] for j in range(3*d+1,n)])==both[s]
        print('N,d,ranks',n,d,both)

if __name__=='__main__':
    real()
    synthetic()
    verify_ranks()
