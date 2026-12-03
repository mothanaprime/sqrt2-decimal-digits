"""Finite interval certificates from two square-carry differences. Python 3.8+."""
from math import isqrt

p = 1009

def add(a,b,k=1):
    return [(u+k*v)%p for u,v in zip(a,b)]

def mul(a,b):
    n=len(a)
    w=(n*(p-1)**2).bit_length()//8+1
    def pack(v):
        return int.from_bytes(b''.join(x.to_bytes(w,'little') for x in v),'little')
    c=(pack(a)*pack(b)).to_bytes(2*w*n,'little')
    return [int.from_bytes(c[i:i+w],'little')%p for i in range(0,w*n,w)]

def diff(a,b):
    return add(a,[0]+a[:-1],-b)

def data(h,s,n,A):
    B=10**h
    D=B-1
    T=B**(n-1)
    y=(isqrt(2*(D*T*10**s)**2)+A*T)//D
    f=[0]*n
    for j in range(n-1,0,-1):
        y,f[j]=divmod(y,B)
    f[0]=y
    g=[D*x%p for x in f]
    g[0]=(g[0]-A)%p
    v=diff(g,1)
    return g[0],mul(v,v)

def certified(H,K,m):
    # Does evaluation at 1 of the second component belong to the row space?
    basis={}
    def reduce_row(v):
        for i,b in sorted(basis.items()):
            if v[i]:
                v=add(v,b,-v[i])
        return v
    for j in range(3*m+4,len(H)):
        v=reduce_row([a[j-i] for a in (H,K) for i in range(m+2)])
        i=next((i for i,t in enumerate(v) if t),None)
        if i is not None:
            basis[i]=[(x*pow(v[i],-1,p))%p for x in v]
            if len(basis)==2*m+4:
                return True
    return not any(reduce_row([0]*(m+2)+[1]*(m+2)))

def decode(B,x,y,z,H,K):
    n=len(H)
    D=B-1
    # x,y,z are the constant coefficients of g. The initial crossing bits
    # cancel from later coefficients, but enter degree zero.
    code={2*D*x*(z-y)%p:0,2*D*(x-y)*z%p:1}
    assert len(code)==2 and 0 not in code
    u=[0]*n
    v=[0]*n
    u[0],v[0]=(y-x+1)*pow(D,-1,p)%p,(z-x+2)*pow(D,-1,p)%p
    hits={}
    if v[0]:
        hits[1]=1-u[0]
    def model(bits,k):
        a=[(D*t+D*k)%p for t in diff(bits,B)]
        a[0]=(a[0]-(D+1)*k)%p
        return diff(a,1)
    while True:
        P,Q=model(u,1),model(v,2)
        R=add(add(mul(Q,H),mul(P,K),-1),mul(mul(P,Q),add(P,Q,-1)),-1)
        j=next((j for j,t in enumerate(R) if t),None)
        if j is None:
            return hits
        assert j+1>max(hits,default=1)
        hits[j+1]=code[R[j]]
        u[j],v[j]=1-hits[j+1],1

def test(h,s,n,m):
    B=10**h
    D=B-1
    lo,hi=D//5+1,3*D//10
    table=[data(h,s,n,a) for a in range(lo,hi+1)]
    bins=[D-1-isqrt(2*(D*10**s*B**i)**2)%D for i in range(n)]
    seen=set()
    packed=[]
    passed=0
    for a in range(lo,hi-1):
        (x,F),(y,G),(z,J)=table[a-lo:a-lo+3]
        H,K=add(G,F,-1),add(J,F,-1)
        hits=decode(B,x,y,z,H,K)
        assert hits=={i:t-a for i,t in enumerate(bins,1) if a<=t<a+2}
        seen.update(i for i in hits if i>m)
        if certified(H,K,m):
            assert any(i>m for i in hits)
            passed+=1
            if not packed or packed[-1]+2<=a:
                packed.append(a)
    real=sum(isqrt(2*(10**(s+1)*B**i)**2)%10==7 for i in range(m,n))
    assert len(packed)<=len(seen)<=real
    print(h,s,n,m,passed,len(packed),len(seen),real)

if __name__=='__main__':
    print('h s N m passed disjoint decoded actual')
    for h,n,m in [(2,256,16),(3,512,16)]:
        for s in range(h):
            test(h,s,n,m)

def recover(n):
    # Use only phase zero and two filtered differences modulo 97.
    global p
    p=97
    D=99
    x,F=data(2,0,n,20)
    y,G=data(2,0,n,24)
    z,J=data(2,0,n,29)
    H,K=add(G,F,-1),add(J,F,-1)
    inv=pow(2*D,-1,p)
    patterns={(0,0),(0,1),(1,1)}
    tags={((z-x)*y*u-(y-x)*z*v)%p:(u,v) for u,v in patterns}
    assert len(tags)==3
    prev=(0,0)
    streams=[[q] for q in (x,y,z)]
    prefix=1
    for j in range(1,n):
        # G=(1-z)g. Remove known quadratic interior and first difference.
        rest=[(sum(a[i]*a[j-i] for i in range(1,j))-2*a[0]*sum(a))%p
              for a in streams]
        b=(inv*(H[j]-rest[1]+rest[0])-y*(4-100*prev[0]))%p
        c=(inv*(K[j]-rest[2]+rest[0])-z*(9-100*prev[1]))%p
        nxt=tags[((z-x)*b-(y-x)*c)%p]
        d=(b-y*nxt[0])*pow(y-x,-1,p)%p
        if d<=2 and prev[1]:
            d+=97
        prefix=100*prefix+d
        for a,t in zip(streams,(d,d+4+nxt[0]-100*prev[0],d+9+nxt[1]-100*prev[1])):
            assert 0<=t<100
            a.append((D*t-sum(a))%p)
        prev=nxt
    # Entire translated cylinder, left closed and right open.
    scale=100**(n-1)
    L=D*prefix-20*scale
    a,b=L//D,(L+D-1)//D
    true=isqrt(2*scale**2)
    assert a<=true<=b
    common=0
    for u,v in zip(str(a)[1:],str(b)[1:]):
        if u!=v:
            break
        common+=1
    print('phase zero, mod 97, common decimal places',common)
    assert common>=1536
    print('sevens in positions 49..1536',str(a)[49:1537].count('7'))

if __name__=='__main__':
    recover(770)
