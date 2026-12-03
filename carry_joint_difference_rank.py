"""Nine filtered square-carry differences. All computations are over F_97."""
from math import isqrt
from carry_shift_linear_rank import rank, columns

def streams(s,N):
    D=99
    t=100**(N-1)
    p=isqrt(2*(D*t*10**s)**2)
    g=[]
    for A in range(20,30):
        y=(p+A*t)//D
        b=[]
        for _ in range(N):
            y,d=divmod(y,100)
            b.append(d)
        assert not y
        b.reverse()
        f=[D*d%97 for d in b]
        f[0]=(f[0]-A)%97
        v=[(x-y)%97 for x,y in zip(f,[0]+f)]
        # Evaluate at 2^32; no carry across coefficients.
        assert N*96**2 < 2**32
        packed=int.from_bytes(b''.join(x.to_bytes(4,'little') for x in v),'little')
        sq=(packed**2).to_bytes(8*N,'little')
        g.append([int.from_bytes(sq[4*j:4*j+4],'little')%97 for j in range(N)])
    return [[(a-b)%97 for a,b in zip(row,g[0])] for row in g[1:]]

def simple(rows):
    basis={}
    for row in rows:
        v=row[:]
        for j in range(len(v)):
            if not v[j]:continue
            if j not in basis:
                inverse=pow(v[j],-1,97)
                basis[j]=[x*inverse%97 for x in v]
                break
            v=[(a-v[j]*b)%97 for a,b in zip(v,basis[j])]
    return len(basis)

def check(s,N):
    r=(N+2)//26
    d=8*r-1
    g=streams(s,N)
    rows=[[v[j-i] for v in g for i in range(r)] for j in range(2*d+r,N)]
    k=rank(rows,9*r)
    if N<=256:
        assert simple(rows)==k
        for i in range(9):
            assert columns(s,N,20,21+i,21+i)[0]==g[i]
    lower=min(d,k-r-1)
    # Independent truth check, only after computing the bound.
    raw=str(isqrt(2*10**(2*(s+2*N))))[1+s:]
    m=max([0]+[i+1 for i in range(N) if raw[2*i]=='7'])
    assert lower<=m
    print(s,N,r,k,9*r,lower,m,flush=True)

if __name__=='__main__':
    print('phase N width rank columns certified actual')
    for n in (128,256,512,1024,2048):
        for s in (0,1):
            check(s,n)
