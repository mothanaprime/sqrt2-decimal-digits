"""Exact signed carries and their ordering for A=20,29."""
from math import isqrt
D=99
B=100

def conv(a,b):
    # Coefficients are nonnegative. Choose enough bytes to avoid carry.
    k=max(1,((min(len(a),len(b))*max(a)*max(b)).bit_length()+7)//8)
    def pack(v):
        return int.from_bytes(b''.join(x.to_bytes(k,'little') for x in v),'little')
    w=(pack(a)*pack(b)).to_bytes(k*(len(a)+len(b)),'little')
    return [int.from_bytes(w[i:i+k],'little') for i in range(0,len(w)-k,k)]

def stream(s,a,N):
    t=B**(N-1)
    v=(isqrt(2*(10**s*D*t)**2)+a*t)//D
    g=[]
    for i in range(N):
        v,d=divmod(v,B)
        g.append(D*d)
    assert not v
    g.reverse()
    g[0]-=a
    c=conv(g,g)
    c[0]-=2*D**2*10**(2*s)
    c=c[:N]
    for i in range(1,N):
        c[i]+=100*c[i-1]
    assert all(t<0 and t%D==a*a%D for t in c)
    return g,c

def check(s,N):
    a,b=20,29
    g,c=stream(s,a,N)
    h,d=stream(s,b,N)
    mid=stream(s,24,N)[1]
    end=stream(s,28,N)[1]
    E=[end[i]-2*mid[i]+c[i]-32*(1-99*i) for i in range(N)]
    # Read the exact unshifted prefix including one extra block. Obtain
    # every wrap directly from each shifted prefix via long division.
    t=B**N
    x=isqrt(2*(10**s*t)**2)
    shifted=[(isqrt(2*(10**s*D*t)**2)+v*t)//D for v in (a,b)]
    unit=(t-1)//D
    mask=[]; marks=[]; mismatch=[]
    for j in range(N,0,-1):
        x,r=divmod(x,B)
        marks.append(r//10==7)
        mismatch.append(r!=80)
        shifted=[y//B for y in shifted]
        unit//=B
        mask.append(shifted[1]-shifted[0]-(b-a)*unit)
    mask.reverse();marks.reverse();mismatch.reverse()
    assert all(0<=k<=int(m) for k,m in zip(mask,marks))
    u=[m+n for m,n in zip(g,h)]
    cost=conv(mask,u)
    G=L=K=S=G1=G2=0
    M=0; count80=0
    pos=[];cum=[]
    for i,(v,e,k) in enumerate(zip(u,cost,mask)):
        n=i+1
        G+=v; L+=G; K+=k; G1+=g[i]; G2+=h[i]
        assert G1**2>=D*(((-a*a)%D)*(n-3)-1)
        assert G2**2>=D*(((-b*b)%D)*(n-3)-1)
        M+=marks[i]
        count80+=mismatch[i]
        diff=d[i]-c[i]
        assert abs(E[i])<=202*D**2*M
        assert diff<=-9801*n-18*D*count80+D*(36*M+(189*D-729)*K+9*96)
        assert diff==D*e-(b-a)*G
        if diff>=0:
            assert D*19602*K>=(b-a)*G
            assert 231*K>=n-1
            pos.append(n)
        S+=diff
        if S>=0:
            assert 4*G>=90*((b-a)*n-2*D)
            assert 2*D*19602*K>=(b-a)*G
            cum.append(n)
    print('phase',s,'N',N,'marks',sum(marks),'crossings',K)
    print('point',len(pos),pos[:3],pos[-3:])
    print('sum',len(cum),cum[:3],cum[-3:],'last sum',S)
    print('last point data',c[-1],d[-1])
    amp=max(map(abs,E))
    print('max |second difference|',amp,'at',1+next(i for i,e in enumerate(E) if abs(e)==amp),'forced',(amp+202*D**2-1)//(202*D**2))

if __name__=='__main__':
    import sys
    for s in range(2):
        check(s,int(sys.argv[1]) if len(sys.argv)>1 else 10000)
