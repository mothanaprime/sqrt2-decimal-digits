"""Exact certificates for the two spike reconstruction lemmas and mod 4 identity."""
from fractions import Fraction as Q
from itertools import product
from carry_shift_order import stream,conv

def setup(s,n=1000):
    g,a=stream(s,20,n)
    h,b=stream(s,24,n)
    _,c=stream(s,28,n)
    g[0]+=20; h[0]+=24
    f=[t//99 for t in g]; y=[t//99 for t in h]
    E=[a[i]-2*b[i]+c[i]-32*(1-99*i) for i in range(n)]
    assert all(t%99==0 for t in E)
    F=[t//99 for t in E]
    w=[{0:0,40:-1,43:1}[t%99] for t in F]
    u=[int(t<0) for t in w]; v=[int(t>0) for t in w]
    S=list(map(abs,w))
    uu,vv,Sf=conv(u,u),conv(v,v),conv(S,y)
    for i in range(n):
        T=(F[i]-40*u[i]+56*v[i])//99
        beta=0 if i%2 else S[i//2]
        assert (T-beta)%2==0
        assert ((T-beta)//2-Sf[i]-(uu[i]+vv[i]-beta)//2)%2==0
        if abs(E[i])<5841: assert T==beta
    k=next(i for i,t in enumerate(w) if t)
    assert k==(5,21)[s] and w[k:k+5]==[1,0,0,0,0]
    print('phase',s,'verified mod 4 rows',n,'h',k)
    return f,w[k:]

def one():
    f,w=setup(0)
    assert f[:13]==[1,61,62,33,76,43,93,29,70,69,0,37,8]
    assert w[:13]==[1]+[0]*6+[1]+[0]*4+[-1]
    paths=[([1],[1])]
    counts=[1]
    for k in range(1,13):
        out=[]
        for a,b in paths:
            old=sum(f[j]*a[k-j]-w[j]*b[k-j] for j in range(1,k+1))
            for q in [-1,0,1]:
                t=old+q
                if abs(t)<=99 and (k<6 or t*a[k-6]<=0):
                    out.append((a+[q],b+[t]))
        paths=out; counts.append(len(paths))
    print('one phase',counts)
    assert not paths

def intervals(s,M0=158):
    lo=Q(14142135,10**7)*10**s
    hi=lo+Q(10**s,10**7)
    row=[(j,{0:0,40:-1,43:1}[j%99]) for j in range(1-M0,M0) if j%99 in (0,40,43)]
    raw=[]
    for (i,a),(j,b) in product(row,repeat=2):
        if i==j or (i-j)%2: continue
        r=[Q(i-j,198)-(a-b)*x for x in (lo,hi)]
        assert r[0]*r[1]>0
        raw.append(tuple(sorted(map(abs,r))))
    M=max(b for _,b in raw)
    assert M<31
    pad=M/99+Q(1,10**5)
    return {(a-pad,b+pad) for a,b in raw}

def two():
    setup(1)
    A,B=intervals(0),intervals(1)
    assert all(Q(1,2)<a<b<32 for a,b in A|B)
    gaps=[max(t*a-d,c-t*b) for a,b in A for c,d in B for t in (Q(1,10),10)]
    print('two phases',len(A),len(B),'minimum separation',min(gaps))
    assert min(gaps)>Q(8,10000)

def triple_table(odd):
    # The output triples combine all consistent pairs of labels.
    # At a shared spike the same label occurs on both sides, so triple
    # zero and the same-label digit bound suffice.
    labels={40:(1,0,0,4),43:(0,1,95,99),0:(0,0,4,95)}
    allowed=[(i,*labels[i%99]) for i in range(-237,238)
             if i%99 in labels and not (odd and i%2)]
    D={}
    for (i,u,v,l,h),(j,a,b,L,H) in product(allowed,repeat=2):
        if (i-j)%2: continue
        r,s=u-a,v-b
        assert (i-j-40*r+56*s)%198==0
        key=(r,s,(i-j-40*r+56*s)//198)
        lo,hi=D.get(key,(100,-100))
        D[key]=min(lo,l-H),max(hi,h-L)
    return D

def stronger():
    A,B=intervals(0,238),intervals(1,238)
    assert all(Q(1,4)<a<b<Q(44,10) for a,b in A)
    assert all(Q(69,100)<a<b<31 for a,b in B)
    rows=[]
    for s,h in [(0,5),(1,21)]:
        f,W=setup(s)
        g=stream(s,28,100)[0]; g[0]+=28
        rows.append((h,f,[x//99 for x in g],W))
    tables=triple_table(False),triple_table(True)
    for parity in (0,1):
        cnt=[0]*17
        def next_digit(s,z,d):
            k=len(z); h,f,g,w=rows[s]
            t=sum(f[j]*z[k-j][0]-g[j]*z[k-j][1]-w[j]*d[k-j]
                  for j in range(1,k+1))
            lo,hi=tables[0][z[k-h-1] if k>h else (0,0,0)]
            for q in tables[(parity+k)%2]:
                a=t+f[0]*q[0]-g[0]*q[1]+q[2]
                if k==0 and (q==(0,0,0) or a<0): continue
                if lo<=a<=hi: yield q,a
        def visit(z,w,d,e,D):
            k=len(z); cnt[k]+=1
            if k==16:return
            right=list(next_digit(1,w,e))
            for a,i in next_digit(0,z,d):
                for b,j in right:
                    R=100*D+10*i-j
                    if abs(R)<=10:visit(z+[a],w+[b],d+[i],e+[j],R)
        visit([],[],[],[],0)
        assert not cnt[-1]
        print('joint parity',parity,cnt)

if __name__=='__main__':
    one();two();stronger()
