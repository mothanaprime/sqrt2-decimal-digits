"""Integer prefixes and simultaneous polynomial-relation exclusions mod 127."""
from carry_shift_order import stream
from itertools import combinations

P=127

def degrees(cols):
    """Minimum degree of an approximant through all supplied coefficients.

    The basis starts as the identity. Keep only the degree of each row
    (its leading position stays fixed) and the remaining discrepancy stream.
    Each 16-bit lane stores a residue in [0,127], allowing two zeros.
    """
    n=len(cols[0])
    lo=(1<<(16*n))-1
    mask=P*(lo//65535)
    v=[int.from_bytes(b''.join((x%P).to_bytes(2,'little') for x in c),'little') for c in cols]
    d=[0]*len(v)
    for _ in range(n):
        a=[(x&65535)%P for x in v]
        if any(a):
            j=min((d[i],i) for i,x in enumerate(a) if x)[1]
            inv=pow(a[j],-1,P)
            for i in range(len(v)):
                if i==j:continue
                x=v[i]+((-a[i]*inv)%P)*v[j]
                # At most 127^2. Two folds leave at most 127 in each lane.
                x=(x&mask)+((x>>7)&mask)
                x=(x&mask)+((x>>7)&mask)
                v[i]=x>>16
            # z times the pivot has unchanged discrepancies after dropping
            # the row's newly matched coefficient.
            d[j]+=1
        else:
            v=[x>>16 for x in v]
    assert sum(d)==n # the constant column is a unit
    return d

def elementary(cols,n,r):
    """Independent ordinary elimination, full column rank at shifts <r?"""
    piv={}
    for c in cols:
        for i in range(r):
            v=[0]*i+[x%P for x in c[:n-i]]
            while True:
                j=next((j for j,x in enumerate(v) if x),None)
                if j is None:return False
                if j not in piv:
                    piv[j]=[(x*pow(v[j],-1,P))%P for x in v]
                    break
                v=[(x-v[j]*y)%P for x,y in zip(v,piv[j])]
    return True

def test(s,n=1200,big=12000):
    c=[stream(s,a,big if a in (20,24,28) else n)[1] for a in range(20,30)]
    diff=lambda i,j:[b-a for a,b in zip(c[i],c[j])]
    unit=[1]+[0]*(big-1)
    X=diff(0,4); Y=diff(4,8)
    d=degrees([unit,X,Y])
    print('phase',s,'N',big,'20/24/28',d,flush=True)
    k=[]
    for i,j in combinations(range(9),2):
        cols=[c[:n] for c in (unit,diff(i,i+1),diff(j,j+1))]
        k.append(min(degrees(cols)))
        r=min(degrees([v[:100] for v in cols]))
        assert elementary(cols,100,r) and not elementary(cols,100,r+1)
    print('phase',s,'N',n,'all 36 pairs',min(k),max(k),flush=True)

def late_kernel(x,y):
    # Only degrees 90..211 of X,Y are passed in.
    r=37
    D=lambda x,k:x[k-90]-2*x[k-91]+x[k-92]
    M=[[D(c,j-i) for c in (x,y) for i in range(r)] for j in range(128,212)]
    rows=[[v%P for v in row] for row in M]
    piv=[]
    for j in range(2*r):
        k=len(piv)
        t=next((t for t in range(k,len(rows)) if rows[t][j]),None)
        if t is None:continue
        rows[k],rows[t]=rows[t],rows[k]
        inv=pow(rows[k][j],-1,P)
        rows[k]=[v*inv%P for v in rows[k]]
        for t,row in enumerate(rows):
            if t!=k:rows[t]=[(v-row[j]*w)%P for v,w in zip(row,rows[k])]
        piv.append(j)
    assert len(piv)==2*r-1
    free,=set(range(2*r))-set(piv)
    h=[1]*(2*r)
    for j,row in zip(piv,rows):h[j]=-row[free]%P
    k=pow(sum(h[:r]),-1,P)
    def read(w,sign):
        v=1; ans=[]
        for i,t in enumerate(w):
            v=(v-sign*k*t)%P
            bit=v*pow(99,-1,P)%P
            assert bit<2
            if bit:ans.append(i+1)
        assert v==0
        return ans
    u,v=read(h[r:],-1),read(h[:r],1)
    def f(hits):
        t=[1]+[0]*(r-1)
        for i in hits:t[i-1]-=99;t[i]+=99
        return t
    kernel=f(v)+[-a for a in f(u)]
    assert all(sum(a*b for a,b in zip(row,kernel))==0 for row in M)
    return u,v

def late_sample():
    from math import isqrt
    c=[stream(0,a,215)[1][90:212] for a in (20,21,22)]
    hits=late_kernel(*[[y-x for x,y in zip(a,b)] for a,b in zip(c,c[1:])])
    def upward(a,i):
        n=99*100**(i-1)
        return (isqrt(2*n*n)%99)+a>=99
    actual=tuple([i for i in range(1,216) if upward(a+1,i) and not upward(a,i)]
                 for a in (20,21))
    assert hits==(actual[0],actual[1][:-1]) and actual[1][-1]==215
    print('late kernel',hits,'next crossing',actual[1][-1])

if __name__=='__main__':
    for s in (0,1):test(s)
    late_sample()
