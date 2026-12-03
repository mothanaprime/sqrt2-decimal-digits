"""Integer checks for the two phase polygon and one-sided identity."""
from math import isqrt
from carry_shift_order import stream,conv
def M(a,b):return 10*a+b+24-99*(a>=8)
def chain(points):
    h=[]
    for x,y in points:
        while len(h)>1:
            (a,b),(c,d)=h[-2:]
            if (c-a)*(y-b)>(d-b)*(x-a):break
            h.pop()
        h.append((x,y))
    return h[:-1]
def check(s,n):
    c0=stream(s,20,n)[1]
    g,c1=stream(s,24,n)
    c2=stream(s,28,n)[1]
    f=[(x+24*(i==0))//99 for i,x in enumerate(g)]
    # Exact floor(99*x_i) is the corresponding residue modulo 99.
    t=isqrt(2*(99*10**s*100**(n-1))**2)
    r=[]
    for _ in range(n):
        r.append(t%99)
        t//=100
    r.reverse()
    u=[int(75<=x<79) for x in r]
    v=[int(71<=x<75) for x in r]
    b=[f[0]]+[f[i]-4+4*u[i-1] for i in range(1,n)]
    assert all(b[i]>=91*v[i-1] for i in range(1,n))
    U,V,C,P,Q=map(lambda t:conv(*t),[(u,u),(v,v),(u,v),(u,b),(v,b)])
    count=0
    for j in range(n):
        e=c0[j]-2*c1[j]+c2[j]-32*(1-99*j)
        a=16*count+2*(Q[j]-P[j])+U[j]+V[j]
        if j:a-=92*U[j-1]+100*V[j-1]+8*C[j-1]
        assert e==99**2*a-198*(28*v[j]-20*u[j])
        count+=v[j]
    print(s,n,sum(u),sum(v))
if __name__=='__main__':
    D=[a for a in range(10) if a!=7]
    p=sorted(set((M(a,b),M(b,a)) for a in D for b in D))
    assert chain(p)+chain(p[::-1])==[(5,32),(13,13),(32,5),(92,11),(93,21),(90,90),(21,93),(11,92)]
    for s in (0,1):check(s,5000)
