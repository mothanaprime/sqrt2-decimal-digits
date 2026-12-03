"""Integer checks of eight Rouché disks and all positive exponent gaps.

The only decimal strings below give rational starting points for Newton
refinement. The inequalities use integers throughout.
"""
from math import isqrt
from itertools import permutations
Q=10**50
R=10**18
M=3000
ONE=(Q,0)
start=[
[('-.87944','0'),('-.50438','.78441'),('-.65452','.71354'),('-.07771','.98391')],
[('.47832','.80833'),('-.52453','.80392'),('.64639','.73546'),('-.96592','.20591')]]
def norm2(a):return a[0]*a[0]+a[1]*a[1]
def mul(a,b,r=Q):
    x,y=a;t,u=b
    return (x*t-y*u)//r,(x*u+y*t)//r
def div(a,b):
    x,y=a;t,u=b
    d=norm2(b)
    return (x*t+y*u)*Q//d,(y*t-x*u)*Q//d
def prod(xs):
    y=ONE
    for x in xs:y=mul(y,x)
    return y
def value(w,x):
    a=b=c=d=0
    for v in reversed(w):
        c,d=mul((c,d),x)
        c+=a;d+=b
        a,b=mul((a,b),x)
        a+=v*Q
    return (a,b),(c,d)
def roots(s):
    n=10050
    scale=99*10**s*100**(n-1)
    x=isqrt(2*scale**2);w=[]
    for _ in range(n):
        r=x%99
        w.append(int(71<=r<75)-int(75<=r<79))
        x//=100
    w.reverse()
    h=w.index(1); assert h==(5,21)[s] and not any(w[:h])
    w=w[h:h+10000]
    assert value(w,(-99*Q//100,0))[0][0] < -Q//25
    out=[]
    for a,b in start[s]:
        from fractions import Fraction
        z=(int(Fraction(a)*Q),int(Fraction(b)*Q))
        for _ in range(6):
            e,v=value(w,z)
            x,y=div(e,v)
            z=(z[0]-x,z[1]-y)
        e,v=value(w,z)
        assert Q**2*81**2<norm2(z)*100**2<Q**2*988**2//100
        assert norm2(e)*10**60<Q**2 and norm2(v)>Q**2
        if out:assert 10000*norm2(out[-1])<9990*norm2(z)
        out.append(z)
    print('phase',s,'centers in units 10^-50',out,flush=True)
    return out

def powers(a,b):
    x,y=div(a,b)
    assert norm2((x,y))*10000<9999*Q**2
    base=x*R//Q,y*R//Q
    z=(R,0);out=[None]
    for _ in range(M):
        z=mul(z,base,R)
        out.append((*z,isqrt(norm2(z))+1))
    return out

def check(s):
    z=roots(s)
    ps={}
    terms=[]
    for p in permutations(range(4)):
        sg=(-1)**sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))
        axes=[]
        for j in (1,2,3):
            key=tuple(sorted(p[:j]))
            if key==tuple(range(j)):axes.append(None);continue
            if key not in ps:ps[key]=powers(prod(z[:j]),prod(z[i] for i in key))
            axes.append(ps[key])
        terms.append((sg,*axes))
    count=0; maxgap=0
    unit=[(R,0,R)]*3
    # Positive g = a currently fixes this gap. Negative g = -a allows
    # every gap >= a. Compare the known terms to all unfixed terms.
    todo=[(-1,-1,-1)]
    err=R**3//10**9
    while todo:
        g=todo.pop();count+=1
        i,j,k=g;a,b,c=abs(i),abs(j),abs(k)
        maxgap=max(maxgap,a,b,c)
        x=y=t=0
        for sign,u,v,w in terms:
            h=u[a] if u else unit[0]
            l=v[b] if v else unit[1]
            m=w[c] if w else unit[2]
            if (i<0 and u) or (j<0 and v) or (k<0 and w):
                t+=h[2]*l[2]*m[2]
            else:
                e=h[0]*l[0]-h[1]*l[1];f=h[0]*l[1]+h[1]*l[0]
                x+=sign*(e*m[0]-f*m[1]);y+=sign*(e*m[1]+f*m[0])
        if x*x+y*y>(t+err)**2:continue
        assert min(g)<0,g
        d=g.index(max(v for v in g if v<0))
        todo.append(g[:d]+(-g[d],)+g[d+1:])
        todo.append(g[:d]+(g[d]-1,)+g[d+1:])
    print('phase',s,'boxes',count,'maximum gap examined',maxgap,flush=True)

if __name__=='__main__':
    for s in (0,1):check(s)
