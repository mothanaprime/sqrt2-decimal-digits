"""Integer checks for carry-plateau-resonance.md. Indices start at zero."""
from math import isqrt, lcm
from carry_amplitude import mul
from carry_shift_order import stream

def check(s,n):
    D=99
    _,a=stream(s,20,n)
    _,b=stream(s,24,n)
    _,c=stream(s,28,n)
    E=[x-2*y+z-32*(1-99*j) for j,(x,y,z) in enumerate(zip(a,b,c))]
    # Independent exact endpoints. floor(99*x_j) advances by adding
    # the next base-100 block of 99*X modulo 99.
    v=isqrt(2*(D*10**s*100**(n-1))**2)
    blocks=[]
    for _ in range(n-1):
        v,d=divmod(v,100)
        blocks.append(d)
    F=[]; W=[]; A=[]
    r=0
    for j,d in enumerate([v]+blocks[::-1]):
        r=(r+d)%D
        w=int(71<=r<75)-int(75<=r<79)
        W.append(w)
        A.append(24*w+4*abs(w))
        assert E[j]%D==0
        F.append(E[j]//D)
        assert (F[j]+2*A[j])%D==0
        assert F[j]%2==(abs(W[j//2]) if j%2==0 else 0)
    length=12+3*len(str(n+1))
    candidates={i for i,e in enumerate(E) if abs(e)>=19602 or W[i]}
    candidates.update(2*i for i,w in enumerate(W) if w and 2*i<n)
    mask=[int(i in candidates) for i in range(n)]
    sums=mul(mask,mask,n)
    T=R=active=0
    for j,(f,w,a) in enumerate(zip(mul(F,F,n),mul(W,W,n),mul(A,A,n))):
        T=100*T+f-2*(198*10**s)**2*w
        R=(R+4*a)%D
        assert T%D==R
        assert abs(T)<10**12*(j+2)**3
        if R and j+length<n:
            assert any(sums[j+1:j+length+1])
        active+=int(R!=0)
    K=sum(map(abs,W)); H=sum(abs(e)>=19602 for e in E)
    assert sum(bool(v) for v in F)<=H+2*K
    assert active<= (12+3*len(str(n+1)))*(1+(H+2*K)**2)
    h=next(j+1 for j,w in enumerate(W) if w)
    assert h==(6,22)[s] and W[h-1]==1
    # stream() expects a one-block integer part, so include it explicitly here.
    def restart_g(a):
        scale=100**(n-1)
        y=(isqrt(2*(99*10**s*100**h*scale)**2)+a*scale)//99
        low=[]
        for _ in range(n-1):
            y,d=divmod(y,100)
            low.append(99*d)
        return [99*y-a]+low[::-1]
    sq=[]
    for a in (20,24,28):
        g=restart_g(a)
        sq.append(mul(g,g,n))
    e=0
    run=longest=0
    for i in range(n-2*h):
        e=100*e+sq[0][i]-2*sq[1][i]+sq[2][i]
        j=i+2*h
        shifted=e-32*(1-99*i)
        if not any(W[j-h:j+1]):
            # The exact difference in an empty interval is also bounded above.
            assert 16*99**2<=E[j]-shifted<=206*99**2
        if W[j-h]:
            assert abs(E[j]-shifted)>=16*99**2
        run=run+1 if max(abs(E[j]),abs(shifted))<78408 else 0
        longest=max(longest,run)
    assert longest<=h
    print('phase, blocks, crossings, large, active, longest',s,n,K,H,active,longest)

def arithmetic():
    for u,v in [(20251,20222),(20085,20388)]:
        t=max((u+6)//7,(v+4)//5)
        print('residue, extra at 7:5',(28*v-20*u)%99,12*t-u-v)
    L=lcm(*range(20,30))
    print('lcm, total per phase',L,L//20-L//29)
    assert all(L%(a*(a+1))==0 for a in range(20,29))

if __name__=='__main__':
    arithmetic()
    for s in (0,1):
        check(s,10000)
