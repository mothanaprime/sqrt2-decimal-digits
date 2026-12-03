"""Check the integer labels, odd mismatches and the finite spike estimate."""
from math import isqrt
from carry_shift_order import stream

def labels(s,n):
    # At each position compare 99*x with the integer endpoints 71,75,79.
    a=isqrt(2*(99*10**s*100**(n-1))**2)
    rev=[]
    for _ in range(n):
        j=a%99
        rev.append((int(75<=j<79),int(71<=j<75)))
        a//=100
    return rev[::-1]

def check(s,n):
    a,b,c=(stream(s,x,n)[1] for x in (20,24,28))
    uv=labels(s,n)
    J=B=C=bad=cost=0
    for i,(u,v) in enumerate(uv):
        e=a[i]-2*b[i]+c[i]-32*(1-99*i)
        f,r=divmod(e,99)
        J+=u+v
        half=sum(uv[i//2]) if i%2==0 else 0
        assert not r and f%99==40*u+43*v and f%2==half
        assert abs(e)<=202*99**2*J
        assert abs(e)>=5544 or v==half
        assert abs(e)>=5841 or v>=half
        assert (half and not v)==bool(f%2 and f%99!=43)
        bad+=half*(1-v)
        B+=abs(e)>=5544
        C+=abs(e)>=5841
        cost+=J*(abs(e)>=5841)
        assert cost<=J*C
    print(dict(s=s,n=n,J=J,miss=bad,B5544=B,B5841=C))
if __name__=='__main__':
    for s in (0,1): check(s,10000)
