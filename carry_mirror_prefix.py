"""Exact reset carry squares. Decimal packing is integer polynomial multiplication."""
from decimal import Decimal, localcontext
from math import isqrt
from array import array
import sys
if hasattr(sys,'set_int_max_str_digits'):
    sys.set_int_max_str_digits(0)

def square(g):
    n=len(g)
    shift=max(0,-min(g))
    width=len(str(n*(shift+max(g))**2))
    with localcontext() as ctx:
        ctx.prec=2*n*width+4
        ctx.Emax=max(ctx.Emax,ctx.prec+1)
        a=Decimal(''.join(str(x+shift).zfill(width) for x in reversed(g)))
        s=str(a*a).zfill(2*n*width)
        assert not any(ctx.flags.values())
    total=carry=0
    out=array('q')
    for j,x in enumerate(g):
        total+=x
        i=(2*n-j-1)*width
        c=int(s[i:i+width])-2*shift*total-(j+1)*shift**2
        carry=10*carry+c-800*(j==0)
        assert abs(carry)<1000000*(j+2)
        out.append(carry)
    return out

def column(a,t):
    initial=a[0] if t<10 else a[0]-200  # restore the signed integer part for -sqrt(2)
    g=array('i',[20*((initial+t)//20)-t])
    for j in range(1,len(a)):
        # a[j] is reduced modulo 200. Its quotient by 10 is
        # floor(20*10^(j-1)*X) modulo 20, also for negative X.
        v=a[j]
        g.append(20*((v+t)//20-10*((v//10+t)//20))+9*t)
    return square(g)

def second(a,t):
    u,v,w=[column(a,t+i) for i in (-1,0,1)]
    return array('q',(x-2*y+z-2+18*j for j,(x,y,z) in enumerate(zip(u,v,w))))

def check(n):
    t=2*10**(2*n+4)
    p=isqrt(t)
    assert p*p<t<(p+1)**2
    digit=bytes(map(int,str(p)))
    a=bytes(20*(digit[i]%10)+2*digit[i+1]+int(digit[i+2]>=5) for i in range(n))
    l=second(a,5)
    r=second(bytes(199-v for v in a),15)
    total=w=ll=rr=lm=rm=0
    for i,(x,y) in enumerate(zip(l,r)):
        label=int(a[i]%20==14)-int(a[i]%20==15)
        assert abs(label)==(digit[i+1]==7)
        assert y-x==800*(label-9*w)
        w+=label
        total+=abs(label)
        ll+=x*x; rr+=y*y
        lm=max(lm,abs(x)); rm=max(rm,abs(y))
        if i+1 in (1000,10000,100000,n):
            print(i+1,total,w,lm,rm,ll,rr,isqrt(ll//(i+1)),isqrt(rr//(i+1)),flush=True)
    if n>=1000:
        from carry_reset_mirror import direct
        A=[isqrt(800*100**j) for j in range(1000)]
        assert direct(A,5)[1]==list(l[:1000])
        assert direct([-v-1 for v in A],15)[1]==list(r[:1000])
if __name__=='__main__':
    check(int(sys.argv[1]) if len(sys.argv)>1 else 10000)
