"""Check the signed gain and both pair charges on actual integer carry rows."""
from fractions import Fraction as Q
from math import isqrt
from carry_reset_mirror import direct, convolution

def check(n=1500):
    a=[isqrt(800*100**j) for j in range(n)]
    l=direct(a,5)[1]
    r=direct([-x-1 for x in a],15)[1]
    w=[int(x%20==14)-int(x%20==15) for x in a]
    s=list(map(abs,w))
    pairs=convolution(s,s)
    k=v=area=ps=total=peaks=0
    weighted=fee=shift=harm=low=Q(0)
    for j,(x,y) in enumerate(zip(l,r)):
        v+=w[j]
        k+=s[j]
        m=k+abs(v)
        area+=m
        ps+=pairs[j]
        d=max(x,y)
        total+=d
        old=pairs[j-1] if j else 0
        assert x-y==7200*v-8000*w[j]
        assert total>=360*area-1800*ps-20400*k
        assert d<=3960*k+3800*abs(v)+400*pairs[j]+800*old+1200*s[j]
        if not m:
            assert not d
            continue
        weighted+=Q(d,m)
        fee+=Q(pairs[j],m)
        shift+=Q(old,m)
        harm+=Q(s[j],k)
        peaks+=int(d>=m)
        low+=int(d<m)
        assert fee<=2*k and shift<=2*k
        assert weighted>=360*(j+1-10)-3600*k-20400*harm
        assert 360*(j+1-10)<=3960*peaks+low+6000*k+21600*harm
    print(n,k,v,float(weighted/(n-10)),float(fee),float(shift))

if __name__=='__main__':
    check()
