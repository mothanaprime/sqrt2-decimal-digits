"""Causal decoder. No later input digits are used in decode()."""
from math import isqrt
from carry_reset_mirror import direct

def options(w):
    return range(-2,8) if not w else ([7,8] if w==1 else [-3,-2])

def decode(obs,k,m):
    # First nonzero W is W[10]=1. Before index 11 no G[i>0] is used.
    w=[0]*10+[1]
    g=[15]
    assert all(x%m==0 for x in obs[:10]) and obs[10]%m==(560+800*k)%m
    sw=1
    ss=1
    # P*(5(S^2+W^2)-CS), previous inner coefficient at 10 is -1.
    prev=-1
    for j in range(11,len(obs)):
        n=j-10
        gg=sum(g[i]*w[j-i] for i in range(1,n))
        q=5*sum(abs(w[i]*w[j-i])+w[i]*w[j-i] for i in range(1,j))-ss
        known=40*(gg+45+q-10*prev)-7200*k*sw
        match=[(u,a) for u in (-1,0,1) for a in options(w[n-1])
               if (known+40*(15*u-abs(u)+20*a)+800*k*u-obs[j])%m==0]
        assert len(match)==1
        u,a=match[0]
        g.append(45+20*a)
        w.append(u)
        prev=q-abs(u)
        ss+=abs(u)
        sw+=u
    p=1
    for x in g[1:]:
        p=10*p+(x-45)//20
    return w,p

def main(n=1000):
    a=[isqrt(800*100**j) for j in range(n)]
    l=direct(a,5)[1]
    r=direct([-v-1 for v in a],15)[1]
    for k,m in [(0,51),(1,41),(21,39)]:
        def ok(q):
            return len({(40*(15*u-abs(u)+20*h)+800*k*u)%q
                        for u in (-1,0,1) for h in range(10)})==30
        assert ok(m) and not any(ok(q) for q in range(1,m))
        obs=[((1-k)*x+k*y)%m for x,y in zip(l,r)]
        w,p=decode(obs,k,m)
        assert w==[int(t%20==14)-int(t%20==15) for t in a]
        assert p==(a[n-11]+5)//20
        print(k,m,len(w),sum(map(abs,w)),n-11)
if __name__=='__main__':
    main()
