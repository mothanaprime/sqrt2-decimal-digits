"""Adaptive queries. Offset search never calls the digit oracle."""
from bisect import bisect_left
from math import isqrt
from newton_neighbor_bit import seventh_root


def decode(n,p,v,k,ask):
    t,d,h=10**n,10**((3*n+6)//7),seventh_root(10**(2*n))
    m=20*p*d*d
    # left endpoint .7-z, and a rigorous upper bound on its displacement
    err=((h+1)**3*m+20*t-1)//(20*t)+(2*h+2)*m//(20*d)+1
    grid=sorted(((7*m//10-t*(c*d-v)**2)%m,c) for c in range(1,h+1))
    grid=[(grid[-1][0]-m,grid[-1][1])]+grid+[(grid[0][0]+m,grid[0][1])]
    def nearest(a):
        j=bisect_left(grid,(a%m,0))
        x,c=min(grid[j-1:j+1],key=lambda z:abs(z[0]-a%m))
        return a-a%m+x,c
    lo=hi=None
    for i in range(40):
        x,c=nearest(i*m//40)
        if not ask(c):
            continue
        if lo is None:
            lo,hi=x-err,x+m//10+err
        else:
            x+=((lo-x+m//2)//m)*m
            lo,hi=max(lo,x-err),min(hi,x+m//10+err)
        assert lo<=hi
        if hi-lo<m//13:
            break
    assert lo is not None and hi-lo<m//13
    for _ in range((10**k).bit_length()+n):
        if lo*10**k//m==hi*10**k//m:
            return (lo*10**k//m)%10**k
        x,c=nearest((lo+hi)//2)
        assert x-m//10+err<lo<=hi<x+m//10-err
        if ask(c):
            lo=max(lo,x-err)
        else:
            hi=min(hi,x+err)
        assert lo<=hi
    return None


if __name__=='__main__':
    for n in (12,14,16,18,20):
        t,d,k=10**n,10**((3*n+6)//7),n//7
        p=isqrt(2*t*t)
        v=isqrt(2*(t*d)**2)-p*d
        queried=set()
        def ask(c):
            queried.add(c)
            return t**3//(p+c)%10==7
        word=decode(n,p,v,k,ask)
        actual=isqrt(2*(t*t*10**k//10)**2)%10**k
        assert word is None or word==actual
        print(n,seventh_root(t*t),len(queried),word,actual)
