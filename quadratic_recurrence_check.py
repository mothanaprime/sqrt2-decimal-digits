"""Exact finite lower bounds for arbitrary real homogeneous recurrences."""
from math import isqrt
import sys
if hasattr(sys,'set_int_max_str_digits'):
    sys.set_int_max_str_digits(0)

def walsh(a):
    h=1
    while h<len(a):
        for i in range(0,len(a),2*h):
            for j in range(i,i+h):
                u,v=a[j],a[j+h]
                a[j],a[j+h]=u+v,u-v
        h*=2

def check(bits,p):
    a=[0]*(2**(p+1))
    m=len(a)-1
    v=0
    for i,b in enumerate(bits):
        v=(2*v+b)&m
        if i>=p:a[v]+=1
    n=sum(a)
    assert n==len(bits)-p
    walsh(a)
    assert sum(z*z for z in a)>0 and a[0]==n
    h=max(a[1:])
    k=a.index(h,1)
    errors=(n-h)//2
    # Independent bit-slice evaluation of the extremizing binary equation.
    t=int(''.join(map(str,bits)),2)
    z=0
    for j in range(p+1):
        if k>>j&1:z^=t>>j
    assert bin(z&((1<<n)-1)).count('1')==errors
    print('rows',n,'minimum binary failures',errors,'mask',k,'ties',a[1:].count(h))

if __name__=='__main__':
    n=10**6
    t=2*10**(2*n)
    v=isqrt(t)
    assert v*v<t<(v+1)**2
    s=str(v)[1:]
    assert len(s)==n
    print('7 count',s.count('7'))
    check([int(d)%2 for d in s],19)
    check([int(d=='7') for d in s],19)
