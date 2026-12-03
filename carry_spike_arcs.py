"""Finite checks. Zero-based E_{j+1}. All comparisons use integers."""
from carry_shift_order import stream
from collections import Counter
from math import isqrt

def arc(a,d):
    v=sorted({0}|{i%d for i in a})
    return d-max(y-x for x,y in zip(v,v[1:]+[d]))
def test(s,n=4096):
    A,B,C=[stream(s,a,n+1)[1] for a in (20,24,28)]
    E=[x-2*y+z-32*(1-99*j) for j,(x,y,z) in enumerate(zip(A,B,C))]
    assert all(x%99==0 for x in E)
    F=[x//99 for x in E]
    W=[{0:0,40:-1,43:1}[x%99] for x in F]
    assert W.index(1)==(5,21)[s]
    assert all((x%2)==(0 if i%2 else abs(W[i//2])) for i,x in enumerate(F))
    S={i for i,x in enumerate(E) if abs(x)>=4257}
    assert all(i in S or 2*i in S for i,x in enumerate(F[:n//2+1]) if x)
    # Theoretical L=ceil(log_100(10^20 (m+1)^3)).
    m=n//2
    L=0
    while 100**L<10**20*(m+1)**3:L+=1
    tests=0
    for d in range(2*L+1,n//3+1):
        w=arc(S,d)
        assert 4*w+2*L>=d
        tests+=1
    # Best possible arbitrary periodic template, no restrictions on its alphabet.
    def cost(p):
        return n+1-sum(max(Counter(E[j::p]).values()) for j in range(p))
    print('phase',s,'spikes',len(S),'moduli',tests,'best (errors,period)',min((cost(p),p) for p in range(1,isqrt(n)+1)))
if __name__=='__main__':
    for s in (0,1):test(s)
