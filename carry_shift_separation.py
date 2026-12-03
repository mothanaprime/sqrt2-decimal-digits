"""Integer checks for the two-shift decoder and the actual signed square carries."""
from math import isqrt

def pair_table(d):
    # A common grid refines both floors for x and x+d/99.
    table = {}
    for j in range(9900):
        b = j//99
        c = ((j+100*d)%9900)//99
        table.setdefault((b%97,c%97),set()).add(b)
    return max(map(len,table.values()))

def check_carries(s,A,N=96):
    # Extract leading base-100 blocks by exact irrational floor operations.
    D=99
    def prefix(j):
        t=100**j
        return (isqrt(2*(10**s*t*D)**2)+t*A)//D
    b=[prefix(0)]+[prefix(i)-100*prefix(i-1) for i in range(1,N+1)]
    g=[D*t for t in b]
    g[0]-=A
    c=0
    for j in range(N+1):
        r=sum(g[i]*g[j-i] for i in range(j+1))-(2*D*D*10**(2*s) if j==0 else 0)
        c=100*c+r
        # Independent evaluation of the lower triangle via true prefixes.
        v=sum(g[i]*(D*prefix(j-i)-A*100**(j-i)) for i in range(j+1))
        assert c==v-2*D*D*10**(2*s)*100**j
        if j and A in (23,24,25,26) and b[j]%97<3:
            assert isqrt(2*10**(2*(s+2*j-1)))%10==7

if __name__=='__main__':
    bad=[d for d in range(99) if pair_table(d)>1]
    assert bad==[0,1,2,97,98]
    print('ambiguous offsets',bad)
    for s in (0,1):
        for a in range(99):
            check_carries(s,a)
    print('198 shifted square-carry streams checked through index 96')
