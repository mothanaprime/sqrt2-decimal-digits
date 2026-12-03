"""Compute the redundant square carries and check both exact count identities."""
from math import isqrt
from carry_shift_order import conv

B, D = 100, 99


def inputs(s, n):
    scale = 10**s * B**n
    prefix = isqrt(2 * scale**2)
    # At the first unread block, compare its entire tail with 74/99.
    next_mid = isqrt(2 * (D * scale)**2) - D * prefix >= 74
    digits = []
    for _ in range(n):
        prefix, digit = divmod(prefix, B)
        digits.append(digit)
    digits.reverse()
    mid = [next_mid]
    for digit in reversed(digits):
        mid.append(digit > 74 or (digit == 74 and mid[-1]))
    mid.reverse()
    return prefix, digits, mid


def carries(s, integer, digits, a, flags, limit, reverse=False):
    # Only n-1 fractional blocks are needed for the first n carries.
    blocks = [integer + flags[0]]
    blocks.extend(v+a+flags[i+1]-B*flags[i] for i, v in enumerate(digits[:-1]))
    assert all(0 <= d <= limit for d in blocks[1:])
    if reverse:
        blocks = [-blocks[0]] + [B-d for d in blocks[1:]]
        a = B-a
    g = [D*d for d in blocks]
    g[0] -= a
    # Keep the possibly negative constant term out of the unsigned packing.
    square = conv([0]+g[1:],[0]+g[1:])
    square[0] = g[0]**2 - 2*D**2*10**(2*s)
    for i in range(1,len(g)):
        square[i] += 2*g[0]*g[i] + B*square[i-1]
    return square[:len(g)]


def second(left, centre, right, d, e):
    return [d*(r-c)-e*(c-l)-d*e*(d+e)*(1-D*i)
            for i,(l,c,r) in enumerate(zip(left,centre,right))]


def check(s,n):
    integer,digits,mid = inputs(s,n)
    flags = {t:[d>=t for d in digits] for t in (70,75,80)}
    def row(a,f,limit,reverse=False):
        return carries(s,integer,digits,a,f,limit,reverse)

    narrow = {}
    for rev in (False,True):
        l,r = row(20,flags[80],100,rev),row(30,flags[70],100,rev)
        for a in (25,26):
            narrow[rev,a] = second(l,row(a,mid,100,rev),r,a-20,30-a)
    wide = {}
    centre = row(26,flags[75],102)
    for d in (4,5):
        l,r = row(26-d,flags[80],102),row(26+d,flags[70],102)
        wide[d] = [r[i]-2*centre[i]+l[i]-2*d*d*(1-D*i) for i in range(n)]
    positive = second(row(20,flags[80],101),row(21,flags[80],101),
                      row(30,flags[70],101),1,9)
    lower = second(row(25,mid,100),row(26,mid,100),row(30,flags[70],100),1,4)
    upper = second(row(26,mid,100,True),row(25,mid,100,True),
                   row(20,flags[80],100,True),1,5)
    count=0
    low=high=0
    for i,digit in enumerate(digits):
        mark = int(digit//10==7)
        value = mark-D*count
        delta = {a:narrow[True,a][i]-narrow[False,a][i] for a in (25,26)}
        assert delta[26]-delta[25] == 2*B*D*value
        assert wide[5][i]-wide[4][i] == -2*D*value
        assert upper[i] >= 2*D**2*high-3200*D*int(mid[i] and not flags[80][i])
        low += flags[70][i]-mid[i]
        high += mid[i]-flags[80][i]
        count += mark
        assert low+high == count
        assert lower[i] >= 138*D*low
        assert positive[i]>=138*D*count
        assert max(abs(v[i]) for v in narrow.values()) <= 1225*D**2*count
    print('phase',s,'blocks',n,'count',count,'final signal',value)
    print('narrow final', {k:v[-1] for k,v in narrow.items()})
    print('wide final', {k:v[-1] for k,v in wide.items()})
    print('positive, lower, upper; counts',positive[-1],lower[-1],upper[-1],low,high)


if __name__=='__main__':
    import sys
    for phase in (0,1):
        check(phase,int(sys.argv[1]) if len(sys.argv)>1 else 10000)
