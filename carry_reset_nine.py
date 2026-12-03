"""Read a decimal prefix from reset residues and one final bit."""
from math import isqrt
from carry_reset_mirror import direct, convolution


def decode(report, end):
    n = len(report)
    diff = [x-y for x,y in zip(report, [0]+report)]
    assert all(d % 80 == 0 for d in diff)
    s = [(-d//40) % 5 for d in diff]
    v = [(d//80 % 2) ^ s[j//2] for j,d in enumerate(diff)]
    assert all(0 <= a <= b <= 1 for a,b in zip(v,s))
    w = [2*a-b for a,b in zip(v,s)]
    a = next(i for i,x in enumerate(w) if x)
    area = prev = 0
    g = []
    for j,(ss,ww) in enumerate(zip(convolution(s,s),convolution(w,w))):
        area += s[j]
        h = 5*(ss+ww)-area
        gw = report[j]*pow(40,-1,9)-h+10*prev
        prev = h
        if j >= a:
            g.append(w[a]*(gw-sum(w[j-i]*x for i,x in enumerate(g))) % 9)
    digits = []
    for j in range(len(g)-1,0,-1):
        if s[j-1]:
            d,b = 7,int(w[j-1]<0)
        else:
            t = ((g[j]-45)*pow(20,-1,9)-end+2)%9-2
            b = int(t<0)
            d = t+10*b
        assert (45+20*(d-10*b+end)-g[j])%9 == 0
        digits.append(str(d))
        end = b
    return ''.join(reversed(digits))


if __name__ == '__main__':
    n = 1000
    x = [isqrt(800*100**j) for j in range(n)]
    _,left = direct(x,5)
    report = [u%7200 for u in left]
    words = []
    for bit in (0,1):
        try:
            words.append(decode(report,bit))
        except AssertionError:
            continue
    truth = str(isqrt(2*100**n))[1:]
    a = truth.index('7')
    assert decode(report,int(x[n-a-1]%20>=15)) == truth[:n-a-1]
    print(n,a,len(set(words)),n-a-1)
