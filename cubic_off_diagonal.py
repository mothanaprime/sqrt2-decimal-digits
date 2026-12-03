"""Four auxiliary streams, no raw sqrt(2) digit in the detector."""
from math import isqrt
import sys

P = {(0, 0, 0): 6293,
 (0, 0, 1): -4167,
 (0, 0, 2): -17235,
 (0, 0, 3): 140580,
 (0, 0, 4): -129465,
 (0, 1, 2): -151713,
 (0, 1, 3): 233280,
 (0, 1, 4): -81567,
 (0, 2, 2): 203958,
 (0, 2, 3): 40905,
 (0, 2, 4): -72333,
 (0, 3, 3): -533061,
 (0, 3, 4): 152361,
 (0, 4, 4): 208170,
 (1, 1, 2): 144342,
 (1, 1, 3): -288684,
 (1, 1, 4): 144342,
 (1, 2, 2): -83106,
 (1, 2, 3): -83835,
 (1, 2, 4): 153819,
 (1, 3, 3): 206307,
 (1, 3, 4): -136323,
 (1, 4, 4): -56862,
 (2, 2, 2): -93312,
 (2, 2, 3): -107892,
 (2, 2, 4): 40824,
 (2, 3, 3): 119556,
 (2, 4, 4): -90396,
 (3, 3, 3): 212868,
 (4, 4, 4): -81648}

D = 2886840
L = 10


def tent_num(a, t):
    return max(0, min(9*a-6*t, 8*t-9*a))


def poly(x):
    return sum(c*x[i]*x[j]*x[k] for (i,j,k),c in P.items())


def check_identity():
    assert sum(map(abs,P.values())) < 2*D
    for i in range(180):
        row = [9,(2*i % 180)//18]+[((i+20*r)%180)//18 for r in range(1,4)]
        assert poly(row) == D*(i//18 == 7)
        for t in range(4):
            v = [9,18*t-9*(i//90)]+[9*t+r-9*((i+20*r)//180) for r in range(1,4)]
            affine = (0 if i<120 or i>=160 else (9*t-6 if i<140 else 8-9*t))
            assert poly(v) == D*affine


def digits(z, length):
    if length <= 1000:
        return str(z).zfill(length)
    half = length//2
    a,b = divmod(z,10**half)
    return digits(a,length-half)+digits(b,half)


def streams(length):
    t = 10**length
    # floor(t*(sqrt(2)+r/9)) by taking floor before dividing by 9.
    v = isqrt(162*t*t)
    vals = [isqrt(8*t*t)]+[(v+r*t)//9 for r in range(1,4)]
    return ['9'*length]+[digits(z%t,length) for z in vals]


def off(rows):
    # Exact numerator, denominator 10^(3L). Split the index triples
    # by the last position read. The all-equal triple is never added.
    totals = [0]*5
    result = 0
    for column in zip(*rows):
        new = list(map(int,column))
        old = [10*v for v in totals]
        result *= 1000
        for (i,j,k),c in P.items():
            a,b,d = old[i],old[j],old[k]
            x,y,z = new[i],new[j],new[k]
            result += c*((a+x)*(b+y)*d+(a*b+a*y+x*b)*z-a*b*d)
        totals = [a+x for a,x in zip(old,new)]
    return 729*result


def escape(rows):
    assert all(len(s)==L for s in rows)
    t = 10**L
    val = off(rows)
    z = int(rows[1])
    # Compare val/(D*t**3) to each tent value with denominator 2*t.
    return all(1250*abs(2*val-D*t*t*tent_num(z+e*t,2*t)) > 2*D*t**3
               for e in (0,1))


def sample(N=4000):
    length = N+L+2
    data = streams(length)
    out = [escape([s[n:n+L] for s in data]) for n in range(N+2)]
    # The true digit is used only for independent verification.
    truth = digits(isqrt(2*10**(2*length)),length+1)[1:]
    seven = [n for n in range(N) if truth[n]=='7']
    missed = [n for n in seven if not out[n]]
    assert all(not hit or truth[n]=='7' for n,hit in enumerate(out))
    assert all(out[n+2] for n in missed)
    print('positions',N,'escapes',sum(out[:N]),'sevens',len(seven),
          'missed positions (one-based)',[n+1 for n in missed][:20])
    for n in missed[:3]:
        print(n+1,truth[n:n+L],out[n:n+3])


if __name__ == '__main__':
    check_identity()
    sample(int(sys.argv[1]) if len(sys.argv)>1 else 4000)
