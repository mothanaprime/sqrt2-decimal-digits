"""One predetermined fold, with sparse exceptions selected by integer arithmetic."""
from itertools import count
from math import isqrt
from folded_field_check import hits


def quadratics():
    # (a + sign*sqrt(b))/c, ordered by height. Repetitions do no harm.
    for H in count(2):
        for b in range(2,H+1):
            if isqrt(b)**2==b:
                continue
            for c in range(1,H+1):
                for a in range(-H,H+1):
                    if max(abs(a),b,c)==H:
                        for sign in (1,-1):
                            yield a,sign,b,c


def nearest(t, scale):
    a,sign,b,c = t
    u = isqrt(4*scale*scale*b)
    return (2*scale*a+c+(u if sign==1 else -u-1))//(2*c)


def schedule(limit):
    last = 0
    for r,t in enumerate(quadratics(),1):
        j = max(last+1,2**r)
        if j>limit:
            return
        h = 10**(j-1)
        p = nearest(t,h)
        while j<=limit:
            h *= 10
            z = nearest(t,h)
            d = z-10*p
            if d:
                yield j,d,t
                last = j
                break
            p = z
            j += 1
        else:
            return


def check(N=300):
    L = 2*N+3
    special = list(schedule(L))
    up = {j for j,d,t in special if d==1}
    digits = str(isqrt(2*10**(2*L)))[1:]
    y = ''.join(('8' if j in up else '6') if x=='7' else x
                for j,x in enumerate(digits,1))
    passed = []
    for n in range(1,N+1):
        h = hits(n,y[n:2*n+3])
        assert h in (0,1)
        if h:
            passed.append(n)
        else:
            assert '7' in digits[n:2*n+3]
    print('scheduled positions and balanced digits:',[(j,d) for j,d,t in special])
    print('fold to 8 at',sorted(up))
    print('nonempty rows:',passed)
    print('nonempty despite a 7:',[n for n in passed if '7' in digits[n:2*n+3]])


if __name__=='__main__':
    check()
