"""Independent integer lattice check. Only the indicated 24 digits are supplied."""
from math import isqrt
from collections import Counter

PREFIX = '414213562373095048801688'


def det(u, v):
    return u[0]*v[1]-u[1]*v[0]


def norm(u):
    return u[0]**2+u[1]**2


def reduce_basis(u, v):
    while True:
        if norm(u) > norm(v):
            u, v = v, u
        t = norm(u)
        h = (2*(u[0]*v[0]+u[1]*v[1])+t)//(2*t)
        if not h:
            return (u, v) if det(u,v)>0 else (v,u)
        v = v[0]-h*u[0], v[1]-h*u[1]


def candidates(n, l, h):
    T = 10**n
    q = T**3
    A = isqrt(8*T*T)
    B = 5*T*q+(A+2)*q*(h-l)
    u,v = reduce_basis((B,A*l*q),(0,A*q*q))
    D = det(u,v)
    R = A*B
    z = (0,A*l*l)
    def span(w, center):
        rad = R*(abs(w[0])+abs(w[1]))
        return range(-((rad+center)//D),(rad-center)//D+1)
    for i in span(v,det(z,v)):
        for j in span(u,det(u,z)):
            x = z[0]+i*u[0]+j*v[0]
            y = z[1]+i*u[1]+j*v[1]
            if max(abs(x),abs(y))>R:
                continue
            a = x//B
            c = (y//A-l*l-a*l*q)//(q*q)
            assert x==B*a and y==A*(l*l+a*l*q+c*q*q)
            yield a,c


def cut(n, l, h, a, c):
    q = 10**(3*n)
    E = 5*10**n*q
    for lo,hi,sign in [(l,min(h,(-a*q)//2),-1),(max(l,(-a*q)//2+1),h,1)]:
        def first(bound):
            i,j = lo,hi+1
            while i<j:
                k = (i+j)//2
                if sign*(k*k+a*q*k+c*q*q)<bound:
                    i = k+1
                else:
                    j = k
            return i
        x,y = first(-E),first(E+1)-1
        if x<=y:
            yield x,y


def run(end=25):
    p = int(PREFIX)
    assert (10**24+p)**2 < 2*10**48 < (10**24+p+1)**2
    rows = [(p*10**4,(p+1)*10**4-1,None)]
    margin = None
    switches = 0
    for n in range(8,end+1):
        q = 10**(3*n)
        new = []
        for x,y,old in rows:
            x,y = x*10000,(y+1)*10000-1
            assert x//q==y//q
            prefix,l = divmod(x,q)
            h = y%q
            m = min(l,q-h)*10**(n//2)//q
            margin = m if margin is None else min(margin,m)
            for a,c in candidates(n,l,h):
                for i,j in cut(n,l,h,a,c):
                    # Normalized polynomial on the full fractional word.
                    form = (10**n,a-2*prefix,prefix**2-a*prefix+c)
                    if old:
                        b,d,e = old
                        switches += form!=(10*b,10*d,100*e)
                    new.append((prefix*q+i,prefix*q+j,form))
        rows = sorted(new)
        assert all(x[1]<y[0] for x,y in zip(rows,rows[1:]))
    words = [str(t) for l,h,_ in rows for t in range(l,h+1)]
    certain = [i+1 for i,col in enumerate(zip(*words)) if i>=24 and set(col)=={'7'}]
    print('end, intervals, words, margin, switches:',end,len(rows),len(words),margin,switches)
    print('counts:',sorted(Counter(w[24:].count('7') for w in words).items()))
    print('forced positions:',certain)
    tab = {14:(38,0,7),15:(38,1,8),25:(38,5,17),100:(36,33,55)}
    if end in tab:
        ns = [w[24:].count('7') for w in words]
        assert (len(words), min(ns), max(ns)) == tab[end]
        assert (len(rows),margin,switches,certain)==(8,2373,0,[])
    return rows


if __name__=='__main__':
    import sys
    if hasattr(sys,'set_int_max_str_digits'):
        sys.set_int_max_str_digits(0)
    run(int(sys.argv[1]) if len(sys.argv)>1 else 25)
