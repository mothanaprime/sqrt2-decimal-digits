"""Lower bound on MSD automaton states from an exact sqrt(2) prefix.

Use all complete levels of continuations for each positive prefix.
A signature is a breadth-first list of outputs, starting at the prefix itself.
Maximal distinct signatures are pairwise inconsistent.
"""
from decimal import Decimal, localcontext

def digits(n):
    with localcontext() as ctx:
        ctx.prec = 2*n+15
        ctx.Emax, ctx.Emin = 4*n+100, -4*n-100
        t = Decimal(10)**n
        a = (Decimal(2).sqrt()*t).to_integral_value(rounding='ROUND_FLOOR')
        assert a*a <= 2*t*t < (a+1)*(a+1)
        return bytes(int(c) for c in format(a, 'f'))

def count(d,p):
    data = bytes(x%p for x in d)
    n = len(data)-1
    # Recursively encode a complete tree by the root output and ordered child IDs.
    ids = list(data)
    classes = len(set(ids[1:]))
    rows = []
    h = 0
    while len(ids)>1:
        end = len(ids)//p
        extendible = len(set(ids[1:end]))
        rows.append((h,len(ids)-1,classes,classes-extendible))
        if end<=1:
            break
        names = {}
        new = [None]
        for i in range(1,end):
            key = (data[i],*ids[p*i:p*i+p])
            new.append(names.setdefault(key,len(names)))
        ids,classes = new,len(names)
        h += 1
    # Independent calculation from explicit suffix strings, no tree IDs.
    signatures = [b'']*(n+1)
    step = 1
    for height,last,total,added in rows:
        for i in range(1,last+1):
            signatures[i] += data[i*step:(i+1)*step]
        assert len(set(signatures[1:last+1]))==total
        assert total-len(set(signatures[1:(last+1)//p]))==added
        step *= p
    return sum(r[-1] for r in rows),rows

if __name__ == '__main__':
    import sys
    d = digits(int(sys.argv[1]) if len(sys.argv)>1 else 1000000)
    for p in (2,3,5,7):
        print(p,*count(d,p))
