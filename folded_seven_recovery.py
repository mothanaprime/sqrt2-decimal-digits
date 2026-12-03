"""Enumerate restorations using only one folded word and necessary prefix tests."""
from math import isqrt
import sys
from folded_quadratic_test import count


def restore(word,n,d):
    t = 10**n
    a = isqrt(8*t*t)
    states = [(0,())]
    q = 1
    for i,v in enumerate(word,1):
        q *= 10
        choices = [int(v),7] if v==d else [int(v)]
        states = [(w,at+((n+i,) if b==7 else ()))
                  for u,at in states for b in choices
                  for w in [10*u+b] if count(w,q,-a,a,5*t)]
    return [at for _,at in states]


if __name__ == '__main__':
    for n in (list(map(int,sys.argv[1:])) or [10,20]):
        raw = str(isqrt(2*10**(10*n)))[1+n:]
        for d in '68':
            word = raw.replace('7',d)
            choices = restore(word,n,d)
            assert tuple(n+i for i,v in enumerate(raw,1) if v=='7') in choices
            print(n,d,word.count(d),len(choices),min(map(len,choices)),max(map(len,choices)),choices[:1],flush=True)
