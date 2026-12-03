"""Single 7->6 stream. Exact Pell inversion, no comparison to the other stream."""
from digit_residue_states import digits
from folded_root_columns import roots

def even_order(v):
    assert v
    parity = 0
    while v % 10 == 0:
        v //= 10
        parity ^= 1
    return not parity

def run(N=1000):
    s = ''.join(map(str,digits(2*N+3)[1:]))
    for extra in (1,2,3):
        p=b=1
        prev=None
        good=spurious=0
        for n in range(1,N+1):
            T=10**n
            q=T*10**extra
            while b<=2*q:
                p,b=p+2*b,p+b
            raw=s[n:2*n+extra]
            w=int(raw.replace('7','6'))
            H=min(2*T-1,q//300)
            vs=[v for v in roots(w,q,T,p,b) if v>=T-H and
                (v==T or even_order(v))]
            assert len(vs)<=1
            clean='7' not in raw
            assert (T in vs)==clean
            if prev is not None:
                old,ok=prev
                assert bool(old and vs)==(ok and clean)
                if old and vs:
                    assert 10*old[0]==vs[0]==T
            prev=vs,clean
            good+=bool(vs)
            spurious+=bool(vs) and not clean
        print(extra,N,good,spurious)

if __name__=='__main__':
    run()
