from decimal import Decimal, localcontext
import sys

def digits(n):
    with localcontext() as c:
        c.prec=2*n+12
        c.Emax=c.prec+10
        x=Decimal(2).sqrt()
        a=x.scaleb(n+1).to_integral_value(rounding='ROUND_FLOOR')
        v=Decimal(2).scaleb(2*n+2)
        c.clear_flags()
        assert a*a<v<(a+1)*(a+1)
        assert not any(c.flags.values())
        return format(a,'f')[1:]

def signs(n):
    x=digits(n)
    return [0 if d!='7' else 1 if e<'5' else -1 for d,e in zip(x,x[1:])]

if __name__=='__main__':
    n=int(sys.argv[1]) if len(sys.argv)>1 else 2000000
    w=signs(n)
    for k in sorted({min(n,1000000),n}):
        v,u=w[:k].count(1),w[:k].count(-1)
        print(k,v,u,720*max(v,u))
