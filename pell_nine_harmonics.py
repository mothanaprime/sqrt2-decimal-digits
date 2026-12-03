"""Rational enclosures for the signed nine-frequency Pell test."""
from fractions import Fraction as F
from math import factorial
from pell_three_column_resonance import K, rows, DIRECTIONS
from math import isqrt
from digit_residue_states import digits

S = 10**22

class I:
    """Endpoints in units of 1/S, rounded outward."""
    def __init__(self,a,b=None):
        if b is None:
            self.l,self.h = a*S//1,-((-a*S)//1)
        else:
            self.l,self.h=a,b
    def __add__(self,y):
        if not isinstance(y,I): y=I(y)
        return I(self.l+y.l,self.h+y.h)
    __radd__=__add__
    def __neg__(self):
        return I(-self.h,-self.l)
    def __sub__(self,y):return self+(-y)
    def __rsub__(self,y):return (-self)+y
    def __mul__(self,y):
        if not isinstance(y,I): y=I(y)
        p=[x*z for x in (self.l,self.h) for z in (y.l,y.h)]
        return I(min(p)//S,-((-max(p))//S))
    __rmul__=__mul__

def atan(q):
    t=sum(F((-1)**j,(2*j+1)*q**(2*j+1)) for j in range(20))
    return I(I(t).l,I(t+F(1,41*q**41)).h)
pi=16*atan(5)-4*atan(239)
assert 314*S//100<pi.l<pi.h<315*S//100
# Degree 38 with even Taylor remainder through order 39.
assert F(4**40,factorial(40))<F(1,10**20)
def cosine(t):
    x=2*pi*I((t+F(1,2))%1-F(1,2))
    v=x*x
    a=I(1)
    for j in range(19,0,-1):
        a=1-v*I(F(1,2*j*(2*j-1)))*a
    return a+I(-100,100)
def chain(x):
    a,b=I(1),x
    for _ in range(9):
        yield b
        a,b=b,2*x*b-a
c=cosine(F(1,20))
assert 0<c.l<c.h<95106*S//100000
w=[I(0),I(2)]
for j in range(2,10): w.append(2*c*w[-1]-w[-2])
assert all(a.l>0 for a in w[1:])

def arcs(N):
    # Extra five Pell updates give exactly j+10.
    p,q,t=1,0,1
    total=[[0,0],[0,0]]
    for l in range(2,N+2):
        t*=10
        while 2*(p*p+2*q*q)-1<25*t:
            p,q=3*p+4*q,2*p+3*q
        a,b=p,q
        for _ in range(5): a,b=3*a+4*b,2*a+3*b
        y=sum(k*F(t*(u*a+2*v*b),u*b+v*a) for k,(u,v) in zip(K,DIRECTIONS))%1
        j=99*y//1
        truth=isqrt(2*(99*10*t)**2)%99
        for i,h in enumerate((75,71)):
            assert (h<=j<h+4)==(h<=truth<h+4)
            total[l%2][i]+=int(h<=j<h+4)
    print('two arcs by parity',total)

def main(N):
    assert all((10*(2+9*i))%81%9==2 and (10*(2+9*i))//81!=7 for i in range(9))
    arcs(N)
    raw=digits(N+3)
    score=I(0)
    for n,r in rows(N):
        y=sum(k*z for k,z in zip(K,r))
        p=sum(a*b for a,b in zip(w[1:],chain(cosine(y-F(3,4)))))
        score=score+1-cosine(y)+(1+c)*p
        if n in (100,1000,3000,N):
            cert=max(0,-((6*S-score.l)//(82*S)))
            real=raw[3:n+3].count(7)
            assert cert<=real and score.h-score.l<S//1000
            print(n,'score in thousandths',score.l*1000//S,-((-score.h*1000)//S),'certified',cert,'actual',real)

if __name__=='__main__':
    import sys
    main(int(sys.argv[1]) if len(sys.argv)>1 else 3000)
