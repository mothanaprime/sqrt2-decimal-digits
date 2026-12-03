"""Certified lower and upper brackets. No floating-point or LP solver needed."""
from fractions import Fraction as Q
from math import isqrt
from pell_nine_harmonics import S, I, cosine
from pell_three_column_resonance import K, rows
from digit_residue_states import digits
D=10**12
C=[-36221986475,-106389048446,-136137026817,-14400718215,
   -25314794942,125169095238,125980060742,4559491804,
   -2680170452,-143718709273,-133998672449,-6766007896,
   -3174671537,98737643757,70030017351,-9219957422,
   -10270337359,-48540626068]
P=list(zip(C[::2],C[1::2]))
ORB=[
 ('008069698',44896734066),('008069698069698',102161925522),
 ('0080698',52281169014),('06161525251698',1251961187),
 ('061615252518069698',41405032933),('061615942525251698',18454612802),
 ('06161608069698',173626521201),('0616161525251698',77170469357),
 ('1525251616',39447049197),('15252516161591616',66877328067),
 ('15934342525251616',6289481917),('159343433434342616',22510885261),
 ('2434342525',76337356261),('243434252525',99620355885),
 ('24343433434342525',7410221492),('33434',83710815716),('8',86548080123)]
R=35863600000  # final threshold times D
def pair(t):
    return cosine(t),cosine(t-Q(1,4))

def lower():
    lens=[isqrt(a*a+b*b)+1 for a,b in P]
    assert sum(lens)<=D and sum(j*j*w for j,w in enumerate(lens,1))<26*D
    assert sum(abs(c) for c in C)<2*D
    n=10000
    size=10*n
    z,w=pair(Q(1,size))
    assert z.h-z.l<10**4 and w.h-w.l<10**4
    a,b=z.l,w.l
    x,y=S,0
    roots=[]
    # At step k <= 100000, norm error <= k*40010/S by induction.
    for i in range(size):
        roots.append((x,y))
        x,y=(x*a-y*b)//S,(x*b+y*a)//S
    assert 2*D*size*40010 < S
    edges=[]
    for i in range(size):
        score=0
        for j,(a,b) in enumerate(P,1):
            x,y=roots[j*i%size]
            score+=a*x+b*y
        # upper bound in units of 1/D, including root error and interpolation
        score=score//S+2+R+13000
        if 7*n<i<8*n:
            score-=6*D//5
        edges.append((i//10,(i//10+1)%n,i%10,i%n,score))
    # Find an integer potential via min updates. Extra slack is optional.
    h=[0]*n
    for _ in range(115):
        g=h.copy()
        for i,j,r,t,a in edges:
            b=((10-r)*h[i]+r*h[j])//10-a-87000
            if b<g[t]:g[t]=b
        h=g
    slack=min((10-r)*h[i]+r*h[j]-10*(a+h[t]) for i,j,r,t,a in edges)
    assert slack>=0 and max(h)-min(h)<21*D//100
    print('lower mesh slack in units of 1/(10D), potential range in units of 1/D:',slack,max(h)-min(h))

def upper():
    bound=Q(35865029,10**9)
    total=sum(w for _,w in ORB)
    for j in range(1,10):
        u=v=0
        for s,w in ORB:
            assert '7' not in s and w>0
            for i in range(len(s)):
                x,y=pair(Q(j*int(s[i:]+s[:i]),10**len(s)-1))
                u=u+I(Q(w,total*len(s)))*x
                v=v+I(Q(w,total*len(s)))*y
        m=max(abs(u.l),abs(u.h))**2+max(abs(v.l),abs(v.h))**2
        assert m<bound**2*S**2
        print('harmonic',j,'norm <',(isqrt(m)*10**12//S+1),'/10^12')

def sample(N):
    actual=digits(N+3)
    score=I(0)
    for n,r in rows(N):
        y=sum(k*z for k,z in zip(K,r))
        score=score+I(Q(R,D))
        for j,(a,b) in enumerate(P,1):
            x,z=pair(j*y)
            score=score+I(Q(a,D))*x+I(Q(b,D))*z
        if n in (100,1000,N):
            # (6/5)A >= score - 1/4.
            count=max(0,-((S-4*score.l)*5//(24*S)))
            truth=actual[3:n+3].count(7)
            assert count<=truth and score.h-score.l<S//1000
            print(n,score.l*1000//S,-((-score.h*1000)//S),count,truth)

if __name__=='__main__':
    lower()
    upper()
    sample(3000)
