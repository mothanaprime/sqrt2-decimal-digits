"""Check the cumulative convex identity exactly in Z[√2], coefficient by coefficient."""
from fractions import Fraction as Q
from math import isqrt, factorial
from carry_reset_mirror import direct, convolution


def check(n=1000):
    floors = [isqrt(800*100**j) for j in range(n)]
    _, left = direct(floors, 5)
    _, right = direct([-a-1 for a in floors], 15)
    w = [int(a%20 == 14)-int(a%20 == 15) for a in floors]
    s = list(map(abs,w))
    # 4t_j = d_j + h_j √2.
    d = [1-4*((a+5)//20)-v for a,v in zip(floors,w)]
    h = [4*10**j for j in range(n)]
    diff = [y-x for x,y in zip(left,right)]
    dw,hw = convolution(d,w),convolution(h,w)
    dl,hl = convolution(d,diff),convolution(h,diff)
    k = area = signed = pairs = total = 0
    for j,u in enumerate(convolution(s,s)):
        k += s[j]
        area += k
        signed += w[j]
        pairs += u
        total += left[j]
        # 5R_j in the same basis.
        r0,r1 = 5*u-k-5*dw[j],-5*hw[j]
        assert 4*(360*area-1800*pairs) == 4*total+dl[j]-1600*r0-8000*dw[j]
        assert 0 == hl[j]-3200*signed-1600*r1-8000*hw[j]
    for x in (Q(1,2), Q(9,10), Q(999,1000)):
        z = total_d = 0
        for a,b,v in reversed(list(zip(left,right,s))):
            z = x*z+v
            total_d = x*total_d+max(a,b)
        assert total_d >= 360*(z-k*x**n)/(1-x)-1800*z*z-20000*z
    print(n,k,area,pairs,360*area-1800*pairs)


def constants():
    # All exponents below are positive, so partial sums are lower bounds.
    def lo(x):
        return sum(x**j/factorial(j) for j in range(16))
    e = lo(Q(1))
    b = Q(".136")
    assert Q(80,30000*200328)>Q("1e-8")
    assert e*(360-Q(".0048"))/7200>Q(".13591")
    for t in (Q(".9"),Q("1.1")):
        assert lo(t)*(360-Q(".0048"))/(7200*t)>b
    eps = 30000*b*Q("1e-8")/1800
    assert eps<Q("2.27e-8")
    assert 4*b*(b-e/20)/lo(Q("1.8"))+eps<Q("8e-6")
    # Geometric bound on the omitted exponential tail.
    t = Q("2.2")
    assert lo(t)+t**16/factorial(16)/(1-t/17)<10
    assert (Q(".13591")-Q(".01"))/40-b/100>Q(".0017")


if __name__ == '__main__':
    constants()
    check()
