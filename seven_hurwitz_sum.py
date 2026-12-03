"""Numerical illustration only. The uniform error theorem has its own proof."""
import cmath
import math

LOG10 = math.log(10)
BERNOULLI = (1/6, -1/30, 1/42, -1/30, 5/66, -691/2730, 7/6, -3617/510)


def zeta_it(t, a, stretch):
    """Euler--Maclaurin approximation to Hurwitz zeta at s=it."""
    s = 1j*t
    m = max(48, math.ceil(stretch*abs(t)))
    x = m+a
    tail = cmath.exp(-s*math.log(x))
    result = tail*(x/(s-1)+0.5)
    term = tail*s/x
    for j, b in enumerate(BERNOULLI, 1):
        result += b*term/math.factorial(2*j)
        term *= (s+2*j-1)*(s+2*j)/(x*x)
    terms = [cmath.exp(-s*math.log(k+a)) for k in range(m)]
    return result + complex(math.fsum(z.real for z in terms),
                            math.fsum(z.imag for z in terms))


def samples(stretch):
    # Each pair gives x and floor(1000*x) exactly in the second coordinate.
    xs = [(math.sqrt(2), math.isqrt(2*10**6)), (16/9, 16000//9),
          (1.8, 1800)]
    spectra = [0j]
    for n in range(1,1000):
        t = 2*math.pi*n/LOG10
        spectra.append((zeta_it(t,.7,stretch)-zeta_it(t,.8,stretch))/(1j*t))
    out = []
    for x, floor1000 in xs:
        for H in range(1,4):
            N = 10**H
            terms = ((1-n/N)*(spectra[n] *
                     cmath.exp(2j*math.pi*n*math.log(x)/LOG10)).real
                     for n in range(1,N))
            predicted = ((H+math.log(x)/LOG10-.5)/10
                         +(math.lgamma(.7)-math.lgamma(.8)
                           +2*math.fsum(terms))/LOG10)
            actual = str(floor1000//(1000//N))[1:].count('7')
            assert abs(actual-predicted)<3.4
            out.append((x,H,actual,predicted))
    return out


if __name__=='__main__':
    for row, check in zip(samples(1.5), samples(2.0)):
        assert abs(row[-1]-check[-1])<1e-8
        print('%14.10f %d %d % .9f' % row)
