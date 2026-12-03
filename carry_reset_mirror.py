"""Exact reset-square identities at the first N positions of sqrt(2)."""
from math import isqrt


def convolution(x, y):
    return [sum(x[i]*y[j-i] for i in range(j+1)) for j in range(len(x))]


def coefficients(a, g):
    p = [v//20 for v in (t+g for t in a)]
    f = [20*p[0]-g]+[20*(b-10*c)+9*g for c,b in zip(p,p[1:])]
    h = convolution(f, f)
    h[0] -= 800
    for j in range(1, len(h)):
        h[j] += 10*h[j-1]
    return f, h


def direct(a, middle):
    f, b = coefficients(a, middle)
    _, c = coefficients(a, middle-1)
    _, d = coefficients(a, middle+1)
    return f, [x-2*y+z-2*(1-9*j) for j,(x,y,z) in enumerate(zip(c,b,d))]


def main(n=1000):
    a = [isqrt(800*100**j) for j in range(n)]
    g, left = direct(a, 5)
    _, right = direct([-v-1 for v in a], 15)
    u = [int(15 <= t % 20 < 16) for t in a]
    v = [int(t % 20 == 14) for t in a]
    w = [y-x for x,y in zip(u,v)]
    gw = convolution(g,w)
    uu, vv = convolution(u,u), convolution(v,v)
    count = signed = previous = previous_w = 0
    for j in range(n):
        assert u[j]+v[j] == int((a[j]//2)%10 == 7)
        count += u[j]+v[j]
        signed += w[j]
        h = 400*(uu[j]+vv[j])-40*count
        assert left[j] == 40*gw[j]+h-10*previous
        assert right[j]-left[j] == 800*(signed-10*previous_w)
        previous, previous_w = h, signed
    print(n, count, max(map(abs,left)), max(map(abs,right)))


if __name__ == '__main__':
    main()
