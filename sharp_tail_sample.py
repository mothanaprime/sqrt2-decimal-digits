"""Minimum primitive height for degree <= 2 in a sqrt(2) tail cylinder."""
from math import gcd, isqrt


def search(n, length, cap, allow_self):
    t, den = 10**n, 10**length
    p = isqrt(2*t*t)
    lo = isqrt(2*(t*den)**2) - p*den
    hi = lo+1
    exact = (1, 2*p, p*p-2*t*t)
    best = None
    for a in range(cap+1):
        for b in range(-cap, cap+1):
            if not a and b <= 0:
                continue
            if best and max(a, abs(b)) > best[0]:
                continue
            # On [lo/den,hi/den] the derivative is bounded by 2a+|b|.
            base = a*lo*lo+b*lo*den
            radius = (2*a+abs(b))*den
            for c in range(max(-cap, -((base+radius)//den**2)),
                           min(cap, (radius-base)//den**2)+1):
                if gcd(gcd(a,b),c) != 1:
                    continue
                if not allow_self and (a,b,c) == exact:
                    continue
                left = base+c*den**2
                right = a*hi*hi+b*hi*den+c*den**2
                if not a:
                    ok = left <= 0 < right
                else:
                    disc = b*b-4*a*c
                    if disc <= 0 or isqrt(disc)**2 == disc:
                        continue
                    ok = (left*right < 0 or
                          (left > 0 and right > 0 and 2*a*lo < -b*den < 2*a*hi))
                if ok:
                    ans = (max(a,abs(b),abs(c)), (a,b,c))
                    best = min(best,ans) if best else ans
    return best


def minimum(n, length, allow_self):
    cap = 1
    while True:
        result = search(n,length,cap,allow_self)
        if result:
            return result
        cap *= 2


if __name__ == "__main__":
    for n,h in [(i,i) for i in range(1,7)]+[(1,4),(1,5),(1,6),(2,7)]:
        print(n,h,minimum(n,h,False),minimum(n,h,True))
