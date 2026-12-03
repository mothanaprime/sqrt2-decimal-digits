"""Enumerate fixed-sqrt(2) centers at radius 1/(L*10**h) with integer arithmetic."""
import argparse
from collections import Counter
from math import isqrt


def pell_scales(start, stop):
    q = 10**start
    m, n = 1, 0
    for h in range(start, stop):
        while 2 * (3*m + 4*n) <= q:
            m, n = 3*m + 4*n, 2*m + 3*n
        yield h, q, m, n
        q *= 10


def nearest_root(b):
    z = isqrt(2*b*b)
    return z + (8*b*b > (2*z+1)**2)


def within_norm(a, b, norm, scale):
    # scale*norm <= a+b*sqrt(2), equivalent to scale*|a-b*sqrt(2)| <= 1.
    v = scale*norm-a
    return v <= 0 or v*v <= 2*b*b


def hits(q, m, n, length):
    # floor((q/W)*10**length), with W=m+n*sqrt(2). Its shorter truncations
    # give the exact floors for every r in the window, even for small h.
    d = q*10**length
    z = d if n == 0 else m*d - isqrt(2*(n*d)**2) - 1
    pairs = set()
    power = 1
    for r in range(1, length+1):
        power *= 10
        lower = z//(10**(length-r))
        for b in range(lower, lower+8):
            a = nearest_root(b)
            norm = abs(a*a-2*b*b)
            if not within_norm(a, b, norm, length):
                continue
            den, p = n*a+m*b, m*a+2*n*b
            ell = den-q*power
            if 0 < ell < q and ell % 10 and within_norm(p, den, norm, length*q):
                pairs.add((r, ell))
    return pairs


def brute(q, length):
    out = set()
    for r in range(1, length+1):
        for ell in range(1, q):
            if ell % 10 == 0:
                continue
            b = q*10**r+ell
            a = nearest_root(b)
            den = length*q
            if (den*a-1)**2 <= 2*(den*b)**2 <= (den*a+1)**2:
                out.add((r, ell))
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--start', type=int, default=1000)
    parser.add_argument('--stop', type=int, default=2000)
    parser.add_argument('--lengths', type=int, nargs='+', default=[12, 24, 48])
    args = parser.parse_args()
    if not 1 <= args.start < args.stop or min(args.lengths) < 3:
        parser.error('require 1 <= start < stop and L >= 3')
    for h, q, m, n in pell_scales(1, 5):
        for length in [3, 5, 12]:
            assert hits(q,m,n,length) == brute(q,length), (h,length)
    print('Brute checks passed for h=1,2,3,4 and L=3,5,12.', flush=True)
    counts = {length: Counter() for length in args.lengths}
    repeats = Counter()
    previous = {}
    adjacent_zeros = Counter()
    adjacent_products = Counter()
    for _, q, m, n in pell_scales(args.start, args.stop):
        for length, histogram in counts.items():
            found = hits(q, m, n, length)
            count = len({ell for _, ell in found})
            histogram[count] += 1
            repeats[length] += len(found)-count
            if length in previous:
                adjacent_zeros[length] += (previous[length] == count == 0)
                adjacent_products[length] += previous[length]*count
            previous[length] = count
    for length, histogram in counts.items():
        total = sum(k*v for k,v in histogram.items())
        squares = sum(k*k*v for k,v in histogram.items())
        print(f'L={length}, histogram={dict(sorted(histogram.items()))}, '
              f'total={total}, squares={squares}, repeat_pairs={repeats[length]}, '
              f'adjacent_zero_pairs={adjacent_zeros[length]}, '
              f'adjacent_product_sum={adjacent_products[length]}')


if __name__ == '__main__':
    main()
