"""Exact Farey ancestors and their short-lag pairs for the sqrt(2) orbit."""
import argparse
from math import gcd, isqrt

import gmpy2
import numpy as np

from local_norm_factors import prefix_residues
from prime_stride_counts import certified_sqrt2, stride_groups, summarize


def farey_mesh(cap, grid):
    fractions = sorted((a * grid // y, y) for y in range(1, cap + 1)
                       for a in range(y + 1) if gcd(a, y) == 1)
    mesh, denominators = zip(*fractions)
    return np.array(mesh, dtype=np.int64), np.array(denominators, dtype=np.int64)


def tail_mesh(digits, size, width):
    data = np.frombuffer(digits.encode("ascii"), dtype=np.uint8) - ord("0")
    tails = np.zeros(size, dtype=np.int64)
    for h in range(width):
        tails = 10*tails + data[h:h + size]
    return tails


def exact_window(digits, i, d, y, k, width):
    """Compare using open rational enclosures for the two irrational tails."""
    while i+d+width <= len(digits):
        grid = 10**width
        raw = y*(int(digits[i+d:i+d+width]) - int(digits[i:i+width]))
        winding = (raw + grid//2)//grid
        gap = abs(raw-winding*grid)
        lo, hi = grid//(10**(k+1)), grid//(10**k)
        if gap+y <= lo or gap-y >= hi:
            return None
        if gap-y >= lo and gap+y <= hi:
            return winding
        width += 6
    raise ArithmeticError("certified prefix exhausted at a boundary")


def lag_ancestors(digits, k, d, tails, mesh, denominators, width):
    size, grid = 10**k, 10**width
    stop = size-d-1
    rows = {}
    unit = gmpy2.mpz(10)**d-1
    for start in range(1, stop, 200000):
        end = min(start+200000, stop)
        raw = tails[start+d:end+d] - tails[start:end]
        right = np.searchsorted(mesh, raw % grid)
        for indices in (right, np.maximum(right-1, 0)):
            y = denominators[indices]
            gap = abs((y*raw+grid//2) % grid-grid//2)
            for offset in np.flatnonzero((gap-y < grid//size) & (gap+y > grid//(10*size))):
                i, den = start+int(offset), int(y[offset])
                winding = exact_window(digits, i, d, den, k, width)
                if winding is None or gcd(winding, den) != 1:
                    continue
                p10 = den * (ord(digits[i+d-1])-ord(digits[i-1])) + winding
                if gcd(p10, 10) != 1:
                    continue
                if gmpy2.gcd(den * gmpy2.mpz(digits[i:i+d], 10) + winding, unit) != 1:
                    continue
                candidate = (den, winding)
                if i in rows and rows[i] != candidate:
                    raise ArithmeticError("overlapping primitive Farey intervals")
                rows[i] = candidate
    return rows


def profile(rows, hmax, stop):
    counts = [len(rows)]
    for h in range(1, hmax+1):
        pairs = {i for i in rows if i+h in rows}
        scaled = {i for i, (y, _) in rows.items() if y % (10**h) == 0 and i+h < stop}
        if pairs != scaled:
            raise ArithmeticError("ancestor pair identity failed")
        if h == hmax and {i+h for i in pairs} != {i for i, (y, _) in rows.items()
                                                  if i > h and y == 1}:
            raise ArithmeticError("terminal identity failed")
        counts.append(len(pairs))
    return counts


def census(digits, k, limit):
    size = 10**k
    hmax = (k-1)//2
    cap = 10**hmax
    width = k+6
    if cap * (10**width) >= 2**62:
        raise ValueError("scaled tail exceeds signed integer precision")
    mesh, denominators = farey_mesh(cap, 10**width)
    tails = tail_mesh(digits, size, width)
    r, primes = stride_groups(size, isqrt(size))
    mod = gmpy2.primorial(limit)
    baseline = {(i,d,q) for i,d,q,_ in summarize(k,digits)
                if hmax < i and i+d+1 < size}
    seen = set()
    totals = [0]*(hmax+1)
    rough_totals = [0]*(hmax+1)
    for q in primes:
        for t in range(1, r):
            d = q*t
            rows = lag_ancestors(digits,k,d,tails,mesh,denominators,width)
            stop = size-d-1
            full = profile(rows,hmax,stop)
            residues = prefix_residues(digits,{j for i in rows for j in (i,i+d)},mod)
            unit = (gmpy2.powmod(10,d,mod)-1) % mod
            rough = {}
            for i, (y,w) in rows.items():
                p = (y*(residues[i+d]-residues[i])+w) % mod
                den = y * gmpy2.powmod(10,i,mod) * unit % mod
                if gmpy2.gcd(p*p-2*den*den,mod) == 1:
                    rough[i] = (y,w)
                if i > hmax and y == 1:
                    seen.add((i,d,q))
            sifted = profile(rough,hmax,stop)
            totals = [x+y for x,y in zip(totals,full)]
            rough_totals = [x+y for x,y in zip(rough_totals,sifted)]
    if seen != baseline:
        raise ArithmeticError("terminal state disagrees with independent lag solver")
    print(f"k={k} T={cap} all={totals} norm_coprime_to_every_prime_le_{limit}={rough_totals}",
          flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("k",type=int,nargs="+")
    parser.add_argument("--limit",type=int,default=1000)
    opt = parser.parse_args()
    if min(opt.k)<4 or max(opt.k)>8 or opt.limit<2:
        parser.error("k must be from 4 to 8 and the prime cutoff must be at least two")
    digits = certified_sqrt2(10**max(opt.k)+max(opt.k)+40)
    for k in opt.k:
        census(digits,k,opt.limit)
