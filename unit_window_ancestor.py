"""Exact minima in the numerator congruence lattice at ancestor index N squared."""
import argparse
from math import isqrt

from prime_stride_counts import certified_sqrt2, summarize


def ancestor_minimum(p, modulus, size):
    """Minimize max(size*abs(a), abs(b)) where a+p*b is 0 modulo modulus."""
    inverse = pow(p, -1, modulus)
    best = modulus  # The vectors with a=0 have minimum nonzero |b|=modulus.
    # Among M+1 equally indexed residues on a circle, one successive gap
    # is at most modulus/(M+1), for M=floor(sqrt(modulus/size)).
    for a in range(1, isqrt(modulus // size) + 1):
        residue = -a * inverse % modulus
        best = min(best, max(size * a, min(residue, modulus - residue)))
        if size * (a+1) >= best:
            break
    return best


def ancestor_counts(k, digits):
    size, width = 10**k, 2*k
    modulus = size**2
    records = []
    for i, d, q, winding in summarize(k, digits):
        if i < width:
            continue
        p = (int(digits[i+d-width:i+d]) - int(digits[i-width:i]) + winding) % modulus
        records.append((ancestor_minimum(p, modulus, size), i, d, q))
    counts = [sum((y*value)**2 <= size*modulus for value, _, _, _ in records)
              for y in (2, 4, 8)]
    print(f"k={k} eligible={len(records)} Y_2_4_8={counts} "
          f"minimum_and_row={min(records, default=None)}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("k", nargs="+", type=int, choices=range(4, 12))
    args = parser.parse_args()
    digits = certified_sqrt2(10**max(args.k) + max(args.k) + 22)
    for k in args.k:
        ancestor_counts(k, digits)
