"""Certify lower bounds for full-library triple incidence from a finite decimal prefix."""
import argparse
from fractions import Fraction

import numpy as np

from inverse_power_coverage import fractional_prefix


def prefix_count(n):
    # ceil(log_10(40*n)) equals the number of digits in 40*n - 1.
    return n - len(str(40 * n - 1))


def inventory(digits, n, starts):
    modulus = 10**n
    observed = np.zeros(modulus, dtype=np.bool_)
    for lo in range(0, starts, 500_000):
        hi = min(lo + 500_000, starts)
        values = np.zeros(hi-lo, dtype=np.int64)
        for j in range(n):
            values *= 10
            values += digits[lo+j:hi+j]
        observed[values] = True
    m = prefix_count(n)
    if m < 3:
        raise ValueError("the indicated prefix must contain at least three labels")
    labels = [int("".join(str(v) for v in digits[j:j+n])) for j in range(m)]
    if len(set(labels)) != m:
        raise ArithmeticError("prefix labels coincide")
    counts = np.zeros(modulus, dtype=np.uint8)
    for s in labels:
        if s:
            counts[s:] += observed[:-s]
            counts[:s] += observed[-s:]
        else:
            counts += observed
    hist = [int(np.count_nonzero(counts == r)) for r in range(m+1)]
    size = int(np.count_nonzero(observed))
    assert sum(hist) == modulus and sum(r*h for r,h in enumerate(hist)) == m*size
    return m, size, hist


def full_lower_bound(m, size, hist):
    rich = sum(r*h for r,h in enumerate(hist) if r >= 3)
    # Each sum outside the observed rich classes can account for at most two
    # inputs that remain non-rich in the full library.
    nonrich_classes = sum(hist[:3])
    bound = Fraction(rich, rich+2*nonrich_classes)
    if size == sum(hist):
        bound = Fraction(rich, m*size)
    return rich, bound


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--starts", type=int, default=112_000_000)
    parser.add_argument("widths", type=int, nargs="*", default=[6, 7, 8])
    args = parser.parse_args()
    if args.starts < 1 or any(n < 1 or prefix_count(n) < 3 for n in args.widths):
        parser.error("each width must supply three prefix labels and starts must be positive")
    if any(10**n > np.iinfo(np.intp).max for n in args.widths):
        parser.error("the table of all decimal residues exceeds the NumPy array index range")
    if args.starts < max(map(prefix_count, args.widths)):
        parser.error("the sample must contain the indicated prefix labels")
    seq = fractional_prefix(0, args.starts + max(args.widths)-1)
    digits = np.frombuffer(seq.encode("ascii"), dtype=np.uint8) - ord("0")
    del seq
    for n in args.widths:
        m, size, hist = inventory(digits, n, args.starts)
        rich, bound = full_lower_bound(m, size, hist)
        print(f"n={n} m={m} P_observed={size} counts={hist} "
              f"E_observed={rich} full_lower_bound={bound} ({float(bound):.9f})", flush=True)
