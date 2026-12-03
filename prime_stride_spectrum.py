"""Measure the finite window spectrum using certified digits of sqrt(2)-7/9."""
from argparse import ArgumentParser
from collections import defaultdict, deque
from math import exp, expm1, fsum, isqrt

from entropy_prefix import certified_digits
from pell_collisions import grid_points


def grid_correlations(k, horizon, digits):
    """Return B_d for d < horizon for the two grids of width 2/10**k."""
    size = 10**k
    if not 1 <= horizon <= size or len(digits) < size + k - 1:
        raise ValueError("invalid horizon or prefix length")
    bins = defaultdict(deque)
    recent = deque()
    counts = [0] * horizon
    counts[0] = 2 * size
    for j, cell in enumerate(grid_points(size, k, digits)):
        if len(recent) == horizon:
            old = recent.popleft()
            bins[old].popleft()
            if not bins[old]:
                del bins[old]
        # Equal k-words share both grids. Consecutive cells share one.
        for neighbor, multiplicity in ((cell, 2), ((cell-1) % size, 1),
                                       ((cell+1) % size, 1)):
            for i in bins.get(neighbor, ()):
                counts[j-i] += multiplicity
        bins[cell].append(j)
        recent.append(cell)
    return counts


def tapered_off_diagonal(counts):
    """Return N times the off-diagonal part of the normalized tapered energy."""
    horizon = len(counts)
    scale = 2 / (horizon**2 * -expm1(-2 / horizon))
    return scale * fsum(b * exp(-d/horizon) * -expm1(-2*(horizon-d)/horizon)
                        for d, b in enumerate(counts) if d)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("k", nargs="+", type=int)
    args = parser.parse_args()
    if min(args.k) < 1:
        parser.error("k must be positive")
    digits = certified_digits(10**max(args.k) + max(args.k) - 1)
    for k in args.k:
        horizon = isqrt(10**k)
        counts = grid_correlations(k, horizon, digits)
        print(f"k={k} H={horizon} B_sum={sum(counts[1:])} "
              f"N_times_offdiag={tapered_off_diagonal(counts):.9f}")
