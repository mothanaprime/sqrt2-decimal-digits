"""Compare neighboring multiplier digit histograms and the target tail kernel."""

import argparse
import cmath
from collections import Counter
import math
import sys

from prime_multiplier_words import primes_between


def compare(positions, lower, lags, pair_blocks=False):
    primes = list(primes_between(lower, 2 * lower))
    roots = [cmath.exp(2j * math.pi * d / 10) for d in range(10)]
    precision = 14
    length = (2 if pair_blocks else 1) * positions + precision
    scale = 10 ** length
    guard = 10 ** (len(str(2 * lower + max(lags))) + 3)
    root = math.isqrt(2 * (scale * guard) ** 2)

    def digits(m, shift_seven=False):
        den = 9 if shift_seven else 1
        offset = 7*m*scale if shift_seven else 0
        prefix = (den*m*root-offset*guard) // (den*guard)
        if prefix != (den*m*(root+1)-1-offset*guard) // (den*guard):
            prefix = (math.isqrt(2*(den*m*scale)**2)-offset) // den
        return str(prefix % scale).zfill(length)

    if pair_blocks:
        totals = {}
        for m in set(primes) | {p+1 for p in primes}:
            s = digits(m)
            totals[m] = tuple(Counter(int(s[i:i+2])
                                      for i in range(phase, 2*positions+phase, 2))
                              for phase in range(2))
        product = sum(count * totals[p+1][0][(d+75) % 100]
                      for p in primes for d, count in totals[p][0].items())
        measured = product / (positions * len(primes)) - positions / 100
        s = digits(1)
        tent = 0.0
        for i in range(0, 2*positions, 2):
            y = int(s[i:i+precision]) / 10**precision
            tent += max(0.0, 1-100*abs(y-0.75))
        hits = sum(s[i] == "7" for i in range(0, 2*positions, 2))
        print("blocks,primes,cross_moment,ideal_moment,sevens_at_odd_positions")
        print(f"{positions},{len(primes)},{measured:.6f},{tent/positions-0.01:.6f},{hits}")
        all_bins = sum(count * sum(totals[p+1][phase][(d+j) % 100] for j in range(71, 80))
                       for p in primes for phase in range(2) for d, count in totals[p][phase].items())
        measured_weight = all_bins / (2*positions*len(primes)) - 9*(positions-1)/100
        ideal_weight = 0.0
        for i in range(2*positions):
            y = int(s[i:i+precision]) / 10**precision
            ideal_weight += max(0.0, min(1.0, 100*y-70, 80-100*y))
        print("measured_weight,ideal_weight,seven_frequency")
        print(f"{measured_weight:.6f},{ideal_weight/(2*positions):.6f},"
              f"{s[:2*positions].count('7')/(2*positions):.6f}")
        shifted = {}
        for m in set(primes) | {p+1 for p in primes}:
            s = digits(m, shift_seven=True)
            shifted[m] = Counter(int(s[i:i+2]) for i in range(0, 2*positions, 2))
        energy = sum(sum((shifted[p+1][j]-shifted[p][j])**2 for j in range(100))
                     for p in primes) / len(primes)
        s = digits(1, shift_seven=True)
        weight = 0.0
        for i in range(0, 2*positions, 2):
            y = int(s[i:i+precision]) / 10**precision
            weight += max(0.0, 1-100*min(y, 1-y))
        print("mean_square_change,ideal_mean_square_change,ceiling")
        print(f"{energy:.6f},{2*(positions-weight):.6f},{2*positions}")
        return

    multipliers = set(primes)
    for t in lags:
        multipliers.update(p + t for p in primes)
    total = {}
    for m in multipliers:
        counts = Counter(digits(m)[:positions])
        total[m] = sum(roots[int(d)] * count for d, count in counts.items())
    print("positions,primes,lag,measured_real,measured_imag,kernel_real,kernel_imag")
    for t in lags:
        target_digits = digits(t)
        expected = 0j
        for i in range(positions):
            d = int(target_digits[i])
            u = int(target_digits[i + 1 : i + 1 + precision]) / 10**precision
            expected += (1-u)*roots[d] + u*roots[(d+1) % 10]
        expected /= positions
        value = sum(total[p+t] * total[p].conjugate() for p in primes)
        value /= positions * len(primes)
        print(f"{positions},{len(primes)},{t},{value.real:.6f},{value.imag:.6f},"
              f"{expected.real:.6f},{expected.imag:.6f}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--positions", type=int, default=500)
    parser.add_argument("--lower", type=int, default=20000)
    parser.add_argument("--pair-blocks", action="store_true",
                        help="use adjacent multipliers and nonoverlapping two-digit histograms")
    parser.add_argument("lags", type=int, nargs="*", default=[0, 1, 7, 73])
    args = parser.parse_args()
    if args.positions < 1 or args.lower < 2 or min(args.lags) < 0:
        parser.error("positive positions, lower bound at least 2, and nonnegative lags required")
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    compare(args.positions, args.lower, args.lags, args.pair_blocks)
