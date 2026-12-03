"""Count common short returns of p*sqrt(2) and (p+1)*sqrt(2)."""

import argparse
from math import isqrt
from statistics import fmean, pvariance


def primes(lower, upper):
    flags = bytearray([1]) * (upper + 1)
    flags[0:2] = bytes(2)
    for divisor in range(2, isqrt(upper) + 1):
        if flags[divisor]:
            first = divisor * divisor
            flags[first : upper + 1 : divisor] = bytes((upper - first) // divisor + 1)
    return [p for p in range(max(2, lower + 1), upper + 1) if flags[p]]


def tails(n, scale):
    """Return exact floors of scale * frac(10**i * sqrt(2)) for i in range(n)."""
    radix = 10**n
    digits = isqrt(2 * (radix * scale) ** 2)
    result = []
    for _ in range(n):
        result.append((digits // radix) % scale)
        radix //= 10
    return result


def distance(value, scale):
    residue = value % scale
    return min(residue, scale - residue)


def joint_count(tail_floors, prime, radius, scale):
    """Sort the first list on the circle; certify both boundary comparisons."""
    n = len(tail_floors)
    points = sorted(((prime * value) % scale, i) for i, value in enumerate(tail_floors))
    loop = points + [(value + scale, i) for value, i in points]
    count = 0
    for position, (value, i) in enumerate(points):
        other = position + 1
        while other < position + n and loop[other][0] - value <= radius + prime + 1:
            gap = loop[other][0] - value
            if abs(gap - radius) <= prime:
                raise ArithmeticError("Increase precision near a first-list boundary")
            if gap < radius:
                j = loop[other][1]
                gap_next = distance((prime + 1) * (tail_floors[i] - tail_floors[j]), scale)
                if abs(gap_next - radius) <= prime + 1:
                    raise ArithmeticError("Increase precision near a second-list boundary")
                count += int(gap_next < radius)
            other += 1
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--k", type=int, nargs="+", default=[2, 3])
    parser.add_argument("--lower", type=int, default=2000)
    parser.add_argument("--upper", type=int, default=4000)
    parser.add_argument(
        "--radii", type=int, nargs="+", default=[1, 3], help="radius numerators over N=10^k"
    )
    args = parser.parse_args()
    if args.upper < 2:
        parser.error("The interval must contain a prime")
    sample = primes(args.lower, args.upper)
    if not sample:
        parser.error("The interval must contain a prime")
    print("N radius probes raw_hits tent_mean observed_mean variance zero_count")
    for k in args.k:
        if k < 1:
            parser.error("k must be positive")
        n = 10**k
        scale = 10 ** (k + 22)
        tail_floors = tails(n, scale)
        for numerator in args.radii:
            if not 0 < 4 * numerator < n:
                parser.error("Radii must belong to (0, 1/4)")
            radius = scale * numerator // n
            if args.upper + 1 >= min(radius, scale // 2 - radius):
                parser.error("The prime range requires higher precision")
            raw = 0
            tent = 0
            for i, value in enumerate(tail_floors):
                for j in range(i):
                    gap = distance(value - tail_floors[j], scale)
                    if abs(gap - radius) <= 1:
                        raise ArithmeticError("Increase precision near an original-list boundary")
                    raw += int(gap < radius)
                    tent += max(0, 2 * radius - gap)
            counts = [joint_count(tail_floors, p, radius, scale) for p in sample]
            print(
                n, f"{numerator}/{n}", len(sample), raw, f"{tent / scale:.7f}",
                f"{fmean(counts):.7f}", f"{pvariance(counts):.7f}", counts.count(0),
            )


if __name__ == "__main__":
    main()
