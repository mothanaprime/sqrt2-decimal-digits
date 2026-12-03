"""Count ordered close pairs of residues from a negative Pell approximant."""
from argparse import ArgumentParser
from bisect import bisect_left, bisect_right

from entropy_prefix import certified_digits


def pell_power(exponent):
    """Return p, q with (1 + sqrt(2))**exponent = p + q*sqrt(2)."""
    p, q = 1, 0
    a, b = 1, 1
    while exponent:
        if exponent % 2:
            p, q = p*a + 2*q*b, p*b + q*a
        a, b = a*a + 2*b*b, 2*a*b
        exponent //= 2
    return p, q


def negative_pell_approximant(scale):
    """Select the least index 1 modulo 6 for which q**2 >= scale."""
    lo, hi = 0, 1
    while pell_power(6*hi+1)[1]**2 < scale:
        lo, hi = hi, 2*hi
    while hi-lo > 1:
        mid = (lo+hi)//2
        if pell_power(6*mid+1)[1]**2 < scale:
            lo = mid
        else:
            hi = mid
    exponent = 6*hi+1
    p, q = pell_power(exponent)
    return exponent, p, q


def ordered_collisions(k):
    size = 10**k
    exponent, p, q = negative_pell_approximant(10**(size+k))
    residue = p % q
    residues = []
    for _ in range(size):
        residues.append(residue)
        residue = 10*residue % q
    residues.sort()
    circle = [r-q for r in residues] + residues + [r+q for r in residues]
    # Strict integer inequality size*abs(r) < 2*q.
    radius = (2*q-1)//size
    return exponent, sum(
        bisect_right(circle, r+radius) - bisect_left(circle, r-radius)
        for r in residues
    )


def circular_count(ordered, period, radius):
    """Count ordered pairs at circular distance <= radius, including ties."""
    size = len(ordered)
    if 2 * radius >= period:
        return size * size
    circle = ordered + [value + period for value in ordered]
    right = 1
    pairs = 0
    for left, value in enumerate(ordered):
        right = max(right, left + 1)
        while right < left + size and circle[right] - value <= radius:
            right += 1
        pairs += right - left - 1
    return size + 2 * pairs


def grid_points(size, width, digits):
    """Truncate the first size decimal tails to width digits."""
    period = 10**width
    value = 0
    for end, char in enumerate(digits[:size + width - 1], 1):
        value = (10 * value + ord(char) - ord("0")) % period
        if end >= width:
            yield value


def grid_bounds(k, width, digits):
    """Enclose the count for every Pell denominator q² >= 10^(10^k + width)."""
    size = 10**k
    period = 10**width
    words = sorted(grid_points(size, width, digits))
    threshold = 2 * (period // size)
    return (circular_count(words, period, threshold - 2),
            circular_count(words, period, threshold + 2))


def short_lag_bounds(k, width, digits, cutoffs):
    """Bound positive lags d < H with true circle distance strictly below 1/N."""
    size, period = 10**k, 10**width
    threshold = period // size
    points = sorted((value, i) for i, value in enumerate(grid_points(size, width, digits)))
    circle = points + [(value + period, i) for value, i in points]
    cutoffs = sorted(set(cutoffs))
    lower = [0] * len(cutoffs)
    upper = [0] * len(cutoffs)
    for left, (value, i) in enumerate(points):
        right = left + 1
        while right < left + size:
            end, j = circle[right]
            distance = end - value
            if distance > threshold:
                break
            first = bisect_right(cutoffs, abs(i - j))
            if first < len(cutoffs):
                upper[first] += 1
                if distance < threshold:
                    lower[first] += 1
            right += 1
    lo = hi = 0
    for cutoff, a, b in zip(cutoffs, lower, upper):
        lo += a
        hi += b
        yield cutoff, lo, hi


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('k', type=int, nargs='*', default=[1, 2, 3, 4],
                        help='positive word lengths; direct Pell mode stores large residues')
    parser.add_argument('--grid-digits', type=int, metavar='L',
                        help='use rigorous short-arc bounds from L decimal digits per point')
    parser.add_argument('--short-lags', type=int, nargs='+', metavar='H',
                        help='with --grid-digits, count positive lags d < H at radius 1/N')
    args = parser.parse_args()
    if min(args.k) < 1:
        parser.error('word lengths must be positive')
    if args.short_lags and (min(args.short_lags) < 1 or args.grid_digits is None):
        parser.error('short-lag counts need positive cutoffs and --grid-digits')
    if args.grid_digits is not None:
        if args.grid_digits <= max(args.k):
            parser.error('L must exceed the longest word')
        digits = certified_digits(10**max(args.k) + args.grid_digits - 1)
        for k in args.k:
            if args.short_lags:
                for cutoff, lo, hi in short_lag_bounds(k, args.grid_digits, digits, args.short_lags):
                    print(k, 10**k, cutoff, lo, hi)
            else:
                print(k, 10**k, *grid_bounds(k, args.grid_digits, digits))
        raise SystemExit(0)
    for k in args.k:
        size = 10**k
        exponent, count = ordered_collisions(k)
        print(k, size, exponent, count, (size*size+count-1)//count)
