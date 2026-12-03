"""Produce and multiply back seven-block witnesses using the interval certificate."""

from itertools import product
from random import Random

from uniform_moving_target_blocks import affine_rows


def choose_interval(rows, cap):
    """Every orientation has an admissible digit in the same interval."""
    masks = {1023}
    for sign, b, width in rows:
        choices = [sum(1 << w for w in range(10) if (b + sign*w + a) % 10 != 7)
                   for a in range(width+1)]
        masks = {m & c for m in masks for c in choices}
    for length in range(1, 11):
        for left in range(11-length):
            right = left + length - 1
            mask = ((1 << length)-1) << left
            if not all(mask & m for m in masks):
                continue
            higher = []
            for sign, b, width in rows:
                endpoints = (b+sign*left, b+sign*right)
                lo, hi = min(endpoints)//10, (max(endpoints)+width)//10
                higher.append((sign, lo, hi-lo))
            if sum(width for _, _, width in higher) <= cap:
                return range(left, right+1), higher
    raise AssertionError("interval certificate failed")


def exact_offsets(a, n, t):
    return [((a*n+t)*sum((-a)**j for j in range(i+1)))//a**i - (-1)**i*t
            for i in range(1, 8)]


def construct(d, n):
    if d < 6 or not 0 <= n < 10**(7*d):
        raise ValueError("the seven-block construction takes d >= 6 and a 7d-digit prefix")
    a = 10**d
    rows = [(r[0][0], min(v for _, v in r), len(r)-1) for r in affine_rows(a, n, 7)]
    intervals = []
    for cap in (3, 2, 1):
        interval, rows = choose_interval(rows, cap)
        intervals.append(interval)
    high_parts = [0]
    for p in range(d-3):
        place = 10**p
        next_parts = []
        for prefix in high_parts:
            accepted = []
            for digit in range(10):
                if p >= 3 and digit == 7:
                    continue
                value = prefix + place*digit
                if all(((sign*value+b+e)//place) % 10 != 7
                       for sign, b, width in rows for e in range(width+1)):
                    accepted.append(value)
            required = 2 if p < 3 else 1
            assert len(accepted) >= required
            next_parts.extend(accepted[:required])
        high_parts = next_parts
    for high in high_parts:
        low_end = 1000 * high
        offsets = exact_offsets(a, n, low_end)
        if offsets != exact_offsets(a, n, low_end+999):
            continue
        t = low_end
        for p, interval in enumerate(intervals):
            digit = next(w for w in interval if all(
                (b + (-1)**i*w) % 10 != 7 for i, b in enumerate(offsets, start=1)))
            t += 10**p*digit
            offsets = [(b + (-1)**i*digit)//10 for i, b in enumerate(offsets, start=1)]
        modulus = a**8
        j = (a*n+t) * sum((-a)**i for i in range(8)) % modulus
        change = sum(10**p for p in range(6) if (j//10**p) % 10 == 7)
        return j-change, j+change, t
    raise AssertionError("each of the eight high windows contained a jump")


def main():
    random = Random(773)
    count = exact = 0
    for d in (6, 7, 12, 31):
        a = 10**d
        # Include extreme and constant digit words as well as independent samples.
        targets = [0, a**7-1, 7*((a**7-1)//9)]
        targets.extend(int("".join(map(str, digits)).zfill(7) * d)
                       for digits in product((2, 7), repeat=7))
        targets.extend(random.randrange(a**7) for _ in range(250))
        for n in targets:
            lo, hi, t = construct(d, n)
            assert 0 <= lo <= hi < a**8 and "7" not in str(lo) + str(hi)
            j = (lo+hi)//2
            assert (a+1)*j % a**8 == a*n+t
            assert (hi-lo)//2 <= 111111
            # Check the signed displacement modulo the complete denominator.
            for candidate in (lo, hi):
                assert (a*n+t+(a+1)*(candidate-j)) % a**8 == (a+1)*candidate % a**8
            count += 1
            exact += lo == hi
    print(f"{count} targets checked by multiplication; {exact} used no digit correction")


if __name__ == "__main__":
    main()
