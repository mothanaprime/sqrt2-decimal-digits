"""Verify the three-step test and the exact undecided intervals."""
import argparse
from collections import Counter
from functools import lru_cache, reduce
from math import isqrt
from operator import or_

from hundred_one_eleven_rows import same_mask_rows


LABELS = (2, 30, 39, 48, 58, 63, 71, 100)


def one_more_column(first, previous):
    # Every predecessor c has all ten successors in group c % 101.
    # A set bit at d represents a possible partner cell d.
    lifts = [sum(1 << (r + 101 * k) for k in range(10)) for r in range(101)]
    result = []
    for phase, first_rows in enumerate(first):
        following = previous[(phase + 1) % 4]
        partners = []
        for start in range(0, 1010, 10):
            targets = reduce(or_, following[start:start + 10])
            partners.append(sum(lifts[r] for r in range(101)
                                if targets & (1023 << (10 * r))))
        result.append([row & partners[c % 101] for c, row in enumerate(first_rows)])
    return result


def check_widths():
    for phase, (left, right) in enumerate([(3, 87), (2, 38), (3, 77), (30, 48)]):
        for boundary in (0, 707, 808):
            # Refine each side into 100 cells at denominator 101000.
            signatures = {}
            for i in range(-100, 100):
                z = 100 * boundary + i
                signatures[i] = tuple(
                    70700 <= ((z + 1000 * r * 10**phase) * 10**n) % 101000 < 80800
                    for r in LABELS for n in range(3)
                )
            matches = {(i, j) for i in range(-100, 0) for j in range(100)
                       if signatures[i] == signatures[j]}
            assert matches == {(i, j) for i in range(-left, 0) for j in range(right)}
        print("Phase and widths:", phase, left, right)


def verify():
    first = [same_mask_rows(LABELS, phase) for phase in range(4)]
    rows = first
    counts = []
    for length in range(1, 4):
        if length > 1:
            rows = one_more_column(first, rows)
        # Each unordered pair has exactly one cell on the positive side.
        conflicts = [{(c, d) for c in range(707, 808) for d in range(1010)
                      if not 707 <= d < 808 and (phase_rows[c] >> d) & 1}
                     for phase_rows in rows]
        counts.append(sum(map(len, conflicts)))
        if length <= 2:
            scale = 1010 * 10**(length - 1)
            cell = isqrt(2 * scale**2) % 1010
            assert cell == (418, 143)[length - 1]
            assert not ((rows[length - 1][cell] >> 707) & ((1 << 101) - 1))
    assert counts == [2660, 105, 8]
    assert conflicts == [{(707, 706), (807, 808)} for _ in range(4)]
    for phase_rows in rows:
        cross = {(c, d) for c in range(1000, 1010) for d in range(10)
                 if (phase_rows[c] >> d) & 1}
        assert cross == {(1009, 0)}
    print("Conflicting unordered pairs across the four phases:", counts)
    print("In each phase at depth three:", sorted(conflicts[0]))
    print("Only possible crossing successor with three columns left:", (1009, 0))
    check_widths()
    candidates = set(range(-24, 25))
    for modulus, offset in [(64, 0), (125, 0), (9, 2), (11, 2)]:
        squares = {a * a % modulus for a in range(modulus)}
        candidates = {d for d in candidates if (d + offset) % modulus in squares}
    assert not candidates

    def periodic_masks(p):
        return [tuple(d == "7" for d in str((p + 99 * r) % 9999).zfill(4))
                for r in LABELS]

    assert periodic_masks(72) == periodic_masks(73)
    print("Distinct inputs with identical observations:", "72/9999, 73/9999")


def sample():
    from gmpy2 import isqrt as big_isqrt, mpz

    start, length = 1_000_000, 1_000_000
    scale = mpz(10) ** (start + length)
    square = 2 * (101 * scale) ** 2
    root = big_isqrt(square)
    assert root**2 <= square < (root + 1)**2
    reports = bytearray(length)
    for bit, label in enumerate(LABELS):
        digits = ((root + label * scale) // 101).digits()[-len(reports):]
        for j, digit in enumerate(digits):
            if digit == "7":
                reports[j] |= 1 << bit

    cells = [[0] * 256 for _ in range(4)]
    for h in range(4):
        for c in range(1010):
            mask = sum(1 << i for i, r in enumerate(LABELS)
                       if 707 <= (c + 10**(h+1) * r) % 1010 < 808)
            cells[h][mask] |= 1 << c
    sevens = ((1 << 101) - 1) << 707
    copies = sum(1 << (101 * i) for i in range(10))

    @lru_cache(maxsize=None)
    def predecessors(following):
        return copies * sum(1 << r for r in range(101)
                            if (following >> (10 * r)) & 1023)

    # Only the eight reports enter the decoder. Compare against sqrt(2) below.
    counts = Counter()
    recovered = bytearray()
    last_read = 0
    longest = (0, 0)
    for j in range(length):
        for width in range(1, length - j + 1):
            possible = (1 << 1010) - 1
            for t in range(j + width - 1, j - 1, -1):
                possible = cells[(start + t) % 4][reports[t]] & predecessors(possible)
            assert possible
            if not (possible & sevens and possible & ~sevens):
                hit = bool(possible & sevens)
                counts[width, hit] += 1
                recovered.append(hit)
                last_read = max(last_read, start + j + width)
                longest = max(longest, (width, start + j + 1))
                break
        else:
            raise RuntimeError(f"More columns needed at position {start+j+1}")
    original = big_isqrt(2 * scale**2).digits()[-length:]
    assert recovered == bytearray(d == "7" for d in original)
    print("columns, resolved positions, resolved sevens")
    for width in sorted({w for w, hit in counts}):
        print(width, counts[width, False] + counts[width, True], counts[width, True])
    print("total sevens", sum(recovered))
    print("last column read", last_read, "longest (width, position)", longest)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--sample", action="store_true", help="check a million positions with gmpy2")
    args = parser.parse_args()
    verify()
    if args.sample:
        sample()
