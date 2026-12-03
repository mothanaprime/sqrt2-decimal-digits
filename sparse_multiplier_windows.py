"""Exact sparse-multiplier examples for the decimals of k*sqrt(2).

Each (n, word) requests positions n+1 through n+len(word), counting only
fractional digits. Run this file directly. The first example uses a small
difference of two decimal shifts to steer two windows. The next two search
shorter decimal masks for three widely separated windows.
"""

from itertools import combinations
from math import isqrt


def sqrt2_floor(multiplier):
    """Floor(multiplier*sqrt(2)), also for a negative integer multiplier."""
    root = isqrt(2 * multiplier**2)
    return root if multiplier >= 0 else -root - 1


def read_word(multiplier, start, length):
    scale = 10**length
    value = sqrt2_floor(multiplier * 10**start * scale) % scale
    return str(value).zfill(length)


def matches(multiplier, windows):
    return all(read_word(multiplier, n, len(word)) == word for n, word in windows)


def find_step(span, anchor_length, last_power):
    """Search the stated finite range; verify the interval by exact floors."""
    denominator = 10**(span + 2)
    grid = 10 * denominator
    past = []
    for j in range(anchor_length, last_power + 1):
        residue = sqrt2_floor(grid * 10**j) % grid
        for i, old in past:
            if j - i < span + 3:
                continue
            for u, v, gap in ((j, i, residue - old), (i, j, old - residue)):
                # The difference of the truncated phases errs by <1 grid unit.
                if not 9 <= gap % grid <= 101:
                    continue
                difference = 10**u - 10**v
                integer = sqrt2_floor(difference)
                step_units = sqrt2_floor(denominator * difference) - denominator * integer
                if 1 <= step_units < 10:
                    # delta = difference*sqrt(2)-integer is irrational, so
                    # 1/denominator < delta < 10/denominator.
                    return u, v, integer, step_units
        past.append((j, residue))
    raise ValueError("no suitable pair in the chosen exponent range")


def complementary_construction(windows, anchor_length, last_power):
    """Steer ordered windows with at least two free digits between them."""
    if not windows or anchor_length < 1:
        raise ValueError("need at least one window and a positive anchor length")
    last_end = -2
    for n, word in windows:
        if not word.isascii() or not word.isdigit() or n < last_end + 2:
            raise ValueError("use ordered decimal words with at least two free digits")
        last_end = n + len(word)
    span = last_end
    u, v, integer, step_units = find_step(span, anchor_length, last_power)
    difference = 10**u - 10**v
    multiplier = 1
    for n, word in windows:
        width = len(word) + 2
        offset = span - n - len(word)
        multiplier += (10**width - 1) * 10**(v + offset)

    blocks = []
    for n, word in windows:
        digits = len(word)
        offset = span - n - digits
        width = digits + 2
        # The first instance of the target midpoint at or above the current
        # phase, measured at this window's scale (one full turn is 1).
        midpoint_den = 2 * 10**digits
        current = multiplier * 10**n
        midpoint_num = midpoint_den * sqrt2_floor(current) + 2 * int(word) + 1
        if sqrt2_floor(midpoint_den * current) >= midpoint_num:
            midpoint_num += midpoint_den

        shift = 10**(n + offset)

        def below_midpoint(choice):
            # The effective increase per unit is shift * delta. Subtract its
            # integer part inherited from the original, unscaled difference.
            actual = sqrt2_floor(midpoint_den * (current + choice * shift * difference))
            return actual - midpoint_den * choice * shift * integer < midpoint_num

        low, high = 0, 10**width
        assert below_midpoint(low) and not below_midpoint(high)
        while high - low > 1:
            choice = (low + high) // 2
            if below_midpoint(choice):
                low = choice
            else:
                high = choice
        multiplier += low * 10**offset * difference
        blocks.append((u + offset, str(low).zfill(width),
                       v + offset, str(10**width - 1 - low).zfill(width)))
    assert multiplier % 10**anchor_length == 1
    assert matches(multiplier, windows)
    return multiplier, blocks, (u, v, step_units)


def report(label, multiplier, windows):
    print(label)
    for n, word in windows:
        actual = read_word(multiplier, n, len(word))
        assert actual == word
        print(f"  fractional digits {n+1}..{n+len(word)} = {actual}")


def main():
    short = [(0, "7"), (3, "4")]
    k, blocks, (u, v, units) = complementary_construction(short, 3, 180)
    print(f"Constructive pair u={u}, v={v}, floor(10^6 * delta)={units}")
    print("  k = 1 plus these decimal blocks (powers count from the units place)")
    for e, block, f, complement in blocks:
        print(f"  {block} * 10^{e} + {complement} * 10^{f}")
    report("Verified constructed multiplier", k, short)

    far = [(0, "7"), (21, "77"), (103, "42")]
    for choice in range(10**6):
        complement = 999999 - choice
        k = 1 + choice * 10**13 + complement * 10**3
        if matches(k, far):
            print(f"Six-digit blocks {choice:06d} and {complement:06d}, k={k}")
            report("Verified complementary-block multiplier", k, far)
            break
    else:
        raise AssertionError("no six-digit block witness")

    for count in range(2, 6):
        for exponents in combinations(range(3, 44), count):
            k = 1 + sum(10**j for j in exponents)
            if matches(k, far):
                assert k % 1000 == 1 and set(str(k)) <= {"0", "1"}
                print(f"Binary decimal mask, exponents={(0,) + exponents}, k={k}")
                report("Verified binary-mask multiplier", k, far)
                return
    raise AssertionError("no binary mask witness in the searched range")


if __name__ == "__main__":
    main()
