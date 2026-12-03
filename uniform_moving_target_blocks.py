"""Construct a seven-free preimage approximation for an arbitrary decimal target."""

from itertools import product
from random import Random
from collections import Counter


def affine_rows(block_base, target, size):
    """Possible affine expressions for each base-A input block other than t."""
    rows = []
    partial_sum = 1
    for i in range(1, size + 1):
        sign = (-1) ** i
        remainder = partial_sum
        partial_sum += sign * block_base**i
        base_value = (block_base * target * partial_sum) // block_base**i
        if i == 1:
            rows.append([(sign, base_value)])
        else:
            rows.append([(sign, base_value), (sign, base_value + (1 if remainder > 0 else -1))])
    return rows


def construct(d, target, size=5):
    """Return seven-free integer numerator(s); denominator is 10**((size+1)*d).

    One numerator gives the exact specified cylinder. If two are returned,
    their images lie in the two adjacent cylinders on the circle.
    """
    if d < 1 or size not in (4, 5):
        raise ValueError("d must be positive and size must be four or five")
    block_base = 10**d
    if not 0 <= target < block_base**size:
        raise ValueError("target is outside the selected prefix length")
    rows = affine_rows(block_base, target, size)
    t = 0
    place = 1
    for position in range(d):
        for digit in range(10):
            if digit == 7 and (position or size == 4):
                continue
            trial = t + place * digit
            if any(((sign * trial + value) // place) % 10 == 7
                   for row in rows for sign, value in row):
                continue
            if size == 5 and position == 0:
                if all((row[0][0] * trial + row[0][1]) // 10
                       != (row[1][0] * trial + row[1][1]) // 10 for row in rows[1:]):
                    continue
            t = trial
            break
        else:
            raise AssertionError("no admissible next digit")
        place *= 10
    modulus = block_base ** (size + 1)
    inverse = sum((-block_base) ** i for i in range(size + 1))
    numerator = ((block_base * target + t) * inverse) % modulus
    if numerator % 10 == 7:
        return [numerator - 1, numerator + 1]
    return [numerator]


def verify(d, target, size):
    """Read back actual output blocks using multiplication only."""
    a = 10**d
    numerators = construct(d, target, size)
    assert all("7" not in str(n) and 0 <= n < a**(size+1) for n in numerators)
    actual = [((a+1)*n // a) % a**size for n in numerators]
    expected = [target] if len(numerators) == 1 else [(target-1) % a**size, (target+1) % a**size]
    assert actual == expected
    return len(numerators) == 2


def typical_prefix_counts(size):
    """Count phases whose units permit enough adjacent carries to merge."""
    cap = 8 - size
    counts = Counter({(1023,) * (cap + 1): 1})
    for i in range(1, size + 1):
        sign = (-1) ** i
        offsets = [0] if i == 1 else [0, -sign]
        rows = []
        for b in range(10):
            clean = split = 0
            for t in range(10):
                values = [b + sign*t + a for a in offsets]
                if any(v % 10 == 7 for v in values):
                    continue
                if len({v//10 for v in values}) == 1:
                    clean |= 1 << t
                else:
                    split |= 1 << t
            rows.append((clean, split))
        updated = Counter()
        for masks, count in counts.items():
            for clean, split in rows:
                next_masks = (masks[0] & clean,) + tuple(
                    (masks[j] & clean) | (masks[j-1] & split) for j in range(1, cap+1))
                updated[next_masks] += count
        counts = updated
    exact = sum(n for masks, n in counts.items() if masks[-1] & (1023 - (1 << 7)))
    with_neighbors = sum(n for masks, n in counts.items() if masks[-1])
    return exact, with_neighbors


def main():
    random = Random(734)
    for size in (4, 5):
        count = adjusted = 0
        for digits in product(range(10), repeat=size):
            n = int("".join(map(str, digits)))
            adjusted += verify(1, n, size)
            count += 1
        for d in (2, 3, 9, 31):
            modulus = 10 ** (size*d)
            samples = [0, 1, modulus-1, modulus-2, 7 * ((modulus-1)//9)]
            samples.extend(random.randrange(modulus) for _ in range(250))
            for n in samples:
                adjusted += verify(d, n, size)
                count += 1
        print(f"{size} blocks: {count} targets checked, {adjusted} used two adjacent words")
    for size in (6, 7, 8):
        exact, with_neighbors = typical_prefix_counts(size)
        print(f"{size} blocks: {exact}/{10**size} exact, {with_neighbors}/{10**size} including neighbors")


if __name__ == "__main__":
    main()
