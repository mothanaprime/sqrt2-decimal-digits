"""Exact finite carry checks for the first missing prefix of (10**d+1)E."""
from functools import lru_cache
from itertools import product
from random import Random


@lru_cache(maxsize=256)
def column(word):
    """Rows of the Boolean relation, reading this column from right to left."""
    relation = []
    for incoming in range(1 << len(word)):
        possible = 0
        for first in range(10):
            if first == 7:
                continue
            digit = first
            outgoing = 0
            for i, target in enumerate(word):
                carry = (incoming >> i) & 1
                following = (target - digit - carry) % 10
                if following == 7:
                    break
                outgoing |= ((digit + following + carry) // 10) << i
                digit = following
            else:
                possible |= 1 << outgoing
        relation.append(possible)
    return relation


def push(states, relation):
    result = 0
    while states:
        bit = states & -states
        result |= relation[bit.bit_length() - 1]
        states ^= bit
    return result


def folded_hit(d, word):
    """Nonempty interior intersection, for any positive n with n >= d."""
    k, s = divmod(len(word), d)
    assert k >= 1
    low = [1 << r for r in range(1 << k)]
    for j in reversed(range(s, d)):
        transition = column(tuple(word[j::d]))
        low = [push(row, transition) for row in low]
    high = [1 << r for r in range(1 << (k + 1))]
    for j in reversed(range(s)):
        transition = column(tuple(word[j::d]))
        high = [push(row, transition) for row in high]
    for incoming, row in enumerate(low):
        # v0 is discarded. The low digit of v is row 0's most significant carry.
        permitted = 3 << (2 * incoming)
        for extra in [0, 1]:
            for left in range(1 << k):
                if row >> left & 1 and high[left + (extra << k)] & permitted:
                    return True
    return False


def sheet_hit(d, word):
    """Independent integer interval calculation on all A+1 inverse branches."""
    n = len(word)
    target = int(''.join(map(str, word)))
    scale = 10**n
    a = 10**d
    for lift in range(a + 1):
        numerator = (lift * scale + target) * a
        # The open lift interval, measured in units of the last input place.
        first = numerator // (a + 1)
        last = (numerator + a - 1) // (a + 1)
        if any('7' not in str(j) for j in range(first, last + 1)):
            return True
    return False


def finite_certificates():
    reset = column((7,) * 8)
    common = 1 | (1 << 255)
    assert all(push(row, reset) == common for row in reset)
    states = (1 << 512) - 1
    for digits in reversed([(9, 8) * 4 + (9,), (8, 9) * 4 + (8,), (9, 8) * 4 + (9,)]):
        states = push(states, column(digits))
    assert states == 0
    survivors = set(range(1000))
    clean = {i for i in range(1000) if '7' not in str(i)}
    survivors &= clean
    counts = [len(survivors)]
    for target in (989, 898) * 4 + (989,):
        survivors = clean & {(target - x - c) % 1000 for x in survivors for c in [0, 1]}
        counts.append(len(survivors))
    assert counts == [729, 585, 472, 372, 277, 202, 134, 74, 34, 0]
    for s in range(1, 5):
        clean = {i for i in range(10**s) if '7' not in str(i)}
        assert len(clean | {(i + 1) % 10**s for i in clean}) == (9**(s + 1) - 1) // 8
    return counts


def check_seams():
    rng = Random(8869)
    count = misses = 0
    for d in (1, 2, 3):
        for n in range(d, 3*d+1):
            words = product(range(10), repeat=n) if n <= 3 else (
                rng.choices(range(10), k=n) for _ in range(40))
            for word in words:
                assert folded_hit(d, word) == sheet_hit(d, word)
                count += 1
    for d in (1, 2, 3):
        nine = ('989', '898') * 4 + ('989',)
        examples = ([7, 0, 1, 7, 1, 7, 7],) if d == 1 else ()
        if d == 3:
            examples = (*examples, [int(c) for block in nine for c in block])
        for word in examples:
            assert not folded_hit(d, word) and not sheet_hit(d, word)
            count += 1
            misses += 1
        for w in range(10):
            word = [w] * (8*d+1)
            assert folded_hit(d, word) == sheet_hit(d, word)
            count += 1
    return count, misses


def real_all_digits():
    """Shortest observations that force all digits in an equally long source prefix."""
    from math import isqrt
    skipped = 241255
    precision = 190
    radicand = 2 * 10**(2 * (skipped + precision))
    root = isqrt(radicand)
    assert root**2 <= radicand < (root + 1)**2
    result = []
    for d in range(1, 5):
        multiplier = 10**d + 1
        for n in range(1, precision - d - 1):
            cutoff = 10**(precision - n)
            observed = multiplier * root // cutoff
            assert observed == (multiplier * (root + 1) - 1) // cutoff
            scale = 10**n
            word = observed % scale
            if all(len(set(str((r * scale + word) // multiplier).zfill(n))) == 10
                   for r in range(multiplier)):
                result.append(n)
                break
    assert result == [48, 63, 84, 86]
    return result


if __name__ == '__main__':
    print('survivors along nine rows:', finite_certificates())
    print('folded versus inverse sheets (tests, planted misses):', check_seams())
    print('all-digit observations at the fixed real starting point:', real_all_digits())
