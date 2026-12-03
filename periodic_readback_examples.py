"""Exact checks for constant-endpoint prefixes under the bare mod-20 readback."""

from functools import lru_cache
from itertools import product
from math import isqrt

from doubled_prefix_backward_sieve import norm_pair
from sqrt2_prefix_exceptions import exact_digits


@lru_cache(maxsize=4096)
def residue(n, block):
    lower, upper = norm_pair(block, 10**(n + 1))
    return (lower + upper) % 20


def bare_pass(word, first, n):
    """word starts at one-based first and includes the entire row through 2n+1."""
    i = n - first
    assert i >= 0 and first + len(word) - 1 >= 2*n + 1
    block = int(word[i + 1:i + n + 2])
    return residue(n, block) == 2 * int(word[i]) + 1


def endpoint_floor(n, digit):
    """Compute floor(2*10^n*sqrt(2)+c_digit) without decimal approximations."""
    assert n >= 1 and digit in (0, 9)
    x = 10**(n + 1)
    square = x*x
    radicand = 2 * ((x - 1) * (square // 5))**2
    adjust = (x - 1)**2 if digit == 0 else 2*square - (x - 1)**2
    value = (isqrt(radicand) + adjust) // square
    low = value * square - adjust
    high = low + square
    assert (low < 0 or low**2 <= radicand) and high > 0 and radicand < high**2
    return value


def check_constant_rows(true, last):
    # These certify 0.69 < (1-h)^2-w <= 2-(1-h)^2-w < 0.74 for h<=1/100.
    assert 25*2901**2 > 2*10000**2 and 25*2799**2 < 2*10000**2
    results = []
    for a in (0, 9):
        good = []
        for n in range(1, last + 1):
            block = 0 if a == 0 else 10**(n + 1) - 1
            passed = residue(n, block) == 2*a + 1
            assert passed == (endpoint_floor(n, a) % 20 == 19)
            if passed:
                assert true[n - 1] == '9' and '1' <= true[n] <= '6'
                good.append(n)
        assert all(b - a >= 2 for a, b in zip(good, good[1:]))
        good_set = set(good)
        failures = 0
        for n in range(1, last + 1):
            failures += n not in good_set
            # A prefix of either length has precisely n wholly contained rows.
            for length in (2*n + 1, 2*n + 2):
                assert failures >= (length - 1) // 4
        results.append(len(good))
    return results


def check_marked_prefix(word, marks):
    """Between successive marked sites, require a single endpoint value per interval."""
    n = len(word)
    rows = range(1, (n - 1)//2 + 1)
    failed = {i for i in rows if not bare_pass(word, 1, i)}
    boundaries = [0, *marks, n + 1]
    assert boundaries == sorted(set(boundaries))
    used = set()
    for left, right in zip(boundaries, boundaries[1:]):
        letters = set(word[left:right - 1])
        assert letters in (set(), {'0'}, {'9'})
        inside = range(left + 1, (right - 2)//2 + 1)
        failures = failed.intersection(inside)
        assert not used.intersection(failures)
        used.update(failures)
        assert len(failures) >= len(inside)//2
        assert right <= 2*left + 4*len(failures) + 5
    assert n + 6 <= (4*len(failed) + 10) * 2**len(marks)
    return len(failed)


def factors(word, m):
    return {word[i:i+m] for i in range(len(word)-m+1)}


def main():
    true = exact_digits(10, 520)
    print("Passing homogeneous rows out of 256, for 0 and 9:", check_constant_rows(true, 256))
    number = 0
    for n in range(1, 10):
        for a in ('0', '9'):
            for letters in product((a, '4'), repeat=n):
                word = ''.join(letters)
                check_marked_prefix(word, [i for i, d in enumerate(word, 1) if d != a])
                number += 1
    # The intervals may choose different endpoints, independently of one another.
    mixed = '0'*15 + '4' + '9'*42 + '8' + '0'*85
    print("Marked prefix checks:", number, "and a two-mark example with",
          check_marked_prefix(mixed, [16, 59]), "internal failed rows.")

    # An arbitrary word in {0,9} need not have separated passing rows.
    alternating = '90'*200
    assert all(bare_pass(alternating, 1, n) for n in (65, 66))
    print("The period-2 candidate 9090... passes both rows 65 and 66.")

    # A globally periodic candidate, with no digit 7, can pass the whole
    # window despite four different raw digits.
    first, last = 178, 181
    candidate = '8380000'*60
    assert true[first-1:last] == '7999'
    observed = candidate[first-1:last]
    assert observed == '8000'
    assert all(bare_pass(candidate, 1, n) for n in range(first, last+1))
    assert sum(a != b for a, b in zip('7999', observed)) == 4
    assert sum((a == '7') != (b == '7') for a, b in zip('7999', observed)) == 1
    for m in range(1, 5):
        fresh = factors('7999', m) - factors(observed, m)
        assert len(fresh - {'0'*m, '9'*m}) <= m
    assert factors('7999', 2) - factors(observed, 2) == {'79', '99'}
    print("Rows 178..181: true 7999, period-7 candidate (8380000)... reads 8000, four passes.")


if __name__ == "__main__":
    main()
