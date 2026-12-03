"""Recompute the finite checks for the weighted marker-span estimates."""

from collections import Counter
from itertools import combinations
from math import comb, isqrt


def multiply(left, right, length):
    result = [0] * min(length, len(left) + len(right) - 1)
    for i, value in enumerate(left):
        if value:
            for j in range(min(len(right), len(result) - i)):
                result[i + j] += value * right[j]
    return result


def power_mod_monomial(poly, exponent, length):
    """Return poly**exponent modulo T**length, with integer coefficients."""
    result = [1]
    while exponent:
        if exponent % 2:
            result = multiply(result, poly, length)
        exponent //= 2
        if exponent:
            poly = multiply(poly, poly, length)
    return result


def digit_samples(length, shift, span):
    scale = 10**length
    integer, fraction = divmod(isqrt(2 * 10**(2 * (length + shift))), scale)
    yield [integer] + list(map(int, str(fraction).zfill(length)))
    marks = set(range(min(9, span))) if span < 10 else set(range(8)) | {9}
    period = [integer] + [2 * ((i - 1) % span in marks) for i in range(1, length + 1)]
    yield period
    edited = period.copy()
    edited[length // 3], edited[2 * length // 3] = 7, 5
    yield edited


def check_cutoffs(digits, shift, span, prime):
    length = len(digits) - 1
    difference = [digits[i] - (digits[i - span] if i >= span else 0) for i in range(length)]
    powered = power_mod_monomial(difference, prime, length)
    factor = (2 * 10**(2 * shift)) ** ((prime - 1) // 2)
    coefficients = [(-1)**t * comb(prime - 1, t) for t in range(prime)]
    weighted_prefixes = []
    window = cutoff = 0
    counts = Counter()
    for j in range(length):
        window = (10 * window + difference[j]) % prime
        weighted_prefixes.append(window)
        terms = min(prime, j // span + 1)
        correction = sum(coefficients[t] * difference[j - t * span] for t in range(terms))
        cutoff = 10 * cutoff + powered[j] - factor * correction
        prefix_correction = sum(coefficients[t] * weighted_prefixes[j - t * span] for t in range(terms))
        i, remainder = divmod(j, prime)
        predicted = pow(10, remainder, prime) * weighted_prefixes[i] - factor * prefix_correction
        assert (cutoff - predicted) % prime == 0
        counts['cutoffs'] += 1
        if remainder == 0:
            raw_window = 0
            for digit in digits[max(0, i - span + 1):i + 1]:
                raw_window = (10 * raw_window + digit) % prime
            assert weighted_prefixes[i] == raw_window
            if not any(difference[max(0, j - (prime - 1) * span + 1):j + 1]):
                assert prefix_correction % prime == 0 and cutoff % prime == raw_window
                counts['clean'] += 1
                counts['clean_nonzero'] += bool(raw_window)
    return counts


def check_circular_words(span):
    counts = [0, 0, 0]
    for indices in combinations(range(span - 9 + 1), 9):
        marks = [i + index for i, index in enumerate(indices)]
        if marks[0] == 0 and marks[-1] == span - 1:
            continue
        residue = sum(marks) % 3
        block = 2 * sum(10**i for i in marks)
        assert (block % 27 != 0) == (residue != 2)
        assert block % 27 or block % 37
        counts[residue] += 1
    total = span * comb(span - 9, 9) // (span - 9)
    third = span // 3
    correction = third * comb(third - 3, 3) // (third - 3)
    other = (total - correction) // 3
    assert counts == [other + correction, other, other]
    return counts


if __name__ == '__main__':
    for prime, spans in [(11, (2, 12, 20)), (37, (3, 12, 21))]:
        counts = Counter()
        for span in spans:
            for shift in (0, 2):
                for digits in digit_samples(600, shift, span):
                    counts.update(check_cutoffs(digits, shift, span, prime))
        print(f'p={prime}', dict(counts))
    for span in (24, 27, 30):
        print(f'd={span}', check_circular_words(span))
