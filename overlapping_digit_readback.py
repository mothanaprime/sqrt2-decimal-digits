"""Check overlapping decimal readbacks with integer arithmetic."""

from itertools import product
from math import isqrt

from doubled_prefix_backward_sieve import norm_pair
from sqrt2_prefix_exceptions import exact_digits


def below_root_multiple(left, right):
    """Return left < sqrt(2) * right for positive right."""
    return left < 0 or left**2 < 2 * right**2


def row_result(block, n, lookahead=1):
    """Return the digit decoded by parity, and whether both width tests hold."""
    scale = 10**(n + lookahead)
    square = scale**2
    complement = scale - 1 - block
    lower, upper = norm_pair(block, scale, 10**lookahead // 2)
    digit = ((lower + upper - 1) // 2) % 10 if (lower + upper) % 2 else None
    lower_ok = below_root_multiple(
        10**lookahead * (lower * square + block**2), 2 * (block + 1) * square
    )
    upper_ok = below_root_multiple(
        10**lookahead * (upper * square - complement**2 - 2 * scale),
        2 * (complement + 1) * square,
    )
    return digit, lower_ok and upper_ok


def direction(n):
    # {10^n sqrt(2)} > sqrt(2)/10 iff (10^(n+1)-1)sqrt(2) > 10 P_n.
    q = 10**n
    prefix = isqrt(2 * q**2)
    return 1 if 2 * (10*q - 1)**2 > (10 * prefix)**2 else -1


def check_window(word, true_word, rows, first, strengthened):
    """word starts at position first. rows holds the precomputed readbacks."""
    observed = word[:len(rows)]
    wrong = sum((left == '7') != (right == '7')
                for left, right in zip(observed, true_word))
    failed = []
    start = 0
    for end in range(len(rows) + 1):
        if end < len(rows):
            digit, widths = rows[end]
            if digit == int(observed[end]) and (widths or not strengthened):
                continue
            failed.append(end)
        if start < end:
            modulus = 10**(end - start)
            delta = (int(observed[start:end]) - int(true_word[start:end])) % modulus
            assert delta in (0, direction(first + end - 1) % modulus)
        start = end + 1
    if strengthened:
        assert wrong <= len(failed) + (len(rows) - 1 not in failed)
    else:
        assert wrong <= 2 * len(failed) + 1
    return len(failed), wrong


def read_rows(word, first, last):
    return [row_result(int(word[n-first+1:2*n+2-first]), n)
            for n in range(first, last + 1)]


def main():
    true = exact_digits(10, 3123)
    for n in range(1, 513):
        block = int(true[n:2*n+1])
        assert row_result(block, n) == (int(true[n-1]), True)
    for n in (1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024):
        assert row_result(int(true[n:3*n]), n, n) == (int(true[n-1]), True)

    # Test every possible lookahead for a pair of consecutive rows, including
    # leading zeroes and words for which the sum of the two norms is even.
    tables = {n: [row_result(block, n) for block in range(10**(n+1))]
              for n in (1, 2)}
    survivors = set()
    for digits in product("0123456789", repeat=5):
        word = ''.join(digits)
        rows = [tables[1][int(word[1:3])], tables[2][int(word[2:5])]]
        failures, _ = check_window(word, true[:2], rows, 1, False)
        check_window(word, true[:2], rows, 1, True)
        if not failures:
            survivors.add(word[:2])
    assert survivors == {'41', '42'}

    first, last = 1559, 1561
    word = '808' + '1' * (2*last+1-first+1-3)
    rows = read_rows(word, first, last)
    assert [d for d, _ in rows] == [8, 7, 8]
    assert true[first-1:last] == '777'
    assert check_window(word, '777', rows, first, False) == (1, 3)
    check_window(word, '777', rows, first, True)

    # A one-row example in which even the strengthened test misses a true 7.
    assert true[58] == '7'
    assert row_result(3, 59) == (8, True)
    print('512 true ordinary rows and 11 dyadic longer rows passed both checks.')
    print('All 100000 five-digit candidates checked; surviving initial blocks: 41, 42.')
    print('Rows 1559..1561: candidate 808, true 777, decoded 878, one ordinary failure.')
    print('Row 59: block 0^59 3 decodes as 8 and passes both widths; true digit 7.')


if __name__ == '__main__':
    main()
