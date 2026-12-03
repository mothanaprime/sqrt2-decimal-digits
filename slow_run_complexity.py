"""Check a finite instance of the random-boundary construction by exact counting."""

from fractions import Fraction


CODE = {'1': '20200000', '4': '20200200'}


def sample_runs():
    runs = []
    for j in range(5, 11):
        scale = 2**j
        pairs = (j - 3).bit_length()
        width = scale // (10 * pairs)
        for s in range(pairs):
            centre = scale + (2 * s + 1) * scale // (2 * pairs)
            offset = (j**2 + 17 * s + 3) % (2 * width + 1) - width
            runs.extend([centre + offset, centre - offset])
    return runs


def check_multiplication():
    base = 10**8
    for m in range(1, 36):
        # The next fractional tail begins with one of the two complete words.
        lower = m * int(CODE['1']) // base
        upper = m * (int(CODE['4']) + 1) // base
        assert lower == upper
        product = [f'{(m * int(code) + lower) % base:08d}' for code in CODE.values()]
        if m < 35:
            assert all('7' not in word for word in product)
        else:
            assert product == ['07000007', '07007007']


def check_periodic_approximation(runs):
    base = 10**8
    old, new = (int(CODE[symbol]) for symbol in ('1', '4'))
    first_scale = base ** runs[0]
    prefix = old * ((first_scale - 1) // (base - 1))
    approximation = Fraction(prefix * (base - 1) + new, first_scale * (base - 1))
    rough_denominator = approximation.denominator
    for prime in (2, 5):
        while rough_denominator % prime == 0:
            rough_denominator //= prime
    assert approximation.denominator // rough_denominator == first_scale // 200

    # After the next run the word switches back to the smaller code. Enclose
    # all continuations after this one fixed block between the two pure tails.
    shared_scale = first_scale * base**runs[1]
    errors = [
        (Fraction(new, base - 1) - (old + Fraction(tail, base - 1)) / base) / shared_scale
        for tail in (old, new)
    ]
    assert min(errors) == Fraction(200, base * shared_scale)
    assert max(errors) == Fraction(200, (base - 1) * shared_scale)
    print('periodic approximation (prefix digits, equal following digits):', 8 * runs[0], 8 * runs[1])


def main():
    check_multiplication()
    runs = sample_runs()
    check_periodic_approximation(runs)
    assert all(len(side) == len(set(side)) for side in (runs[::2], runs[1::2]))
    source = ''.join(('1' if i % 2 == 0 else '4') * length for i, length in enumerate(runs))
    encoded = ''.join(CODE[digit] for digit in source)
    assert [i for i in range(len(encoded)) if encoded.startswith('202', i)] == list(range(0, len(encoded), 8))
    print('run pairs, source length, coded length:', len(runs) // 2, len(source), len(encoded))
    print('counts of 2 in the code and of 7 in its 35th multiple:', encoded.count('2'), 2 * len(source) + source.count('4'))
    for n in (64, 128, 256, 512):
        # Future runs and the final three runs exceed n. Every one-switch word
        # already occurs, and every possible two-switch word lies in this prefix.
        assert min(runs[-3:]) >= n
        expected = 2 * n + sum(min(a, max(0, n - 1 - b)) for a, b in zip(runs, runs[1:]))
        counts = {source[i:i+n] for i in range(len(source) - n + 1)}
        assert len(counts) == expected
        coded_count = len({encoded[i:i+n] for i in range(len(encoded) - n + 1)})
        print(n, expected, coded_count)


if __name__ == '__main__':
    main()
