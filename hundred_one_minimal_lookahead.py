"""Compare lifted marker masks by exact grouping of decimal grid cells."""

Q = 101
ALL = frozenset(range(1, Q))
INITIAL_EDGES = {10, 11, 90, 91}


def orbit(a):
    return {a * 10**j % Q for j in range(4)}


def fixed_labels(digit):
    labels = INITIAL_EDGES.copy()
    if 1 <= digit <= 8:
        return labels | orbit(digit) | orbit(9 - digit)
    return orbit(1) | orbit(9)


def masks(rows, digit, time):
    # Cell index h refers to [h/(10q),(h+1)/(10q)) at the current time.
    # Bit a still identifies the original row at time zero.
    return [
        sum(1 << a for a in rows
            if ((h + 10 * (10**time * a % Q)) % (10 * Q)) // Q == digit)
        for h in range(10 * Q)
    ]


def check(digit, depth, rows):
    length = Q * 10**depth
    region = [0] * length
    mids = [e * Q * 10 ** (depth - 1) for e in (digit, digit + 1)]
    if depth == 1:
        widths = [(9, 1), (1, 9)]
    else:
        lower = 9 if digit == 0 else 1 if digit == 9 else 9 - digit
        upper = 1 if digit == 0 else 9 if digit == 9 else digit
        widths = [(lower, upper)] * 2
    for center, (low, high) in zip(mids, widths):
        for offset in range(-low, high):
            region[(center + offset) % length] = 1

    tables = [masks(rows, digit, t) for t in range(depth)]
    steps = [10 ** (depth - t - 1) for t in range(depth)]
    answers = {}
    keys = []
    for cell in range(length):
        key = tuple(table[(cell // step) % (10 * Q)] for table, step in zip(tables, steps))
        keys.append(key)
        bit = cell // (length // 10) == digit
        answers[key] = answers.get(key, 0) | (1 << bit)
    for key, ambiguous in zip(keys, region):
        assert (answers[key] == 3) == bool(ambiguous)


def edge_cases_sqrt2():
    from math import isqrt

    end = 450
    scale = 10 ** (2 * end + 8)
    p = isqrt(2 * scale**2)
    assert p*p < 2*scale**2 < (p+1)*(p+1)
    # Use enclosing rational intervals, including the error in the unrounded root.
    for j in range(2, end + 1):
        unit = scale // 10**j
        rem = p % unit
        assert all((10 * (rem + 1) * Q * 10**j < (b * Q * 10**j - 20) * unit or
                    10 * rem * Q * 10**j > (b * Q * 10**j + 70) * unit)
                   for b in (7, 8))


def main():
    count = 0
    for digit in range(10):
        for depth in range(1, 4 if digit == 7 else 3):
            for rows in (ALL, fixed_labels(digit)):
                check(digit, depth, rows)
                count += Q * 10**depth
        check(digit, 1, INITIAL_EDGES | {1, 100})
        count += Q * 10
    assert len(fixed_labels(7)) == 12
    assert len(set().union(*(orbit(a) for a in fixed_labels(7)))) == 16
    edge_cases_sqrt2()
    print(f"{count} exact label-cell comparisons; 449 square-root positions")


if __name__ == "__main__":
    main()
