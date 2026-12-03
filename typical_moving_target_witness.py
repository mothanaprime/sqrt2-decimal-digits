"""Construct an exact eight-block witness using a column of adjacent sums."""

from itertools import product
from random import Random


def reset_columns():
    representatives = {}
    for source in product(range(2, 5), repeat=9):
        sums = tuple(x + y for x, y in zip(source, source[1:]))
        representatives.setdefault(sums, source)
    assert len(representatives) == 3**9 - 2**9 == 19171
    return representatives


def free_column(target, incoming):
    for first in (0, 1, 2, 3, 4, 5, 6, 8, 9):
        source = [first]
        outgoing = []
        for digit, carry in zip(target, incoming):
            following = (digit - carry - source[-1]) % 10
            if following == 7:
                break
            outgoing.append((source[-1] + following + carry) // 10)
            source.append(following)
        else:
            return source, outgoing
    raise AssertionError("nine input digits cannot forbid all ten initial choices")


def reset_column(baseline, incoming):
    walk = [0]
    for index, carry in enumerate(incoming):
        sign = 1 if index % 2 == 0 else -1
        walk.append(walk[-1] + sign * carry)
    assert max(walk) - min(walk) <= 4
    center = min(walk) + 2
    source = [digit + (value - center) * (-1)**i
              for i, (digit, value) in enumerate(zip(baseline, walk))]
    assert min(source) >= 0 and max(source) <= 6
    assert all(source[i] + source[i+1] + incoming[i] == baseline[i] + baseline[i+1]
               for i in range(8))
    return source


def construct(rows, representatives):
    """Return the nine input blocks as digits, or None if there is no reset column."""
    if len(rows) != 8 or not rows[0] or any(len(row) != len(rows[0]) for row in rows):
        raise ValueError("expected eight nonempty rows of the same length")
    columns = list(zip(*rows))
    pivot = next((i for i, col in enumerate(columns) if col in representatives), None)
    if pivot is None:
        return None
    result = [None] * len(columns)
    carry = [0] * 8
    for i in range(pivot - 1, -1, -1):
        result[i], carry = free_column(columns[i], carry)
    carry = carry[1:] + [0]
    for i in range(len(columns) - 1, pivot, -1):
        result[i], carry = free_column(columns[i], carry)
    result[pivot] = reset_column(representatives[columns[pivot]], carry)
    return list(zip(*result))


def digits_to_integer(rows):
    value = 0
    for row in rows:
        for digit in row:
            value = 10 * value + digit
    return value


def main():
    representatives = reset_columns()
    for incoming in product(range(2), repeat=8):
        for baseline in ((2,) * 9, (4,) * 9, (2, 4, 3, 2, 4, 3, 2, 4, 3)):
            reset_column(baseline, incoming)
    rng = Random(181)
    cases = 0
    for d in (1, 2, 3, 8, 21, 50):
        a = 10**d
        for pivot in range(d):
            rows = [[rng.randrange(10) for _ in range(d)] for _ in range(8)]
            b = [rng.randrange(2, 5) for _ in range(9)]
            for i in range(8):
                rows[i][pivot] = b[i] + b[i+1]
            source = construct(rows, representatives)
            assert all(digit != 7 for row in source for digit in row)
            actual_prefix = (a+1) * digits_to_integer(source) // a % a**8
            assert actual_prefix == digits_to_integer(rows)
            cases += 1
    print(f"{len(representatives)} reset columns; {cases} exact products verified")


if __name__ == "__main__":
    main()
