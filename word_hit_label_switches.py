"""Count disjoint sets of translated occurrences, using integer square roots."""

from math import isqrt
import sys


def reports(word, count):
    width = len(word)
    target = int(word)
    base = 10**width
    modulus = base + 1
    assert 0 < target < base - 1
    scale = modulus * 10**(count + width)
    prefix = isqrt(2 * scale**2)
    assert prefix**2 < 2 * scale**2 < (prefix + 1)**2
    digits = str(prefix)
    head = len(digits) - count
    value = int(digits[:head])
    inverse = 1
    step = pow(10, -1, modulus)
    for n, digit in enumerate(digits[head:]):
        # value agrees with floor(q * 10**(n+k) * sqrt(2)) modulo M*q.
        offset = (value - modulus * target) % base
        first = (modulus * target + offset - value) // base
        hits = {(first * inverse) % modulus}
        if offset == 0:
            hits.add(((first + 1) * inverse) % modulus)
        if n < 200:
            power = 10**(n + width)
            exact = isqrt(2 * (modulus * power)**2)
            direct = {
                r for r in range(modulus)
                if (exact + r * power) // modulus % base == target
            }
            assert hits == direct
        yield hits
        value = (10 * value + int(digit)) % (base * modulus)
        inverse = inverse * step % modulus


def check(word, count):
    width = len(word)
    rows = list(reports(word, count))
    disjoint = 0
    for start in range(width):
        chain = rows[start::width]
        changes = 0
        selected = next(iter(chain[0]))
        for left, right in zip(chain, chain[1:]):
            if left & right:
                assert left == {selected}
            else:
                selected = next(iter(right))
                changes += 1
        assert 9 * (len(chain) - 1) <= 37 * changes**2 + 46 * changes + 37
        disjoint += changes
    print(word, count, sum(0 in row for row in rows),
          sum(len(row) == 2 for row in rows), disjoint)


if __name__ == "__main__":
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(110000)
    print("word starts original double disjoint")
    for word in ("7", "07", "70", "777"):
        check(word, 100000)
