"""Check the even-base collision inequality and the small-digit premium exactly."""

from math import isqrt


def digits_of_root(m, base, length):
    scaled = m * base ** (2 * length)
    approx = isqrt(scaled)
    assert approx**2 <= scaled < (approx + 1) ** 2
    digits = [0] * (length + 1)
    for i in range(length, 0, -1):
        approx, digits[i] = divmod(approx, base)
    assert approx == isqrt(m)
    return approx, digits


def check(m, base, length):
    p, digits = digits_of_root(m, base, length)
    g = base - 1
    strict = isqrt(g) + 1
    threshold = isqrt(g - 1) + 1
    carry = m - p*p
    prev_exception = 1
    lambda_num, lambda_den = 1, 5
    lifted = [lambda_den * x + (lambda_num * x if x < threshold else 0)
              for x in digits]
    ordinary_sum = lifted_sum = 0
    repeat_rows = high_rows = clean_rows = 0
    missing_odd = exceptional = 0
    for s in range(1, length + 1):
        ordered = sum(digits[i] * digits[s-i] for i in range(1, s))
        lifted_row = sum(lifted[i] * lifted[s-i] for i in range(1, s))
        pairs = [(digits[i], digits[s-i]) for i in range(1, (s+1)//2)]
        v = sum(min(x, y) >= threshold for x, y in pairs)
        u = sum(min(x, y) >= strict for x, y in pairs)
        exception = int(s % 2 == 0 and digits[s//2] % 2 == 1)
        new_carry = base*carry - ordered - 2*p*digits[s]
        assert new_carry > 0 and new_carry >= 2 - exception
        has_diagonal = s % 2 == 0 and digits[s//2] != 0
        clean = carry == new_carry == 2 and digits[s] == 0 and not has_diagonal
        strict_odd = sum(x % 2 == y % 2 == 1 for x, y in pairs)
        if clean:
            assert sum(x*y for x, y in pairs) == g and strict_odd > 0
            clean_rows += 1
        else:
            exceptional += 1
        missing_odd += strict_odd == 0 and not exception
        assert missing_odd <= exceptional
        assert base*(carry-2) + prev_exception*base + exception >= (
            2*g*max(v-1, 0) + 2*(strict*strict-g)*u
        )
        repeat_rows += v >= 2
        high_rows += u >= 1
        ordinary_sum += ordered
        lifted_sum += lifted_row
        half = digits[1:s//2+1]
        small = sum(x for x in half if x < threshold)
        # Both endpoints up through floor(s/2) give sums at most s.
        assert lifted_sum - lambda_den**2 * ordinary_sum >= (
            2*lambda_den*lambda_num*small*sum(half)
        )
        carry = new_carry
        prev_exception = exception
    return repeat_rows, high_rows, clean_rows


def main():
    length = 256
    bases = (2, 4, 6, 8, 10, 16, 26)
    radicands = (2, 3, 5, 7, 11)
    repeats = high = clean = 0
    for b in bases:
        for m in radicands:
            r, h, c = check(m, b, length)
            repeats += r
            high += h
            clean += c
    print(f"Verified {len(bases)*len(radicands)*length} genuine carry rows; "
          f"{repeats} have repeat high pairs, {high} have a strict high pair, "
          f"and all {clean} clean baseline rows have a strict odd pair.")


if __name__ == "__main__":
    main()
