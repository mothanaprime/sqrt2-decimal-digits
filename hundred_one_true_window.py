"""Find a shortest 101-multiple forcing prefix in a fixed window of sqrt(2)."""

from gmpy2 import isqrt, mpz


def fractional_digits(radicand, length):
    value = radicand * mpz(10) ** (2 * length)
    root = isqrt(value)
    assert root**2 <= value < (root + 1)**2
    return root.digits()[-length:]


def first_seven_masks():
    # Before reading digit e the remainder is (10^i * k + prefix) mod 101.
    masks = []
    for factor in (1, 10, 100, 91):
        by_prefix = []
        for prefix in range(101):
            by_digit = [0] * 10
            for k in range(101):
                remainder = (factor * k + prefix) % 101
                for digit in range(10):
                    if (10 * remainder + digit) // 101 == 7:
                        by_digit[digit] |= 1 << k
            by_prefix.append(by_digit)
        masks.append(by_prefix)
    return masks


def main():
    first, stop, limit = 1_000_000, 1_100_000, 64
    length = stop + limit
    output = fractional_digits(2 * 101**2, length)
    masks = first_seven_masks()
    all_branches = (1 << 101) - 1
    best, starts = limit, []
    for start in range(first, stop):
        prefix = 0
        remaining = all_branches
        for i in range(best):
            digit = ord(output[start + i]) - ord("0")
            remaining &= ~masks[i % 4][prefix][digit]
            if not remaining:
                if i + 1 < best:
                    best, starts = i + 1, []
                starts.append(start)
                break
            prefix = (10 * prefix + digit) % 101
    assert starts, "sample contained no forcing prefix within the search depth"

    actual = fractional_digits(2, length)
    print("minimum length", best, "number of starts", len(starts))
    for j in starts:
        word = output[j:j + best]
        scale = 10**best
        branches = [str((scale * k + int(word)) // 101).zfill(best) for k in range(101)]
        true_block = actual[j:j + best]
        assert all("7" in row for row in branches)
        assert any("7" not in row[:-1] for row in branches)
        assert true_block in branches
        positions = [j + i + 1 for i, digit in enumerate(true_block) if digit == "7"]
        print("skipped", j, "output", word, "true block", true_block, "positions", positions)


if __name__ == "__main__":
    main()
