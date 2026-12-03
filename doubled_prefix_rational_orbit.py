"""Check the doubled-prefix predictor and its modular phases for sqrt(2)."""

from math import isqrt


def coprime_part(value):
    for prime in (2, 5):
        while value % prime == 0:
            value //= prime
    return value


def order_of_ten(q):
    """Directly enumerate the period for the small moduli in the table."""
    assert q > 1 and q % 2 and q % 5
    length, residue = 1, 10 % q
    while residue != 1:
        residue = (10 * residue) % q
        length += 1
    return length


def main():
    sample = {16, 24, 29, 32, 64, 128, 256, 512, 1024}
    rounded_up = changed_mask = 0
    print("n  overshoot  actual_sevens  predicted_sevens  changed_address")
    for n in range(1, 1025):
        t = 10**n
        prefix = isqrt(2 * t**2)
        remainder = 2 * t**2 - prefix**2
        predicted = t * remainder // (2 * prefix)
        full = isqrt(2 * t**4)
        actual = full - t * prefix
        assert 0 < remainder <= 2 * prefix and full**2 < 2 * t**4 < (full + 1)**2
        assert predicted - actual in (0, 1)
        upper = t * prefix + predicted
        assert upper - (upper**2 > 2 * t**4) == full
        true_word = str(actual).zfill(n)
        predicted_word = str(predicted % t).zfill(n)
        changes = [j for j, (a, b) in enumerate(zip(true_word, predicted_word), 1)
                   if (a == "7") != (b == "7")]
        assert len(changes) <= 1
        rounded_up += predicted > actual
        changed_mask += bool(changes)
        if n in sample:
            # After the first digit the actual long-division modulus is prefix.
            phase = pow(10, 2 * n + 1, prefix)
            for digit in predicted_word[1:]:
                quotient, phase = divmod(10 * phase, prefix)
                assert int(digit) == quotient
            print(n, predicted - actual, true_word.count("7"), predicted_word.count("7"),
                  changes[0] if changes else "-")
    print("Rounded up and changed 7-mask for n=1..1024:", rounded_up, changed_mask)

    print("n  prefix  coprime_part  order")
    for n in range(1, 7):
        prefix = isqrt(2 * 10**(2 * n))
        q = coprime_part(prefix)
        print(n, prefix, q, order_of_ten(q))
    for n in range(1, 65):
        t = 10**n
        q = 3 * t - 1
        word = t * (t**2 % q) // q
        assert 9 * word == 4 * (t - 1)


if __name__ == "__main__":
    main()
