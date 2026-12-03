"""Construct six-letter decimal words with prescribed displacement and few mismatches."""

from itertools import product

from decimal_translation_hamming import distance_terms, sqrt2_decimal_digits


ALPHABET = (0, 1, 4, 6, 8, 9)
PAIRS = {
    difference: [(a, b) for a in ALPHABET for b in ALPHABET if b - a == difference]
    for difference in range(-9, 10)
}


def matches_from_right(digits):
    """Each maximal alternating 0/9 run ends at a matched digit."""
    matches = [False] * len(digits)
    for i in reversed(range(len(digits))):
        digit = digits[i]
        if digit in (0, 9):
            alternates = i + 1 < len(digits) and digits[i + 1] == 9 - digit
            matches[i] = not (alternates and matches[i + 1])
    return matches


def six_letter_words(digits):
    matches = matches_from_right(digits)
    left_word = [0] * len(digits)
    right_word = [0] * len(digits)
    carry = int(digits[-1] == 9)
    low_carry = carry
    for i in reversed(range(len(digits))):
        digit = digits[i]
        value = digit + carry
        if matches[i]:
            outgoing = int(digit == 9)
        elif i > 0 and matches[i - 1]:
            outgoing = int(digits[i - 1] == 9)
        else:
            outgoing = int(value > 5)
        difference = value - 10 * outgoing
        choices = PAIRS[difference]
        left_word[i], right_word[i] = choices[0]
        assert (difference == 0) == matches[i]
        if not matches[i] and (i == 0 or not matches[i - 1]):
            assert abs(difference) <= 5 and len(choices) >= 2
        carry = outgoing
    return left_word, right_word, carry, low_carry


def number(word):
    return sum(digit * 10**i for i, digit in enumerate(reversed(word)))


def check_windows():
    tested = 0
    for digits in product((0, 1, 8, 9), repeat=6):
        left, right, high, low = six_letter_words(digits)
        assert number(right) - number(left) == number(digits) + low - 10**len(digits) * high
        for a in range(len(digits)):
            for b in range(a + 1, len(digits) + 1):
                observed = sum(x != y for x, y in zip(left[a:b], right[a:b]))
                optimum = sum(distance_terms(digits[a:b], 10))
                assert optimum <= observed <= optimum + 1
                if b == len(digits):
                    assert observed == optimum
                tested += 1
    print(f"Verified {tested:,} windows of six-digit shifts")


if __name__ == "__main__":
    check_windows()
    digits = sqrt2_decimal_digits(1, 100_000)
    left, right, high, low = six_letter_words(digits)
    mismatches = sum(x != y for x, y in zip(left, right))
    assert mismatches == sum(distance_terms(digits, 10))
    print(f"sqrt(2), 100,000 places: {mismatches:,} mismatches, end carries {high},{low}")
    print("First 32 digits of the constructed words:")
    for word in (left, right):
        print("".join(map(str, word[:32])))
