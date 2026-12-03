"""Count sliding decimal words in an exactly certified prefix of sqrt(2)-7/9."""

import argparse
from decimal import Decimal, Inexact, localcontext


def certified_digits(length):
    with localcontext() as ctx:
        ctx.prec = length + 20
        ctx.Emax = max(ctx.Emax, 2 * length + 10)
        ctx.Emin = -ctx.Emax
        scale = Decimal(1).scaleb(length)
        guess = ((Decimal(2).sqrt() - Decimal(7) / 9) * scale).to_integral_value(
            rounding="ROUND_FLOOR"
        )
        ctx.prec = 2 * length + 10
        ctx.traps[Inexact] = True
        # Both sides are nonnegative integers. Squaring bounds the true floor.
        left = 9 * guess + 7 * scale
        if not left**2 <= 162 * scale**2 < (left + 9) ** 2:
            raise ArithmeticError("prefix failed its exact square inequalities")
        return format(guess, "f").zfill(length)


def count_words(digits, width):
    total = 10**width
    seen = bytearray(total)
    count = 0
    value = 0
    last_end = 0
    for end, char in enumerate(digits, 1):
        value = (10 * value + ord(char) - ord("0")) % total
        if end >= width and not seen[value]:
            seen[value] = 1
            count += 1
            last_end = end
            if count == total:
                break
    return count, last_end


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--digits", type=int, default=2_000_000)
    parser.add_argument("--max-word", type=int, default=6)
    args = parser.parse_args()
    if not 1 <= args.max_word <= args.digits:
        parser.error("word lengths must be between 1 and the prefix length")
    digits = certified_digits(args.digits)
    print(f"Certified {len(digits)} digits. Prefix starts {digits[:24]}.")
    print("width distinct last_new_word_end")
    for width in range(1, args.max_word + 1):
        print(width, *count_words(digits, width))
