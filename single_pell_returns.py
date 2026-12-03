"""Find the earliest certified single Pell return of sqrt(2) in a finite prefix."""

import argparse

import gmpy2

from inverse_power_coverage import fractional_prefix


def first_return(digits, starts, n, d):
    depth = n + n // 3
    width = depth - 2
    scale = 10**width
    target = int(digits[:width]) - int(digits[d:d + width])
    first = starts
    for residue in range(-2, 2):
        pattern = str((target + residue) % scale).zfill(width)
        pos = digits.find(pattern, 0, first + width - 1)
        while pos >= 0:
            # At precision L the omitted signed tail, in last-place units,
            # belongs to (-1,2). Only a boundary case needs more digits.
            places = depth + 5
            while True:
                if max(pos, d) + places > len(digits):
                    raise ValueError("additional guard digits required")
                mod = 10**places
                word_sum = (int(digits[pos:pos + places]) + int(digits[d:d + places])
                            - int(digits[:places]))
                signed = (word_sum + mod // 2) % mod - mod // 2
                threshold = 27 * 10**(places - depth)
                if -threshold + 1 <= signed <= threshold - 2:
                    first = pos
                    break
                if signed + 2 <= -threshold or signed - 1 >= threshold:
                    break
                places += 10
            if pos == first:
                break
            pos = digits.find(pattern, pos + 1, first + width - 1)
    return first if first < starts else None


def check_witness(n, d, pos):
    b = gmpy2.mpz(10)**pos + 10**d - 1
    value = 2*b*b
    root = gmpy2.isqrt(value)
    nearest = root + int(4*value > (2*root + 1)**2)
    scale = 10**(n + n // 3)
    if not (scale*nearest - 27)**2 <= scale**2*value <= (scale*nearest + 27)**2:
        raise ArithmeticError("witness fails its independent quadratic check")
    return gmpy2.isqrt((100*scale)**2 * value) - 100*scale*nearest


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("widths", nargs="+", type=int)
    parser.add_argument("--starts", type=int, default=100_000_000)
    parser.add_argument("--verify-witnesses", action="store_true",
                        help="independently square the Pell witnesses and bound their errors")
    args = parser.parse_args()
    if min(args.widths) < 3 or args.starts < 1:
        parser.error("use n >= 3 and a positive number of starts")
    largest = max(args.widths)
    digits = fractional_prefix(0, max(args.starts, largest) + largest + largest // 3 + 30)
    for n in args.widths:
        hits = [(d, first_return(digits, args.starts, n, d)) for d in range(1, n // 3 + 1)]
        print(f"n={n} depth={n+n//3} first_I={hits}", flush=True)
        if args.verify_witnesses:
            for d, pos in hits:
                if pos is not None:
                    lower = check_witness(n, d, pos)
                    print(f"  d={d} scaled error between {lower}/100 and {lower+1}/100", flush=True)
