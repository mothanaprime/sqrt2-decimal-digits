"""Exact minimum number of symmetric translates for a word in an even base."""

import argparse
from collections import Counter
from fractions import Fraction
from itertools import product

ALPHABET = '0123456789abcdefghijklmnopqrstuvwxyz'


def best_extension(word, delay, right, radix):
    """Closest eligible return cylinder on the requested side of the midpoint."""
    length = len(word)
    if delay <= length:
        if word[delay:] != word[:length-delay]:
            return None
        value = int(word[-delay:],radix)
        return value if (2*value >= radix**delay) == right else None
    leading = radix**(delay-length)//2 - int(not right)
    return leading * radix**length + int(word,radix)


def minimum_with_witness(word, radix=10):
    """The first compatible pair gives an optimal alternating periodic orbit."""
    limit = 2 * len(word) + 2
    extensions = [[best_extension(word, d, side, radix) for d in range(1, limit)]
                  for side in (False, True)]
    for cost in range(2, limit+1):
        for d in range(1, cost):
            e = cost - d
            a, b = extensions[0][d-1], extensions[1][e-1]
            if a is None or b is None:
                continue
            p, q = radix ** d, radix ** e
            if 2*(p*b-q*(a+1)) >= p*q:
                continue
            denominator = p*q-1
            u, v = Fraction(q*a+b,denominator), Fraction(p*b+a,denominator)
            if not 0 < u < Fraction(1,2) < v < 1 or 2*(v-u) >= 1:
                raise ArithmeticError(f'Alternating certificate failed for {word}, delays {d},{e}')
            numerator, remainder = divmod(int(word,radix)*denominator + q*a+b, radix**len(word))
            if remainder:
                raise ArithmeticError('The two decimal return paths did not close')
            return cost, d, e, numerator
    raise ArithmeticError(f'Expected the universal periodic cover for {word}')


def check_period(word, cost, numerator, radix=10):
    """Check the geometry on the actual rotated centers independently of the bounds."""
    denominator = radix**cost-1
    base = radix**len(word)
    offset = int(word,radix)*denominator
    relative = []
    point = numerator
    for _ in range(cost):
        relative.append(base*point - offset)
        point = (radix*point) % denominator
    left = max((u for u in relative if 0 < 2*u < denominator), default=None)
    right = min((v for v in relative if denominator < 2*v < 2*denominator), default=None)
    return left is not None and right is not None and 2*(right-left)<denominator


def format_block(number, width, radix):
    digits = []
    for _ in range(width):
        number, digit = divmod(number,radix)
        digits.append(ALPHABET[digit])
    return ''.join(reversed(digits))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('word', nargs='?', help='digit word; leading zeroes are retained')
    parser.add_argument('--length', type=int, help='enumerate all words of this length')
    parser.add_argument('--base', type=int, default=10, help='even base from 2 to 36, default 10')
    args = parser.parse_args()
    radix = args.base
    if radix%2 or not 2<=radix<=36:
        parser.error('base must be even and between 2 and 36')
    if args.length is not None:
        if args.length < 1:
            parser.error('length must be positive')
        counts = Counter()
        for digits in product(ALPHABET[:radix], repeat=args.length):
            word = ''.join(digits)
            cost, _, _, numerator = minimum_with_witness(word,radix)
            if not check_period(word,cost,numerator,radix):
                raise ArithmeticError(f'Circle verification failed for {word}')
            counts[cost] += 1
        print('minimum words')
        for cost, count in sorted(counts.items()):
            print(cost, count)
    elif args.word and all(ch in ALPHABET[:radix] for ch in args.word.lower()):
        cost, d, e, numerator = minimum_with_witness(args.word,radix)
        if not check_period(args.word,cost,numerator,radix):
            raise ArithmeticError(f'Circle verification failed for {args.word}')
        print(f'minimum {cost}, left/right return times {d}/{e}, periodic block {format_block(numerator,cost,radix)}')
    else:
        parser.error('supply a word in the chosen base or --length')


if __name__ == '__main__':
    main()
