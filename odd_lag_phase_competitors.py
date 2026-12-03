"""Exact witnesses for the two-digit targets competing with 75, 89 and 98."""
import argparse
from fractions import Fraction
from functools import lru_cache


EXCEPTIONS = {27, 57, 72, 75, 89, 98}


def row_digits(den, p, parity, u, c, count):
    """One long-division column, in order of the consecutive lag blocks."""
    pt = (10**parity * p) % den
    digits = []
    for i in range(count):
        shift = 9 * pt * (i // 2)
        if i % 2 == 0:
            residue, digit = (u + shift) % den, c
        else:
            residue, digit = (pt - 1 - u - shift) % den, 9 - c
        digits.append((10 * residue + digit) // den)
    return digits


@lru_cache(maxsize=None)
def steps(p, parity, u, count):
    return [(c, (10*u + c) % 99) for c in range(10)
            if 7 not in row_digits(99, p, parity, u, c, count)]


def paths(p, start, parity, count, length):
    """Keep one representative input word for each reachable remainder."""
    states = {start: ''}
    for _ in range(length):
        after = {}
        for u, prefix in states.items():
            for c, v in steps(p, parity, u, count):
                after.setdefault(v, prefix + str(c))
        states = after
        parity = 1 - parity
    return states


def three_then_two(p):
    for u in range(99):
        target = (p - 1 - u) % 99
        heads = paths(p, u, 0, 10, 3)
        if target in heads:
            cycles = paths(p, target, 1, 9, 2)
            if target in cycles:
                return u, heads[target], cycles[target]
    return None


def input_point(den, u, head, cycle, repeats):
    digits = head + cycle * repeats
    word = 0
    for c in digits:
        word = 10*word + int(c)
    return (u + Fraction(word + 1, 10**len(digits) + 1)) / den


def center_works(p, a, ell):
    scale = 10**5
    for i in range(10):
        shift = 9*p*(i//2)
        c = (a+shift if i % 2 == 0 else p-a-shift) % 99
        sign = 1 if i % 2 == 0 else -1
        numerator = (c*(scale+1) + sign*ell) % (99*(scale+1))
        if i < 9:
            if '7' in f'{c:02}' or '7' in f'{scale*numerator//(99*(scale+1)):05}':
                return False
        else:
            if c and 1000*abs(ell) >= scale+1:
                return False
            if '7' in f'{1000*numerator//(99*(scale+1)):03}':
                return False
    return True


def two_digit_center(p):
    for n in [0, -1, 1, -2, 2, -3, 3]:
        for a in range(99):
            ell = (p - 11*a) % 99 + 99*n
            if center_works(p, a, ell):
                return a, ell
    return None


def check_27_path(head, cycle, start, row9):
    u = start
    for i, c in enumerate(head + cycle):
        digits = row_digits(11, 3, i % 2, u, int(c), 10)
        assert 7 not in digits[:9]
        if i < len(row9):
            assert digits[9] == int(row9[i])
        u = (10*u + int(c)) % 11
        if i+1 in (len(head), len(head)+len(cycle)):
            assert u == (2 - start) % 11


def normalized_distances(d):
    """All 99 exact circular distances multiplied by 10^(8d)."""
    scale = 10**d
    den = 99*(scale+1)
    period = 22*d
    weights = [10**(period-i) for i in range(period+1)]
    values = []
    for p in range(99):
        least = None
        for m in range(scale+1):
            rem = 99*m+p
            for i in range(1, period+1):
                digit, rem = divmod(10*rem, den)
                if digit == 7:
                    distance = min(rem, den-rem)*weights[i]
                    break
            else:
                distance = 0
            if least is None or distance < least:
                least = distance
        values.append(Fraction(least, 99*10**(period-8*d)))
    return values


def verify(full_ranking=False):
    witnesses = {p: three_then_two(p) for p in range(99)}
    assert {p for p, path in witnesses.items() if path is None} == EXCEPTIONS
    assert witnesses[28] == (4, '775', '00')
    assert witnesses[79] == (10, '166', '99')
    centers = {p: two_digit_center(p) for p in range(99)}
    assert {p for p, c in centers.items() if c is None} == EXCEPTIONS | {28, 79}
    print('Three-digit heads and two-digit cycles cover 93 targets. Two-digit centers cover 91.')
    for p, path in witnesses.items():
        if path is None:
            continue
        u, head, cycle = path
        for d in (3, 5, 7, 17):
            scale = 10**d
            y = input_point(99, u, head, cycle, (d-3)//2)
            assert ((scale+1)*y - Fraction(p, 99)).denominator == 1
            count = 9*d + 3
            assert '7' not in str(int(10**count*y)).zfill(count)
    for p, center in centers.items():
        if center is None:
            continue
        a, ell = center
        for d in (5, 7, 17):
            scale = 10**d
            y = (Fraction(a, 99) + Fraction(ell, 99*(scale+1))) % 1
            assert ((scale+1)*y - Fraction(p, 99)).denominator == 1
            count = 9*d + 3
            assert '7' not in str(int(10**count*y)).zfill(count)
    check_27_path('0494804', '9504', 0, '4500')
    check_27_path('49480', '4950', 2, '22774')
    for d in (5, 7, 9, 11, 17, 19):
        if d % 4 == 1:
            head, cycle, start, row9 = '49480', '4950', 2, '22774'
        else:
            head, cycle, start, row9 = '0494804', '9504', 0, '4500'
        y = input_point(11, start, head, cycle, (d-len(head))//4)
        assert ((10**d+1)*y - Fraction(27,99)).denominator == 1
        count = 9*d + len(row9)
        word = str(int(10**count*y)).zfill(count)
        assert '7' not in word[:9*d] and word[9*d:] == row9
    for d in (3, 5, 7, 9, 11, 17):
        scale = 10**d
        y = Fraction(96,99) - Fraction(9,99*(scale+1))
        assert ((scale+1)*y-Fraction(57,99)).denominator == 1
        word = str(int(10**(9*d+2)*y)).zfill(9*d+2)
        assert '7' not in word[:-2] and word[-2:] == '87'
        remainder = (10**(9*d+2)*y) % 1
        assert (1-remainder)*(1+Fraction(1,scale))/100 == (12-Fraction(888,scale))/9900
    for d in (1, 3):
        vals = normalized_distances(d)
        best = sorted(range(99), key=vals.__getitem__, reverse=True)
        print(f'd={d}, top four (target, normalized distance):', [(p,str(vals[p])) for p in best[:4]])
        if full_ranking and d == 3:
            for p in best:
                print(f'{p:02}: {vals[p]}')
        if d == 1:
            assert vals[27] == Fraction(3,11) and best[0] == 27 and vals[27] > vals[best[1]]
        else:
            assert best[:4] == [75, 89, 98, 57]
            assert vals[75] == Fraction(133,41250)
            assert vals[89] == Fraction(26927,9900000)
            assert vals[57] == Fraction(463,412500)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--full-ranking', action='store_true', help='print all 99 distances for lag 3')
    verify(parser.parse_args().full_ranking)
