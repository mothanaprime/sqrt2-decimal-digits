"""All nonzero mod-101 lists, with costs restarted at each three-column window."""
import argparse
from functools import lru_cache
from pathlib import Path

DIGITS = [d for d in range(10) if d != 7]
LIVE = {101*n//10000 for n in range(10000) if '7' not in str(n)}
assert LIVE == set(range(101)) - set(range(71, 80))


def report(h, i):
    return sum(1 << r for r in range(1, 101) if (i + 10**(h+1)*r)//101 % 10 == 7)


M = [[report(h, i) for i in range(1010)] for h in range(3)]


def observed(j):
    return M[0][j//100], M[1][j//10 % 1010], M[2][j % 1010]


def projections():
    # Prepend three digits to a live tail. Carries are constant on each fine cell.
    single, ab, ac, bc = set(), set(), set(), set()
    for i in LIVE:
        for c in DIGITS:
            z = 101*c+i
            for b in DIGITS:
                y = 101*b+z//10
                bc.add((M[1][y], M[2][z]))
                for a in DIGITS:
                    x = 101*a+y//10
                    single.add(M[0][x])
                    ab.add((M[0][x], M[1][y]))
                    ac.add((M[0][x], M[2][z]))
    assert tuple(map(len, (single, ab, ac, bc))) == (172, 1693, 14070, 1693)
    return single, ab, ac, bc


ONE, AB, AC, BC = projections()


def bank():
    rows = Path(__file__).with_name('three_column_lists.txt').read_text().splitlines()
    assert len(rows) == 72
    covered = set()
    remaining = {j for j in range(101000) if '7' in str(j//101)}
    for line in rows:
        labels = list(map(int, line.split()))
        assert len(set(labels)) == len(labels) and all(1 <= r <= 100 for r in labels)
        mask = sum(1 << r for r in labels)
        one = {a & mask for a in ONE}
        ab, ac, bc = [{(x & mask, y & mask) for x,y in pair} for pair in (AB, AC, BC)]
        found = set()
        for j in remaining:
            a,b,c = (x & mask for x in observed(j))
            if a in one and (a,b) not in ab and (a,c) not in ac and (b,c) in bc:
                found.add(j)
        covered.update(found)
        remaining.difference_update(found)
    return covered


def minimal(values):
    result = []
    for v in sorted(set(values), key=lambda x: bin(x).count('1')):
        if all(u & ~v for u in result):
            result.append(v)
    return result


@lru_cache(None)
def differences(which, x, y):
    return minimal((a ^ x) | (b ^ y) for a,b in (AB,AC,BC)[which])


def any_list(a,b,c):
    if (a,b) in AB or (a,c) in AC:
        return False
    forbidden = differences(0,a,b) + differences(1,a,c)
    for f in minimal(x ^ a for x in ONE):
        if any(not (v & ~f) for v in forbidden):
            continue
        for e in differences(2,b,c):
            if all(v & ~(e | f) for v in forbidden):
                return True
    return False


def formula(j):
    a,b,c = map(int, f'{j//101:03d}')
    if b == 7:
        t = j % 1010
        return 47 <= t < 918 if a == 7 else 17 <= t < 998
    if a == 7:
        t = j % 10100
        lo = (70,1017,2027,3037,4047,5057,6067,7117,8087,9097)
        hi = (1008,2018,3028,4038,5048,6058,7068,7988,9088,10080)
        return lo[b] <= t < hi[b]
    if c == 7 and a in (0,9):
        lo = (63,53,43,33,23,13,3,0,13,3)
        hi = (93,83,73,63,53,43,33,0,93,83)
        return lo[b] <= j % 101 < hi[b]
    return False


def verify():
    # The exit argument uses full-report fibres on the circle, including wrap.
    for mask in set(M[0]):
        indices = [i for i, value in enumerate(M[0]) if value == mask]
        assert any(all((j-i) % 1010 < 10 for j in indices) for i in indices)
    assert [i for i,v in enumerate(M[0]) if v == M[0][707]] == list(range(698,708))
    assert [i for i,v in enumerate(M[0]) if v == M[0][808]] == list(range(807,817))
    covered = bank()
    assert len(covered) == 19368
    for j in range(101000):
        assert formula(j) == (j in covered), j
        if j not in covered:
            assert not any_list(*observed(j)), j
    print("All 101000 cells checked. Exactly", len(covered), "admit a conflict.")


def sample():
    from gmpy2 import mpz, isqrt
    start, length = 10**6, 10**6
    # Two guard columns on each side, plus two more digits for visibility.
    scale = mpz(10)**(start+length+4)
    square = 2*(101*scale)**2
    root = isqrt(square)
    assert root**2 <= square < (root+1)**2
    digits = root.digits()
    pos = len(digits)-(length+4)
    j = int(mpz(digits[:pos], 10) % 101000)
    cells = []
    for d in digits[pos:]:
        j = (10*j+int(d)) % 101000
        cells.append(j)
    assert len(cells) == length+4
    conflicts = bytearray(map(formula, cells))
    visible = bytearray(70770 <= j < 80780 for j in cells)
    for i in range(2, length+2):
        assert not visible[i] or any(conflicts[i-2:i+1])
        assert not conflicts[i] or any(visible[i:i+3])
    middle = cells[2:length+2]
    count = sum(j//10100 == 7 for j in middle)
    seen = sum(visible[2:length+2])
    windows = sum(conflicts[2:length])
    packed = 0
    i = 2
    while i < length:
        packed += conflicts[i]
        i += 3 if conflicts[i] else 1
    print("Sevens, visible, invisible, interior windows, disjoint",
          count, seen, count-seen, windows, packed)
    assert (count, seen, windows, packed) == (99970, 99086, 191938, 89918)
    # Independently bracket each visible-tail test by the next 18 actual digits.
    digits = isqrt(2 * mpz(10)**(2*(start+length+18))).digits()[1+start:]
    assert digits[:length].count('7') == count
    for i, digit in enumerate(digits[:length]):
        if digit == '7':
            lo = int(digits[i+1:i+19]) * 10100
            lower, upper = 70*10**18, 10080*10**18
            if visible[i+2]:
                assert lower <= lo and lo+10100 <= upper
            else:
                assert lo+10100 <= lower or lo >= upper


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--sample', action='store_true')
    args = parser.parse_args()
    verify()
    if args.sample:
        sample()
