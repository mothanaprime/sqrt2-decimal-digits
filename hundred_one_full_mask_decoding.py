"""Count the exact observation cells when row 0 is hidden among 101 shifts."""
from collections import Counter
from fractions import Fraction


def direct_signature(tick, size, n):
    signature = 0
    for r in range(1, 101):
        y = (tick + r * (size // 101)) % size
        for t in range(n):
            digit, y = divmod(10 * y, size)
            if digit == 7:
                signature |= 1 << (100 * t + r - 1)
    return signature


def mask7(word, n):
    return tuple(ch == '7' for ch in str(word % (10**n)).zfill(n))


def verify(n):
    scale = 10**n
    size = 101 * scale
    edges = []
    for t in range(n):
        for e in (7, 8):
            for r in range(1, 101):
                bit = 100*t+r-1
                for h in range(10**t):
                    tick = (101*(10*h+e)*10**(n-t-1) - r*scale) % size
                    edges.append((tick, bit, e))
    edges.sort()
    assert edges[0][0] > 0
    signature = direct_signature(0, size, n)
    seen = set()
    widths = Counter()
    mass = risk = ambiguous = 0
    for i, (left, bit, e) in enumerate(edges):
        right = edges[i+1][0] if i+1 < len(edges) else edges[0][0]+size
        assert left % 101 and 0 < right-left < 101
        assert (signature >> bit) & 1 == (e == 8)
        signature ^= 1 << bit
        if n <= 2:
            assert signature == direct_signature(left, size, n)
        seen.add(signature)
        boundary = 101 * (left//101+1)
        if boundary < right:
            p = boundary//101
            earlier, later = mask7(p-1,n), mask7(p,n)
            if earlier != later:
                assert sum(a != b for a,b in zip(earlier,later)) == 1
                ambiguous += 1
                widths[right-left] += 1
                mass += right-left
                risk += min(boundary-left, right-boundary)

    m = scale//10
    a = 2*(m-1)//9
    expected = Counter({10:2*(m-a)})
    if a:
        expected.update({9:a,8:a,3:a})
    assert seen and len(seen) == len(edges) == 200*(scale-1)//9
    assert widths == expected
    assert Fraction(ambiguous, len(edges)) == Fraction(1,100)
    assert Fraction(mass, size) == Fraction(2,101)
    assert risk == 2*m+2*a
    return len(edges), ambiguous, mass, risk


def check_lookahead():
    for n in range(1,9):
        for b in (Fraction(7,10), Fraction(8,10)):
            gaps = []
            for t in range(n):
                for r in range(1,101):
                    for e in (7,8):
                        y = 10**t * (b + Fraction(r,101)) - Fraction(e,10)
                        z = y.numerator // y.denominator
                        gaps.extend((z + k - y)/10**t for k in (0,1))
            actual = -max(g for g in gaps if g<0), min(g for g in gaps if g>0)
            if n > 1:
                expect = Fraction(2,101*10**n), Fraction(7,101*10**n)
            else:
                expect = Fraction(9,1010), Fraction(1,1010)
                if b == Fraction(8,10):
                    expect = expect[::-1]
            assert actual == expect


def check_thirteen_rows():
    shifts = [1,9,16,24,32,40,47,55,63,71,78,86,94]
    for j in range(4):
        current = sorted(10**j*r%101 for r in shifts)
        gaps = sorted((a-b)%101 for a,b in zip(current,current[-1:]+current[:-1]))
        assert gaps == ([7]*12+[17] if j%2 else [7]*3+[8]*10)
        cuts = sorted((101*e-10*r)%1010 for r in current for e in (7,8))
        assert max((a-b)%1010 for a,b in zip(cuts,cuts[-1:]+cuts[:-1])) == (70 if j%2 else 59)


def exclude_twelve_rows():
    """Both R and 10R need gaps <=10 with at most one exception <=20."""
    rotated = [1 << (10*r % 101) for r in range(101)]
    prefix = [(1 << (j+1))-1 for j in range(102)]
    suffix = [0]*101
    for r in range(99, -1, -1):
        suffix[r] = suffix[r+1] | rotated[r+1]
    nodes = 0

    def can_complete(required, last):
        # In the rotated order, jump to an available point without skipping
        # any required point.  The endpoint 101 is a required copy of 0.
        available = required | suffix[last]

        def jump(x, length):
            remaining = required & ~prefix[x]
            stop = (remaining & -remaining).bit_length()-1 if remaining else 101
            limit = min(x+length, stop)
            return (available & prefix[limit]).bit_length()-1

        ordinary = relaxed = 0
        for _ in range(12):
            relaxed = max(jump(relaxed, 10), jump(ordinary, 20))
            ordinary = jump(ordinary, 10)
        return relaxed == 101

    def visit(required, last, size, gap_limit):
        nonlocal nodes
        nodes += 1
        if not can_complete(required, last):
            return False
        if size == 12:
            return 101-last <= gap_limit
        first = max(last+1, 101-(12-size)*gap_limit)
        for r in range(first, min(last+gap_limit, 100)+1):
            if visit(required | rotated[r], r, size+1, gap_limit):
                return True
        return False

    for largest in range(9, 21):
        required = 1 | (1 << 101) | rotated[largest]
        assert not visit(required, largest, 2, min(largest, 10))
    return nodes


if __name__ == '__main__':
    for n in range(1,5):
        print(n, *verify(n))
    check_lookahead()
    check_thirteen_rows()
    print("twelve-row search nodes", exclude_twelve_rows())
