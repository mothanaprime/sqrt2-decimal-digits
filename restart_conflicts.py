"""Exact finite inputs for the four-seven packing proof; optional real sample."""
import sys
from collections import defaultdict
from three_column_conflicts import bank, M, LIVE


def visible(j):
    return 70770 <= j < 80780


def check():
    hits = bank()
    cells = defaultdict(list)
    for j, mask in enumerate(M[0]):
        cells[mask].append(j)
    assert len(cells) == 200
    for group in cells.values():
        assert any(all((v-u) % 1010 < 10 for v in group) for u in group)
    assert cells[M[0][707]] == list(range(698,708))
    assert cells[M[0][808]] == list(range(807,817))
    # j encodes floor(101000 * current tail). Prepend any preceding digit.
    for j in range(70700,80800):
        if not visible(j):
            assert j//1010 in (70,79) and j//101 % 100 in (0,99)
            assert j//100 in (707,807)
            assert j//1000 in (70,80)
            continue
        for d in range(10):
            prev = d*10100 + j//10
            # With a 7 immediately following, the centred triple alone works.
            assert prev in hits or (j//1010 != 77 and j in hits)
    assert LIVE == set(range(101))-set(range(71,80))
    print('Verified full arcs and short-window coverage.',len(hits))
    return hits


def sample(hits):
    from gmpy2 import isqrt, mpz
    start, n = 10**6, 10**6
    z = 2*(101*mpz(10)**(start+n+10))**2
    p = isqrt(z)
    assert p*p <= z < (p+1)**2
    s = p.digits()
    # At offset i reduce modulo 101000 the integer floor(101 * 10^(start+i+3) x).
    j = 0
    for d in s[:-(n+7)]:
        j = (10*j+int(d)) % 101000
    cells = [j]
    for d in s[-(n+7):-6]:
        j = (10*j+int(d)) % 101000
        cells.append(j)
    digits = [j//10100 for j in cells]
    assert digits[:n].count(7) == 99970
    def hidden(i):
        return digits[i] == 7 and not visible(cells[i])
    ends = [-1]*n
    for i in range(n-2):
        if cells[i] in hits:
            ends[i+2] = i
    def pack():
        last, total = -1, 0
        for j,i in enumerate(ends):
            if i > last:
                last, total = j, total+1
        return total
    print('Short only',pack())
    count = longest = 0
    for i in range(n-1):
        if not hidden(i):
            continue
        e = i+2
        while e<n and digits[e]==digits[i+1]:
            e += 1
        if e>=n:
            continue
        if hidden(e) or (digits[e]!=7 and cells[e+1]//1000 in LIVE):
            ends[e] = max(ends[e],i)
            count += 1
            longest = max(longest,e-i+1)
    print('Long witnesses, longest, combined disjoint',count,longest,pack())


if __name__ == '__main__':
    hits = check()
    if '--sample' in sys.argv:
        sample(hits)
