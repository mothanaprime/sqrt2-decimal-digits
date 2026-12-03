"""Exact counts for synchronizing one- and two-column inputs in eight block sums."""

import argparse
from collections import Counter
from functools import lru_cache, reduce
from itertools import product
from math import prod
from operator import and_
from random import Random


DIGITS = tuple(x for x in range(10) if x != 7)


def count_one_column():
    full = sum(1 << digit for digit in DIGITS)
    reflection = [
        [sum(1 << (total-x) for x in DIGITS
             if mask & (1 << x) and total-x in DIGITS)
         for mask in range(1024)]
        for total in range(20)
    ]

    @lru_cache(None)
    def advance(family, total):
        if not 1 <= total <= 18:
            return ()
        images = {reflection[r][mask] for mask in family for r in (total, total-1)}
        if 0 in images:
            return ()
        result = []
        for mask in sorted(images, key=lambda x: (bin(x).count("1"), x)):
            if not any(mask & small == small for small in result):
                result.append(mask)
        return tuple(result)

    @lru_cache(None)
    def next_column_row(state, digit):
        possible = {advance(family, total) for family in state
                    for total in (digit, digit+10)}
        possible.discard(())
        return tuple(sorted(possible))

    initial = ((full,),)
    distribution = {initial: 1}
    expected = [10, 100, 1000, 9948, 80442, 454506, 1952009, 6592783]
    for rows, target in enumerate(expected, 1):
        after = Counter()
        for state, count in distribution.items():
            for digit in range(10):
                child = next_column_row(state, digit)
                if child:
                    after[child] += count
        distribution = after
        assert sum(after.values()) == target
        print("rows", rows, "synchronizing columns", target, "states", len(after))

    # Independent check: for each of 256 incoming carry vectors, choose the
    # first digit, propagate actual decimal sums, then intersect high masks.
    rng = Random(42177)
    samples = [tuple([d]*8) for d in range(10)]
    samples.extend(tuple(rng.randrange(10) for _ in range(8)) for _ in range(120))
    for word in samples:
        state = initial
        for digit in word:
            state = next_column_row(state, digit)
        common = set(range(256))
        for low in range(256):
            winners = set()
            for first in DIGITS:
                x, high = first, 0
                for i, digit in enumerate(word):
                    x = digit-x-(low >> i & 1)
                    if x < 0:
                        x += 10
                        high |= 1 << i
                    if x == 7:
                        break
                else:
                    winners.add(high)
            common &= winners
            if not common:
                break
        assert bool(common) == bool(state)

    periodic_counts = []
    for rank in range(1,8):
        repeated = 8-rank
        count = 0
        if repeated >= rank:
            for word in product(range(10), repeat=rank):
                state = initial
                for i in range(8):
                    state = next_column_row(state, word[i % rank])
                count += bool(state)
        else:
            for prefix in product(range(10), repeat=repeated):
                state = initial
                for digit in prefix:
                    state = next_column_row(state, digit)
                current = {state: 1}
                for _ in range(rank-repeated):
                    following = Counter()
                    for state, n in current.items():
                        for digit in range(10):
                            nxt = next_column_row(state, digit)
                            if nxt:
                                following[nxt] += n
                    current = following
                for state, n in current.items():
                    for digit in prefix:
                        state = next_column_row(state, digit)
                    if state:
                        count += n
        periodic_counts.append(count)
    assert periodic_counts == [6,8,219,694,6683,76653,730047]
    print("shorter cyclic columns, synchronizing counts", periodic_counts)


def count_two_column_certificates():
    tens_ok = {x for x in range(100) if x//10 != 7}
    masks = []
    for j in range(5):
        lo = -((j+1)//2) - (9 if j % 2 else 0)
        hi = j//2 + (0 if j % 2 else 9)
        good = {x for x in range(100) if all(x+t in tens_ok for t in range(lo, hi+1))}
        assert len(good) == 72-2*j
        masks.append([sum(1 << v for v in range(100)
                          if (v+(-1)**j*a) % 100 in good) for a in range(100)])

    full = (1 << 100)-1
    weights = {(full,)*4: 1}
    for anchor in range(100):
        if masks[0][anchor] & 1 == 0:
            continue
        following = dict(weights)
        for state, w in weights.items():
            new = tuple(m & g[anchor] for m,g in zip(state, masks[1:]))
            if 0 in new:
                continue
            following[new] = following.get(new, 0)-w
            if following[new] == 0:
                del following[new]
        weights = following
    # There are two independent rows at each distance 1,2,3,4 from the anchor.
    none = sum(w*prod(bin(m).count("1") for m in state)**2
               for state,w in weights.items())
    assert len(weights) == 387856
    assert 100**8-none == 5621586530561268
    print("two-column targets with a common high carry certified", 100**8-none)


@lru_cache(None)
def column_matrix(word):
    """Output carry masks for each entering mask of one eight-digit column."""
    rows = []
    for low in range(256):
        reachable = 0
        for first in DIGITS:
            x, high = first, 0
            for i,e in enumerate(word):
                value = e-x-(low >> i & 1)
                x = value % 10
                if x == 7:
                    break
                if value < 0:
                    high |= 1 << i
            else:
                reachable |= 1 << high
        rows.append(reachable)
    return rows


def alternating_column(a,b):
    return column_matrix((a,b)*4)


def compose(lower, upper):
    result = []
    for options in lower:
        reached = 0
        while options:
            lowest = options & -options
            reached |= upper[lowest.bit_length()-1]
            options -= lowest
        result.append(reached)
    return result


def check_period_two_targets():
    short_exceptions = []
    for odd in (True,False):
        lengths = Counter()
        for a in range(10):
            for b in range(10):
                if odd:
                    first, second = alternating_column(a,b), alternating_column(b,a)
                else:
                    first, second = alternating_column(b,b), alternating_column(a,a)
                transfer = first
                for d in range(1,14):
                    if bool(d % 2) == odd and not any(
                            transfer[out >> 1] & (1 << out) for out in range(256)):
                        short_exceptions.append((d,a,b))
                    if reduce(and_, transfer):
                        lengths[d] += 1
                        break
                    transfer = compose(transfer, second if d % 2 else first)
                else:
                    raise AssertionError((odd,a,b))
        assert lengths == (Counter({1:8,2:64,3:26,13:2}) if odd else Counter({1:60,2:40}))
        print("odd" if odd else "even", "period-two shortest reset lengths", sorted(lengths.items()))
    assert sorted(short_exceptions) == [(1,7,1),(1,7,2),(1,7,9)]
    for b, witness in [(1,1561065192), (2,5206611565), (9,9816345265)]:
        assert "7" not in str(witness)
        assert 11*witness//100 % 10**8 == int(f"7{b}"*4)


def check_longer_period(period):
    failures_zero, failures_both = [], []
    for residue in range(period):
        lengths = Counter()
        for word in product(range(10), repeat=period):
            columns = [column_matrix(tuple(word[(i*residue + residue-1-j) % period]
                                               for i in range(8))) for j in range(period)]
            transfer = columns[0]
            for d in range(1,14):
                if d % period == residue and not any(
                        transfer[h >> 1] & (1 << h) for h in range(256)):
                    failures_zero.append((word,d))
                    if not any(transfer[128 | (h >> 1)] & (1 << h) for h in range(256)):
                        failures_both.append((word,d))
                if reduce(and_,transfer):
                    lengths[d] += 1
                    break
                transfer = compose(transfer, columns[d % period])
            else:
                raise AssertionError((word,residue))
        print("period", period, "residue", residue, "reset lengths", sorted(lengths.items()))
    if period == 3:
        assert not failures_zero
    elif period == 4:
        assert len(failures_zero) == 16
        assert [(w,d) for w,d in failures_zero if d != 1] == [((7,1,2,6),2)]
        assert failures_both == [((6,7,3,7),1), ((7,6,1,7),1)]
        extra = "3535908046250169569999"
        assert "7" not in extra
        assert 101*int(extra)//10**(len(extra)-16) % 10**16 == int("7126"*4)
        for target, endpoint in [(67376737,15216067), (76177617,16016147)]:
            assert all("7" in f"{(r*10**8+target)//11:08d}" for r in range(11))
            assert 11*endpoint == 10**8+target and "7" not in str(endpoint-1)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--period-four", action="store_true",
                        help="also enumerate the 10000 four-digit periodic targets")
    args = parser.parse_args()
    count_one_column()
    count_two_column_certificates()
    check_period_two_targets()
    check_longer_period(3)
    if args.period_four:
        check_longer_period(4)
