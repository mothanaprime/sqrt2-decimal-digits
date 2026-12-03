"""Build and read back six-block approximations, using only integer arithmetic."""

from random import Random


def units_choices(rows):
    for size in (1, 2):
        for left in range(11-size):
            units = list(range(left, left+size))
            high = []
            risk = []
            for i, (sign, offsets) in enumerate(rows):
                values = [[sign*s+c for s in units] for c in offsets]
                high.extend((sign, q) for q in sorted({v//10 for row in values for v in row}))
                if any(v % 10 == 7 for row in values for v in row):
                    risk.append(i)
                    if len(offsets) == 1 or any(all(v % 10 == 7 for v in row) for row in values):
                        break
            else:
                if len(high) <= 8 and (not risk if size == 1 else len(risk) == 1):
                    return units, high
    raise AssertionError("uncovered units configuration")


def construct(d, target):
    base = 10**d
    assert d >= 2 and 0 <= target < base**6
    partial = 1
    rows = []
    for i in range(1, 7):
        sign = (-1)**i
        partial += (-base)**i
        constant = base*target*partial//base**i
        rows.append((sign, [constant] if i==1 else [constant, constant-sign]))
    units, high = units_choices(rows)
    lows = [z for z in range(10) if all((sign*z+c)%10 != 7 for sign,c in high)]
    assert len(lows) >= 2
    for v in lows[:2]:
        for place in range(1, d-1):
            power = 10**place
            v = next(v+f*power for f in range(10)
                     if f != 7 and all((sign*(v+f*power)+c)//power%10 != 7 for sign,c in high))
        for s in units:
            t = 10*v+s
            numerator = (base*target+t)*partial % base**7
            if '7' in str(numerator//100):
                continue
            clean = numerator-numerator%100
            assert '7' not in str(clean)
            # Both endpoints of the given target cylinder must lie within the claimed tolerance.
            value = (base+1)*clean % base**7
            for endpoint in (base*target, base*(target+1)):
                delta = (value-endpoint) % base**7
                assert min(delta, base**7-delta) <= 110*base
            return len(units)
    raise AssertionError("no stable correction")


if __name__ == '__main__':
    rng = Random(7017177)
    counts = {1: 0, 2: 0}
    for d in (2, 3, 5, 8, 12):
        base = 10**d
        for target in [0, base**6-1] + [rng.randrange(base**6) for _ in range(1500)]:
            counts[construct(d, target)] += 1
    assert all(counts.values())
    print("Constructed prefixes by single/adjacent choice:", counts)
