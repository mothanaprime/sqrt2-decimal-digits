"""Check the dyadic detector tiles by direct signed adjacent addition."""
from itertools import product
from math import gcd


QUARTETS = ("0002", "0021", "0090", "0324", "2806",
            "5544", "1637", "1738", "0021", "0020")
CYCLES = {
    5: [(640, 759, 550, 741, 519), (424, 816, 399, 623, 818),
        (707, 343, 234, 6, 792), (494, 787, 578, 145, 601),
        (364, 874, 334, 214, 34)],
    7: [(738, 848, 731, 425, 291, 160, 497), (821, 511, 868, 101, 835, 134, 211),
        (699, 590, 309, 125, 602, 63, 401), (333, 98, 561, 895, 276, 833, 143),
        (680, 124, 314, 454, 796, 981, 322)],
}
ODD_TILES = (("20", 4), ("20", 4), ("01", 3), ("23", 3), ("45", 4),
             ("54", 4), ("76", 3), ("98", 3), ("79", 4), ("97", 3))
TEN_COLUMNS = ("0802765191", "4621857000")


def check_rows(digit, words):
    width = len(words[0])
    assert all(len(word) == width for word in words)
    alphabet = tuple(d for d in "0123456789" if d != str(digit))
    legal = {int("".join(ds)) for ds in product(alphabet, repeat=width)}
    modulus = 10 ** width
    states = legal
    for row in range(9):
        target = int(words[row % len(words)])
        states = legal.intersection(
            (target - x - carry) % modulus for x in states for carry in (0, 1)
        )
    assert not states, (digit, first, second)


def pair(digit, stride, binary=False):
    if stride % 4 == 2:
        if binary:
            return "9889", "8998"
        tile = QUARTETS[digit] * 2
        return tile[:3], tile[2:5]
    if binary:
        return "989", "898"
    tile, width = ODD_TILES[digit]
    return (tile * 3)[:width], (tile * 3)[1:width + 1]


def cycle_words(digit, order):
    cycle = CYCLES[order][min(digit, 9 - digit)]
    return tuple(str(value if digit < 5 else 999 - value).zfill(3) for value in cycle)


def check_overlap(period, stride, words):
    requirements = {}
    for i in range(9):
        for j, symbol in enumerate(words[i % len(words)]):
            pos = (i * stride + j) % period
            assert requirements.setdefault(pos, symbol) == symbol
    assert len(requirements) <= 36
    assert any((8 * stride + len(words[0]) + t) % period not in requirements
               for t in range(37))


def valuation(n):
    return (n & -n).bit_length() - 1


def check_tracks(unit):
    track = valuation(unit) % 4
    for row in range(9):
        block = row * unit
        odd = bool(block) and valuation(block) % 4 == track
        assert TEN_COLUMNS[int(odd)] == TEN_COLUMNS[row % 2]


def six_block_lift(d, numerator, forbidden):
    """Construct an exact lift when theta has three A-adic places of period."""
    base = 10 ** d
    denominator = base ** 3 - 1
    signs = (1, -1) * 3
    phases = [0]
    for i in range(5):
        phases.append((base ** i * numerator - phases[-1]) % denominator)

    def initial(n):
        return tuple((base * c * (base + 1) +
                      sig * (base * numerator - n * denominator)) //
                     (denominator * (base + 1)) for sig, c in zip(signs, phases))

    left = initial(0)
    right = initial(base - 1)
    cuts = {0}
    for i in range(6):
        if left[i] != right[i]:
            lo, hi = 0, base - 1
            while hi - lo > 1:
                middle = (lo + hi) // 2
                if initial(middle)[i] == left[i]:
                    lo = middle
                else:
                    hi = middle
            cuts.add(hi)

    def extensions(state, length):
        choices = {state: 0}
        for pos in range(length):
            new = {}
            for previous, low in choices.items():
                for a in range(10):
                    sums = tuple(z + s * a for z, s in zip(previous, signs))
                    if all(value % 10 != forbidden for value in sums):
                        nxt = tuple(value // 10 for value in sums)
                        new.setdefault(nxt, low + 10 ** pos * a)
            choices = new
        return choices

    # Map each literal initial state to its separately chosen low digits.
    start = [initial(cut) for cut in sorted(cuts)]
    groups = [(state, {state: 0}) for state in start]
    for round_index in range(3):
        merged = []
        for left_index in range(0, len(groups), 2):
            pair = groups[left_index:left_index + 2]
            reachable = [extensions(state, 6) for state, _ in pair]
            endpoint = next(state for state in reachable[0]
                            if all(state in image for image in reachable))
            words = {}
            for (_, group), image in zip(pair, reachable):
                for start_state, lower in group.items():
                    words[start_state] = lower + image[endpoint] * 10 ** (6 * round_index)
            merged.append((endpoint, words))
        groups = merged

    [(common, low)] = groups
    # Need only seven different high words; their endpoint states may coincide.
    higher = [(common, 0)]
    for pos in range(d - 18):
        candidates = []
        for state, word in higher:
            for a in range(10):
                sums = tuple(z + sig * a for z, sig in zip(state, signs))
                if all(value % 10 != forbidden for value in sums):
                    candidates.append((tuple(value // 10 for value in sums),
                                       word + a * 10 ** pos))
        higher = candidates[:7]
    for _, high in higher:
        top = high * 10 ** 18
        start_state = initial(top)
        if start_state != initial(top + 10 ** 18 - 1):
            continue
        n = top + low[start_state]
        modulus = (base + 1) * denominator
        rem = numerator + n * denominator
        origin = rem
        for _ in range(6):
            block, rem = divmod(rem * base, modulus)
            assert str(forbidden) not in str(block).zfill(d)
        assert origin == rem
        return n
    raise AssertionError("all seven intervals crossed a discontinuity")


def main():
    for digit in range(10):
        for stride in (1, 2):
            check_rows(digit, pair(digit, stride))
    for stride in (1, 2):
        check_rows(7, pair(7, stride, True))
    for order in CYCLES:
        for digit in range(10):
            check_rows(digit, cycle_words(digit, order))
    # Includes both the short odd-order and the large-order cases.
    count = 0
    for period in range(44, 1025, 4):
        for stride in range(1, period):
            order = period // gcd(period, stride)
            if order == 3:
                continue
            for digit in range(10):
                words = cycle_words(digit, order) if order in CYCLES else pair(digit, stride)
                check_overlap(period, stride, words)
            count += 1
    for unit in range(1, 65537):
        check_tracks(unit)
    examples = 0
    for d in (20, 21, 32, 64):
        modulus = 10 ** (3 * d) - 1
        for a in (0, 1, modulus - 1, modulus // 17, modulus // 31 + 1):
            for digit in range(10):
                six_block_lift(d, a, digit)
                examples += 1
    print(f"{examples} exact six-block lifts; 42 empty recursions; {count} period-lag pairs for all ten digits; "
          "65536 valuation tracks")


if __name__ == "__main__":
    main()
