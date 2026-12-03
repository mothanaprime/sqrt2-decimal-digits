"""Exact certificates for a 7 of x from observations of nine translates."""

from argparse import ArgumentParser
from collections import Counter, defaultdict


LABELS = (5, 18, 29, 37, 44, 57, 64, 83, 92)
HAS_SEVEN = tuple("7" in str(p) for p in range(10000))


def block_rules(phase):
    residues = [10**phase * k % 101 for k in LABELS]
    cuts = sorted([0, 101] + [101 - r for r in residues])
    yes, no = Counter(), Counter()
    prefixes = defaultdict(set)
    for lo, hi in zip(cuts, cuts[1:]):
        offsets = [99 * r + int(lo + r >= 101) for r in residues]
        # This four-digit guard keeps the next tail in this interval for any continuation.
        assert any(not HAS_SEVEN[p] and 101 * p >= 10000 * lo
                   and 101 * (p + 1) <= 10000 * hi for p in range(10000))
        for p, contains in enumerate(HAS_SEVEN):
            mask = sum(int(HAS_SEVEN[(p + offset) % 10000]) << i
                       for i, offset in enumerate(offsets))
            (yes if contains else no)[mask] += hi - lo
            if contains:
                prefixes[mask].add(p)
    exact = set(yes) - set(no)
    positive = {m for m in yes if not any((v & m) == m for v in no)}
    requirements = {m for m in range(512) if any((m & v) == m for v in positive)
                    and not any((m & v) == m for v in no)}
    minimal = sorted(m for m in requirements if not any(
        smaller != m and (smaller & m) == smaller for smaller in requirements))
    assert sum(no.values()) == 101 * 9**4
    assert sum(no.values()) + sum(yes.values()) == 101 * 10000
    return no, yes, exact, positive, minimal, {m: sorted(prefixes[m]) for m in exact}


def adjacent_rules(phase):
    size = 10100
    offsets = [100 * (10**phase * k % 101) for k in LABELS]
    first = [{t for t in range(size) if ((t + offset) % size) // 1010 == 7}
             for offset in offsets]
    second = [{t for t in range(size) if ((t + offset) % size) // 101 % 10 == 7}
              for offset in offsets]
    source = {t for t in range(size) if t // 1010 == 7}
    pairs = {}
    covered = set()
    for a, left in zip(LABELS, first):
        for b, right in zip(LABELS, second):
            cells = left & right
            assert len(cells) == 101
            if cells <= source:
                pairs[a, b] = sorted({t // 101 for t in cells})
                covered.update(cells)
    return pairs, covered


def blind_tail_cells(phase):
    residues = [10**phase * k % 101 for k in LABELS]
    ambiguous = []
    for tail in range(101):
        masks = [tuple(k for k, r in zip(LABELS, residues)
                       if ((101 * d + tail + 10 * r) % 1010) // 101 == 7)
                 for d in range(10)]
        if any(d != 7 and masks[d] == masks[7] for d in range(10)):
            ambiguous.append(tail)
    return ambiguous


def check_shared_observations():
    for offset in (0, -11, 50, 100):
        rows = {k: str(99 * (k + 2) + offset).zfill(4) for k in (0,) + LABELS}
        hits = {(k, i + 1) for k, row in rows.items()
                for i, digit in enumerate(row) if digit == "7"}
        expected = {(0, 4)} if offset == -11 else ({(5, 2)} if offset in (50, 100) else set())
        assert hits == expected


def sample(rules, adjacent):
    from gmpy2 import isqrt, mpz

    start, stop = 1_000_000, 2_000_000
    length = stop + 4
    scale = mpz(10)**length
    radicand = 2 * (101 * scale)**2
    root = isqrt(radicand)
    assert root**2 <= radicand < (root + 1)**2
    digits = {k: ((root + k * scale) // 101).digits()[-length:] for k in (0,) + LABELS}
    assert root // 101 == isqrt(2 * scale**2)
    for phase in range(4):
        no, yes, exact, positive, _, _ = rules[phase]
        pairs, _ = adjacent[phase]
        totals = Counter()
        earliest = {}
        for j in range(start + phase, stop, 4):
            mask = sum(("7" in digits[k][j:j+4]) << i for i, k in enumerate(LABELS))
            original = digits[0][j:j+4]
            assert mask in (yes if "7" in original else no)
            if "7" in original:
                totals["source block"] += 1
            if original[0] == "7":
                totals["source first"] += 1
                seen_digits = {digits[k][j] for k in LABELS}
                if "7" not in seen_digits and len(seen_digits) < 9:
                    totals["ambiguous even with the tail"] += 1
            for mode, matched in (("exact", mask in exact), ("positive", mask in positive)):
                if matched:
                    assert "7" in original
                    totals[mode] += 1
                    earliest.setdefault(mode, (j, original))
            observed = [(a, b) for a, b in pairs if digits[a][j] == digits[b][j+1] == "7"]
            if observed:
                assert original[0] == "7"
                totals["adjacent"] += 1
                earliest.setdefault("adjacent", (j, original, observed))
        print("sample", phase, dict(totals), earliest)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--sample", action="store_true",
                        help="also check the million actual starting positions (requires gmpy2)")
    args = parser.parse_args()
    check_shared_observations()
    rules = [block_rules(h) for h in range(4)]
    adjacent = [adjacent_rules(h) for h in range(4)]
    for phase, (no, yes, exact, positive, minimal, prefixes) in enumerate(rules):
        print("phase", phase, "allowed", len(no),
              "exact", len(exact), sum(yes[m] for m in exact),
              "positive", len(positive), sum(yes[m] for m in positive))
        print("minimal positive requirements:",
              [tuple(k for i, k in enumerate(LABELS) if m >> i & 1) for m in minimal])
        if phase == 0:
            for m, blocks in sorted(prefixes.items()):
                print("exact hit labels", [k for i, k in enumerate(LABELS) if m >> i & 1],
                      "source blocks", blocks)
        print("adjacent rules and union area / 10100:", adjacent[phase][0], len(adjacent[phase][1]))
        print("ambiguous tail cells out of 101:", len(blind_tail_cells(phase)))
    if args.sample:
        sample(rules, adjacent)


if __name__ == "__main__":
    main()
