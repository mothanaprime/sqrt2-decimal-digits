"""Check the sharp six-digit branching length for any nine translates mod 101."""

from fractions import Fraction


DENOMINATOR = 8181
BRANCHES = 101
DIGITS = (0, 1, 2, 3, 4, 5, 6, 8, 9)


def row_words(length, u, offset):
    scale = 10**length
    return [
        ((scale * (u + 81 * k) + offset) // DENOMINATOR) % scale
        for k in range(BRANCHES)
    ]


def possible_offsets(length, u):
    low, high = -3838, 4343
    cuts = {low}
    for k in range(BRANCHES):
        residue = (-10**length * (u + 81 * k)) % DENOMINATOR
        for offset in (residue - DENOMINATOR, residue):
            if low <= offset <= high:
                cuts.add(offset)
    return sorted(cuts)


def can_permute_every_column(words, length):
    # Choose one row for each first digit. No subsequent column may use a digit twice.
    groups = {digit: [] for digit in DIGITS}
    for value in words:
        digits = [int(ch) for ch in str(value).zfill(length)]
        if 7 not in digits:
            mask = sum(1 << (10 * i + digit) for i, digit in enumerate(digits[1:]))
            groups[digits[0]].append(mask)
    options = sorted(groups.values(), key=len)

    def search(index, used):
        if index == len(options):
            return True
        return any(not (used & mask) and search(index + 1, used | mask)
                   for mask in options[index])

    return search(0, 0)


def check_five_digits():
    labels = (81, 93, 3, 25, 12, 36, 47, 59, 70)
    scale = 10**5
    x = Fraction(2 * 4 * scale - 1339, 2 * DENOMINATOR * scale)
    tail = (scale * x) % 1
    addends = [int(tail + Fraction(scale * k, BRANCHES)) for k in labels]
    legal = ["7" not in str(w) for w in range(scale)]
    predecessors = [p for p in range(scale)
                    if all(legal[(p + a) % scale] for a in addends)]
    assert predecessors == [int(scale * x)]
    return str(predecessors[0]).zfill(5)


def main():
    counts = []
    for u in range(4, 81, 9):
        cuts = possible_offsets(6, u)
        assert not any(can_permute_every_column(row_words(6, u, c), 6) for c in cuts)
        counts.append(len(cuts))
    print("six-digit configurations per residue:", counts, "total", sum(counts))
    print("five-digit example, unique legal prefix:", check_five_digits())


if __name__ == "__main__":
    main()
