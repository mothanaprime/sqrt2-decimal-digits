"""Exact small cases for translated-seven-automatic-rank.md."""


def seven_mask(value, width):
    return tuple(digit == "7" for digit in str(value).zfill(width))


def minimum_changes(width):
    size = 10**width
    masks = [seven_mask(i, width) for i in range(size)]
    counts = {
        shift: sum(mask != masks[(i + shift) % size] for i, mask in enumerate(masks))
        for shift in range(1, size)
        if shift % 10
    }
    best = min(counts.values())
    assert best == 2 * (size - 1) // 9
    if width > 1:
        assert {d for d, count in counts.items() if count == best} == {1, size - 1}
    return best


def sensitive_rows(width):
    size = 10**width
    return [
        r for r in range(size + 1)
        if seven_mask((size - 1) * r, 2 * width)
        != seven_mask((size - 1) * r + 1, 2 * width)
    ]


def coverage(step, phase, tail):
    labels = [(10**phase * i * step) % 101 for i in range(10)]
    return len({(7 - (10 * r + tail) // 101) % 10 for r in labels})


def check_grid(q):
    width = len(str(q)) - 1
    size = 10**width
    bound = 2 * sum(q // 10**i for i in range(1, width + 1))
    masks = [seven_mask(i, width) for i in range(size)]
    # One bit per label for each observed position.
    for tail in range(q):
        offsets = [(size * r + tail) // q for r in range(q)]
        columns = [
            [sum(1 << r for r, offset in enumerate(offsets)
                 if masks[(word + offset) % size][i]) for i in range(width)]
            for word in range(size)
        ]
        for word, first in enumerate(columns):
            for other in range(word):
                if word % 10 == other % 10:
                    continue
                different = 0
                for a, b in zip(first, columns[other]):
                    different |= a ^ b
                assert bin(different).count("1") >= bound


def check_two_rows():
    for distance in range(1, 6):
        for offset in (0, distance):
            blocks = [(77 + 9 * r) % 99 - offset for r in range(11)]
            assert all(0 <= block < 99 for block in blocks)
            assert [r for r, v in enumerate(blocks) if v // 10 == 7] == [0]
            assert [r for r, v in enumerate(blocks) if v % 10 == 7] == [(-offset) % 11]


if __name__ == "__main__":
    for width in range(1, 4):
        rows = sensitive_rows(width)
        assert len(rows) == minimum_changes(width)
        print("width", width, "changed rows", len(rows))
    minima = {
        step: min(coverage(step, h, g) for h in range(4) for g in range(101))
        for step in range(1, 51)
    }
    good = {step: count for step, count in minima.items() if count >= 9}
    assert good == {9: 9, 11: 9, 45: 9, 46: 9}
    print("ten-row steps and minimum coverage", good)
    check_two_rows()
    for q in (11, 37, 99, 101, 113, 127):
        check_grid(q)
    print("checked all tail cells and input pairs for six grids")
