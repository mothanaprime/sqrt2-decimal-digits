"""Check finite word-mask distances and the suffix formula with integer rotations."""


def population(number):
    return bin(number).count("1")


def position_classes(word, width):
    classes = {}
    for value in range(10**width):
        digits = str(value).zfill(width)
        positions = tuple(
            start for start in range(width - len(word) + 1)
            if digits.startswith(word, start)
        )
        classes[positions] = classes.get(positions, 0) | (1 << value)
    return list(classes.values())


def minimum_changes(classes, width, after):
    size = 10**width
    best = size
    for d in range(1, 10 ** (width - after) // 2 + 1):
        if d % 10 == 0:
            continue
        shift = d * 10**after
        same = sum(
            population(bits & ((bits >> shift) | (bits << (size - shift))))
            for bits in classes
        )
        best = min(best, size - same)
    return best


def suffix_bound(word, q):
    size = 10 ** len(word)
    edges = {int(word), (int(word) + 1) % size}
    survivors = edges.copy()
    scale = 1
    result = 0
    while size * scale <= q and survivors:
        result += len(survivors) * (q // (size * scale))
        scale *= 10
        survivors = {e for e in survivors if e * scale % size not in edges}
    return result


def check_small_words():
    count = 0
    for length in range(1, 4):
        for value in range(10**length):
            word = str(value).zfill(length)
            classes = position_classes(word, 3)
            assert minimum_changes(classes, 3, 0) == suffix_bound(word, 1000), word
            count += 1
    print("Checked the three-digit suffix formula for", count, "words.")


def check_table():
    expected = {
        "70": (222, 420),
        "90": (222, 408),
        "00": (210, 389),
        "10": (211, 400),
        "07": (222, 418),
        "77": (222, 400),
    }
    print("word   last   penultimate")
    for word, row in expected.items():
        classes = position_classes(word, 4)
        last = minimum_changes(classes, 4, 0)
        penultimate = minimum_changes(classes, 4, 1)
        assert last == suffix_bound(word, 10001)
        assert (last, penultimate) == row
        print(word, last, penultimate)


if __name__ == "__main__":
    check_table()
    check_small_words()
