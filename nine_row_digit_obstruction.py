"""Exact row addition with an independently chosen incoming carry in each row."""

from itertools import product


def legal_words(base, forbidden, width):
    words = {0}
    for _ in range(width):
        words = {base * w + a for w in words for a in range(base) if a != forbidden}
    return words


def reachable(targets, width):
    allowed = legal_words(10, 7, width)
    modulus = 10**width
    states = allowed
    sizes = [len(states)]
    for t in targets:
        states = {(t - x - c) % modulus for x in states for c in (0, 1)} & allowed
        sizes.append(len(states))
    return sizes, states


def two_digit_path(base, forbidden, targets):
    """Construct b source words for b-1 targets, each word in [0,b²)."""
    b, a = base, forbidden
    assert 1 <= a <= b - 2 and len(targets) == b - 1
    assert all(0 <= t < b * b for t in targets)
    units = [t % b for t in targets]
    split = next((j for j, u in enumerate(units) if u != a), len(units))
    for upper in (False, True):
        low = [0] * b
        low[split] = b - 1 if upper else 0
        for i in reversed(range(split)):
            low[i] = (b + a if upper else a - 1) - low[i + 1]
        if split < len(units):
            low[split + 1] = units[split]
        for i in range(split + 1, len(units)):
            y = (units[i] - low[i]) % b
            low[i + 1] = (y - 1) % b if y == a else y
        carries = [(u - x - y) % b for u, x, y in zip(units, low, low[1:])]
        assert all(c in (0, 1) for c in carries)
        high_carries = [(x + y + c) // b for x, y, c in zip(low, low[1:], carries)]
        for first in range(b):
            high = [first]
            for t, d in zip(targets, high_carries):
                high.append((t // b - d - high[-1]) % b)
            if a not in high:
                result = [b * v + x for v, x in zip(high, low)]
                assert a not in low
                assert all((x + y + c) % (b * b) == t
                           for x, y, c, t in zip(result, result[1:], carries, targets))
                return result, carries
    raise AssertionError("Both high-digit lists excluded every starting digit")


def two_endpoint_certificate():
    """Retain only unit prefixes having at most one multiply labelled endpoint."""
    allowed = tuple(x for x in range(10) if x != 7)
    work = {(): [{0} if x != 7 else set() for x in range(10)]}
    sizes = []
    for i in range(9):
        following = {}
        for prefix, labels in work.items():
            for t in range(10):
                updated = [set() for _ in range(10)]
                for x in allowed:
                    for c in (0, 1):
                        y = (t - x - c) % 10
                        if y == 7:
                            continue
                        carry = (x + y + c) // 10
                        weight = (9 - i) * (-1)**i * carry
                        updated[y].update((v + weight) % 10 for v in labels[x])
                if sum(len(s) >= 2 for s in updated) < 2:
                    following[prefix + (t,)] = updated
        work = following
        sizes.append(len(work))

    assert sizes == [10, 14, 10, 10, 10, 10, 10, 10, 10]
    assert set(work) == {(7,) * 8 + (t,) for t in range(10)}
    minima = [min(sum(bool(s - {k}) for s in work[(7,) * 8 + (t,)])
                  for k in range(10)) for t in range(10)]
    assert minima == [3, 4, 5, 6, 5, 4, 3, 2, 3, 3]
    print("Unresolved prefixes per layer:", sizes, "terminal lower bounds:", minima)


def main():
    triple = [989, 898] * 4 + [989]
    sizes, final = reachable(triple, 3)
    assert not final and sizes == [729, 585, 472, 372, 277, 202, 134, 74, 34, 0]
    print("Three digits per row:", sizes)
    prefix = (558, 867, 989, 898, 989, 897, 992, 301)
    sizes, states = reachable(prefix, 3)
    legal = legal_words(10, 7, 3)
    last_targets = {(x + y + c) % 1000 for x in states for y in legal for c in (0, 1)}
    assert sizes == [729, 614, 468, 357, 259, 180, 113, 64, 23]
    assert {369, 444} <= last_targets and last_targets.isdisjoint(range(370, 444))
    print("After eight rows:", sizes, "missing consecutive ninth targets: 370..443")
    print("Releasing one digit: a working replacement in hundreds, tens, units order")
    for i, t in enumerate(triple):
        replacements = []
        for place in (100, 10, 1):
            old = t // place % 10
            for new in range(10):
                changed = triple.copy()
                changed[i] += (new - old) * place
                if new != old and reachable(changed, 3)[1]:
                    replacements.append(new)
                    break
        assert replacements == [0, 0, 0]
        print(i + 1, t, *replacements)

    pair = [77, 7, 37, 27, 17, 87, 77, 97, 77]
    sizes, final = reachable(pair, 2)
    assert sizes == [81, 72, 63, 54, 45, 36, 27, 18, 9, 2]
    print("Two digits per row:", sizes, "endpoints", sorted(final))
    print("One path and its incoming carries:", two_digit_path(10, 7, pair))
    two_endpoint_certificate()
    for b in (3, 4):
        for a in range(1, b - 1):
            for targets in product(range(b * b), repeat=b - 1):
                two_digit_path(b, a, targets)
    print("Constructive proof checked on every base-3 and base-4 input.")


if __name__ == "__main__":
    main()
