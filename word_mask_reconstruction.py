"""Read a decimal prefix using only the 7 marks of the ten nonzero shifts by r/11."""

from collections import defaultdict


def masks_to_arcs(phase):
    """Arc endpoints in units of 1/110, allowing the right endpoint to wrap."""
    cells = defaultdict(list)
    sign = 1 if phase == 0 else -1
    for t in range(110):
        mask = sum(
            1 << (r - 1) for r in range(1, 11)
            if (t + 10 * sign * r) % 110 // 11 == 7
        )
        cells[mask].append(t)
    arcs = {}
    for mask, points in cells.items():
        starts = [t for t in points if (t - 1) % 110 not in points]
        assert len(starts) == 1 and len(points) <= 10
        left = starts[0]
        assert all((t - left) % 110 < len(points) for t in points)
        arcs[mask] = left, left + len(points)
    return arcs


def decode(masks, start=0):
    """Return one or two covering prefixes for a nonempty sequence of genuine reports."""
    arcs = [masks_to_arcs(h) for h in range(2)]
    left, right = arcs[start % 2][masks[0]]
    center = left + right  # denominator 220
    steps = []
    for j, mask in enumerate(masks[1:], start + 1):
        left, right = arcs[j % 2][mask]
        following = left + right
        steps.append((10 * center - following + 110) // 220)
        center = following

    def digits(last):
        carry, digit = divmod(last, 10)
        result = bytearray([48 + digit])
        for delta in reversed(steps):
            carry, digit = divmod(delta + carry, 10)
            result.append(48 + digit)
        result.reverse()
        return bytes(result)

    return [digits(last) for last in range(left // 11, (right - 1) // 11 + 1)]


def sample(start=1_000_000, length=1_000_000):
    from gmpy2 import isqrt, mpz

    scale = mpz(10) ** (start + length)
    value = 2 * (11 * scale) ** 2
    root = isqrt(value)
    assert root**2 <= value < (root + 1)**2
    reports = [0] * length
    for r in range(1, 11):
        row = ((root + r * scale) // 11).digits()[-length:]
        for j, d in enumerate(row):
            if d == "7":
                reports[j] |= 1 << (r - 1)
    candidates = decode(reports, start)
    original = isqrt(2 * scale**2).digits()[-length:].encode()
    assert original in candidates
    assert all(bit or d == ord("7") for bit, d in zip(reports, original))
    ambiguous = sum((a == 55) != (b == 55) for a, b in zip(candidates[0], candidates[-1]))
    assert ambiguous <= 1
    print("all dark", reports.count(0), "original sevens", original.count(b"7"))
    print("covering prefixes", len(candidates), "undecided positions", ambiguous)
    print("candidate seven counts", [word.count(b"7") for word in candidates])


if __name__ == "__main__":
    sample()
