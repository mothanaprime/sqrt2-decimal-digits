"""Finite decimal carry certificates for the targets {4,7} and {5,7}."""
from itertools import product


def check_obstruction():
    pairs = [(s, t) for s in range(16) for t in range(s + 1, 16) if s & t == s]
    choices = [d for d in range(10) if d not in (4, 7)]
    checked = 0
    for offsets in product(range(10), repeat=4):
        images = [0] * 16
        for state in range(16):
            effective = [a + ((state >> j) & 1) for j, a in enumerate(offsets)]
            for d in choices:
                totals = [d + a for a in effective]
                if all(z % 10 not in (4, 7) for z in totals):
                    left = sum((z // 10) << j for j, z in enumerate(totals))
                    images[state] |= 1 << left
        for s, t in pairs:
            image = images[s] | images[t]
            if image == 0 or image & (image - 1) == 0:
                raise AssertionError((offsets, s, t, image))
            checked += 1
    return checked


def check_five_and_seven():
    """Compute the same period transfer by individual digits and by entire blocks."""
    numerators = (3280, 846, 4393, 6639, 9922)
    blocks = [f"{a:04}" for a in numerators]
    expected_layers = (
        {0, 8, 10, 14, 30, 31},
        {0, 5, 15, 31},
        {0, 26, 31},
        {0, 31},
    )
    states = set(range(32))
    for position, expected in zip(reversed(range(4)), expected_layers):
        column = [int(block[position]) for block in blocks]
        next_states = set()
        for state in states:
            steps = []
            for d in range(10):
                totals = [d + a + ((state >> j) & 1) for j, a in enumerate(column)]
                if all(z % 10 not in (5, 7) for z in totals):
                    left = sum((z // 10) << j for j, z in enumerate(totals))
                    steps.append((d, left))
                    next_states.add(left)
            if state in (0, 31) and steps != ([(0, 0)] if state == 0 else [(9, 31)]):
                raise AssertionError((position, state, steps))
        if next_states != expected:
            raise AssertionError((position, next_states))
        states = next_states

    # Independent transfer with radix 10000 and the actual repeating numerators.
    safe = [all(d not in "57" for d in f"{u:04}") for u in range(10000)]
    legal_blocks = 0
    for state in range(32):
        offsets = [a + ((state >> j) & 1) for j, a in enumerate(numerators)]
        steps = []
        for u in range(10000):
            totals = [u + a for a in offsets]
            if all(safe[z % 10000] for z in totals):
                left = sum((z // 10000) << j for j, z in enumerate(totals))
                if left not in (0, 31):
                    raise AssertionError((state, u, left))
                legal_blocks += 1
                steps.append((u, left))
        if state in (0, 31) and steps != ([(0, 0)] if state == 0 else [(9999, 31)]):
            raise AssertionError((state, steps))
    if legal_blocks != 316:
        raise AssertionError(legal_blocks)
    return legal_blocks


if __name__ == "__main__":
    print(f"Verified {check_obstruction()} carry pairs and digit columns.")
    print(f"Verified {check_five_and_seven()} legal four-digit block transitions.")
