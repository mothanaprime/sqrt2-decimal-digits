"""Check every interval on which both ternary endpoint states are constant."""

from bisect import bisect_right


def weight(position, modulus):
    phi = 2 * (modulus // 3)
    return pow(10, -(position % phi), modulus)


def model_events(integer_part, levels):
    stages = [(k, 3 ** (2 * 3**k)) for k in range(3, levels + 1)]
    limit = 5 * stages[-1][1]
    background = []
    position, change = 3, 1
    while position < limit:
        background.append((position, change))
        position *= 3
        change = -change

    pulses = []
    counts = []
    for k, start in stages:
        modulus = 3**k
        state = integer_part + sum(
            change * weight(i, modulus)
            for i, change in background + pulses
            if i <= start
        )
        correction = (-pow(2, -1, modulus) - state) % modulus
        assert correction % (modulus // 3) == 0
        count = correction // 9
        counts.append(count)
        for h in range(1, count + 1):
            position = start + h * modulus - 1
            pulses.extend(((position, 1), (position + 1, -1)))
    return sorted(background + pulses), stages, limit, counts


def check_levels(integer_part, levels):
    events, stages, limit, counts = model_events(integer_part, levels)
    indices = [i for i, _ in events]
    # These include every state change, each parent's first child, and both
    # edges of the excluded intervals as well as their inverse images.
    breaks = {0, limit}
    for i in indices:
        breaks.update((i, 3 * i))
    for k, start in stages:
        stop = start + 3 ** (2 * k) + 1
        breaks.update((start, stop, 3 * start, 3 * stop))
    breaks = sorted(i for i in breaks if i <= limit)

    checked = 0
    for v in range(1, levels + 1):
        modulus = 3**v
        states = [integer_part % modulus]
        for i, change in events:
            states.append((states[-1] + change * weight(i, modulus)) % modulus)
        settled = 3 if v <= 2 else 3 * (stages[v-3][1] + 3 ** (2*v) + 1)
        later = [(start, start + 3 ** (2*k) + 1) for k, start in stages if k > v]
        for left, right in zip(breaks, breaks[1:]):
            j = max(settled, left)
            if j >= right or any(a <= j < b or a <= j//3 < b for a, b in later):
                continue
            current = states[bisect_right(indices, j)]
            parent = states[bisect_right(indices, j // 3)]
            assert (current + parent) % modulus == 0, (integer_part, v, j)
            checked += 1
    return counts, checked


if __name__ == "__main__":
    for integer_part in range(4, 81, 9):
        counts, checked = check_levels(integer_part, 7)
        print(f"H={integer_part} pulses={counts} checked_intervals={checked}")
