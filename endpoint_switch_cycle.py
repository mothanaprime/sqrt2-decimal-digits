"""Minimum open and closed costs of visiting four endpoint states."""

from heapq import heappop, heappush


def costs_from(start, bits, parity):
    queue = [(0, start, bits[start])]
    seen = set()
    open_cost = None
    while queue:
        cost, x, mask = heappop(queue)
        if (x, mask) in seen:
            continue
        seen.add((x, mask))
        if mask == 15:
            if open_cost is None:
                open_cost = cost
            if x == start:
                return open_cost, cost
        for edge, dest in ((x, (x + 1) % 22), ((x - 1) % 22, (x - 1) % 22)):
            weight = int(parity is None or edge % 2 == parity)
            heappush(queue, (cost + weight, dest, mask | bits.get(dest, 0)))


if __name__ == '__main__':
    print('a: (open, closed) for all steps, even steps, odd steps')
    for a in range(1, 6):
        targets = [x for x in range(22) if x % 11 in (a, 11 - a)]
        bits = {x: 1 << i for i, x in enumerate(targets)}
        results = []
        for parity in (None, 0, 1):
            pairs = [costs_from(x, bits, parity) for x in targets]
            results.append(tuple(map(min, zip(*pairs))))
        length = 11 + min(2 * a, 11 - 2 * a)
        assert results == [(length, 22), (length // 2, 11), (length // 2, 11)]
        print(a, *results)
