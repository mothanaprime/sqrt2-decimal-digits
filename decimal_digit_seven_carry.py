"""Verify the square-carry inequality and the three individual digit weights."""

from fractions import Fraction


WEIGHT = (0, Fraction(37, 7), 8, Fraction(15, 2), 4, 5, 6, 7, 8, 9)
POTENTIAL = (0, -48, -48, -60, -18, -24, -18)


def potential(half_carry):
    return POTENTIAL[half_carry] if half_carry < len(POTENTIAL) else 0


def product_costs(limit):
    # A sum of p unit products is always available.
    costs = [p * (WEIGHT[1] ** 2 - 1) for p in range(limit + 1)]
    pairs = [(a, b) for a in range(1, 10) for b in range(a, 10)]
    for p in range(1, limit + 1):
        costs[p] = min(
            costs[p - a * b] + WEIGHT[a] * WEIGHT[b] - a * b
            for a, b in pairs if a * b <= p
        )
    return costs


def check_cycle(states, products, digit=None):
    # Each list gives the unordered positive digit pairs for one edge.
    assert len(products) == len(states)
    extra = 0
    for s, t, pairs in zip(states, states[1:] + states[:1], products):
        assert sum(a * b for a, b in pairs) == 10 * s - t
        for a, b in pairs:
            assert a >= 4 or a == digit
            assert b >= 4 or b == digit
            extra += 2 * (WEIGHT[a] * WEIGHT[b] - a * b)
    assert 18 * sum(states) + extra == 66 * len(states)


def main():
    costs = product_costs(59)
    for s in range(1, 7):
        for t in range(1, 10 * s + 1):
            assert 18 * s + 2 * costs[10 * s - t] + potential(t) - potential(s) >= 66
    assert 18 * 7 + min(POTENTIAL) == 66  # Covers every s >= 7.
    check_cycle([2, 4, 5], [[(4, 4)], [(5, 7)], [(6, 8)]])
    check_cycle([1, 3, 2, 4, 5], [[(1, 7)], [(4, 7)], [(4, 4)], [(5, 7)], [(7, 7)]], 1)
    check_cycle([1, 2, 4, 5], [[(2, 4)], [(4, 4)], [(5, 7)], [(7, 7)]], 2)
    check_cycle([2, 4, 3], [[(4, 4)], [(3, 4), (5, 5)], [(4, 7)]], 3)
    print("Verified 210 low-state transitions, all higher states, and four equality cycles.")


if __name__ == "__main__":
    main()
