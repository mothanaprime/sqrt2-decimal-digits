"""Exact report automata, characteristic polynomials and Perron bounds."""
from collections import defaultdict
from fractions import Fraction
from math import factorial, isqrt

LABELS = (2, 30, 39, 48, 58, 63, 71, 100)


def legal_cells():
    # All retained cells can be followed to 0, then continued by zeroes.
    alive = {0}
    while True:
        larger = alive | {c // 10 for c in range(1010)
                          if c % 101 in alive and not 707 <= c < 808}
        if larger == alive:
            break
        alive = larger
    assert alive == set(range(101)) - set(range(71, 80))
    return alive


def automaton(mode):
    allowed = legal_cells() if mode == "avoid" else set(range(101))
    table = {}
    for h in range(4):
        for u in allowed:
            targets = defaultdict(int)
            for c in range(10*u, 10*u+10):
                bit = int(707 <= c < 808)
                if c % 101 not in allowed or (mode == "avoid" and bit):
                    continue
                mask = sum(1 << i for i, r in enumerate(LABELS)
                           if 707 <= (c + 10**(h+1)*r) % 1010 < 808)
                targets[mask, bit if mode == "paired" else 0] |= 1 << (c % 101)
            table[h, u] = targets
    full = sum(1 << u for u in allowed)
    states = [(0, full)]
    index = {states[0]: 0}
    edges = []
    for phase, possible in states:
        merged = defaultdict(int)
        while possible:
            low = possible & -possible
            for letter, dest in table[phase, low.bit_length()-1].items():
                merged[letter] |= dest
            possible -= low
        row = []
        for (_, bit), dest in merged.items():
            state = ((phase+1) % 4, dest)
            if state not in index:
                index[state] = len(states)
                states.append(state)
            row.append((index[state], bit))
        edges.append(row)
    assert all((h, full) in index for h in range(4))
    # Forward reachability is built into the enumeration. Check return paths.
    returning = {0}
    while True:
        larger = returning | {i for i, row in enumerate(edges)
                              if any(j in returning for j, _ in row)}
        if larger == returning:
            break
        returning = larger
    assert len(returning) == len(states)
    print(mode, [sum(h == phase for h, _ in states) for phase in range(4)],
          "edges", sum(map(len, edges)))
    return [i for i, (h, _) in enumerate(states) if h == 0], edges


def power(edges, vector, steps, t=Fraction(1)):
    for _ in range(steps):
        vector = [sum(vector[j] * (t.numerator if bit else t.denominator)
                      for j, bit in row) for row in edges]
    return vector


def charpoly(phase_zero, edges):
    n = len(phase_zero)
    traces = [0] * (n+1)
    for i in phase_zero:
        v = [int(i == j) for j in range(len(edges))]
        for k in range(1, n+1):
            v = power(edges, v, 4)
            traces[k] += v[i]
    coeff = [1]
    for k in range(1, n+1):
        total = -sum(coeff[k-j] * traces[j] for j in range(1, k+1))
        assert total % k == 0
        coeff.append(total // k)
    print("characteristic coefficients", coeff)


def radius(edges, t=Fraction(1)):
    # Compute with t.denominator times the actual weighted matrix.
    v = power(edges, [1] * len(edges), 64, t)
    w = power(edges, v, 4, t)
    ratios = [Fraction(b, a*t.denominator**4) for a, b in zip(v, w)]
    scale = 10**25

    def floor_root(x):
        return isqrt(isqrt(x.numerator * scale**4 // x.denominator))

    lower, upper = floor_root(min(ratios)), floor_root(max(ratios)) + 1
    assert upper - lower <= 2
    print("t =", t, "radius bracket numerators over 10^25:", lower, upper)
    return Fraction(lower, scale), Fraction(upper, scale)


def main():
    for mode in ("avoid", "all"):
        phase_zero, edges = automaton(mode)
        charpoly(phase_zero, edges)
        lo, hi = radius(edges)
        if mode == "all":
            whole = (lo, hi)
    _, paired = automaton("paired")
    lo, hi = radius(paired)
    assert (lo, hi) == whole
    _, tilted = radius(paired, Fraction(7, 10))
    exp_lower = sum(Fraction(2**i, factorial(i)) for i in range(31))
    assert (exp_lower / tilted)**500 > Fraction(10, 7)**47

    # Convex secants and (x-1)/x <= log x <= x-1 for positive x.
    eps = Fraction(1, 10**10)
    _, before = radius(paired, 1 - eps)
    _, after = radius(paired, 1 + eps)
    low_slope = (1 - before/lo) / (eps/(1-eps))
    high_slope = (after/lo - 1) / (eps/(1+eps))
    print("maximum entropy frequency bracket over 10^10:",
          low_slope * 10**10 // 1, high_slope * 10**10 // 1 + 1)


if __name__ == "__main__":
    main()
