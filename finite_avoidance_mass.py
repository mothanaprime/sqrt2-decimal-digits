"""Exact Lebesgue mass of N-digit avoidance for multipliers 1 through 34."""
from fractions import Fraction as Q


def safe_components():
    """Complement in [0,1) of the union of forbidden half-open intervals."""
    forbidden = sorted(
        (Q(10 * j + 7, 10 * ell), Q(10 * j + 8, 10 * ell))
        for ell in range(1, 35) for j in range(ell)
    )
    right = Q(0)
    safe = []
    for a, b in forbidden:
        if a > right:
            safe.append((right, a))
        right = max(right, b)
    if right < 1:
        safe.append((right, Q(1)))
    return safe


def partition(safe, extra=()):
    """Close endpoints under x -> frac(10x). Include full decimal branches."""
    points = {Q(j, 10) for j in range(11)}
    points.update(x for pair in safe for x in pair)
    points.update(extra)
    queue = list(points)
    while queue:
        image = (10 * queue.pop()) % 1
        if image not in points:
            points.add(image)
            queue.append(image)
    return sorted(points)


def transitions(points, safe):
    index = {x: i for i, x in enumerate(points)}
    rows = []
    for a, b in zip(points, points[1:]):
        if any(left <= a < right for left, right in safe):
            branch = int(10 * a)
            rows.append(range(index[10 * a - branch], index[10 * b - branch]))
        else:
            rows.append(range(0))
    return rows


def advance(row, edges):
    """Each row entry counts inverse branches that end in that state."""
    delta = [0] * (len(row) + 1)
    for weight, dest in zip(row, edges):
        if dest:
            delta[dest.start] += weight
            delta[dest.stop] -= weight
    total = 0
    out = []
    for value in delta[:-1]:
        total += value
        out.append(total)
    return out


def direct_lengths(safe, steps):
    """Independent integration by repeatedly intersecting safe with preimages."""
    pieces = [(Q(0), Q(1))]
    masses = [Q(1)]
    for n in range(1, steps + 1):
        preimages = [((j+a)/10, (j+b)/10) for j in range(10) for a, b in pieces]
        pieces = [(max(a, u), min(b, v)) for u, v in safe for a, b in preimages
                  if a < v and u < b]
        masses.append(10**n * sum((b-a for a, b in pieces), Q(0)))
    return masses


def main():
    safe = safe_components()
    points = partition(safe)
    edges = transitions(points, safe)
    widths = [b-a for a, b in zip(points, points[1:])]
    rows = [[1] * len(edges)]
    for _ in range(4):
        rows.append(advance(rows[-1], edges))
    masses = [sum((u*w for u, w in zip(row, widths)), Q(0)) for row in rows]
    assert masses == direct_lengths(safe, 4)
    assert masses[:4] == [Q(1), Q(11156117,16138848), Q(146413,86768), Q(192773,86768)]
    witness = [z-y-x for x, y, z in zip(*rows[2:5])]
    assert advance(witness, edges) == witness
    segments = [(Q(3,11), Q(11,32), -2), (Q(20,33), Q(23,34), 4), (Q(16,17), Q(1), -2)]
    assert witness == [sum(v for lo, hi, v in segments if lo <= x < hi) for x in points[:-1]]
    constant = sum(z*w for z, w in zip(witness, widths))
    assert constant == Q(197,8976)
    assert masses[3]-masses[2]-masses[1] != constant
    print('components, states, safe states, edges:', len(safe), len(edges),
          sum(bool(e) for e in edges), sum(len(e) for e in edges))
    print('v(0)..v(4):', ', '.join(map(str, masses)))
    print('v(N+2)-v(N+1)-v(N) for all N >= 2:', constant)

    # In each safe interval, also resolve whether the first digit of 35*x is 7.
    changes = {Q(10*j+b,350) for j in range(35) for b in (7,8)}
    points = partition(safe, (x for x in changes if any(a < x < b for a,b in safe)))
    edges = transitions(points, safe)
    widths = [b-a for a,b in zip(points,points[1:])]
    marked = [int(350*x) % 10 == 7 for x in points[:-1]]
    for u in range(6):
        def step(row):
            return advance([v*u if mark else v for v,mark in zip(row,marked)], edges)
        rows = [[1] * len(edges)]
        for _ in range(4):
            rows.append(step(rows[-1]))
        witness = [z-y-u*x for x,y,z in zip(*rows[2:5])]
        # Degree <= 5 on each side; the six evaluations prove a polynomial identity.
        assert step(witness) == witness
        b2 = Q(u*(u-1), 2)
        coefficients = [Q(1),
                        Q(94241,139128)+Q(7231,520608)*u,
                        Q(63409,39270)+Q(662477,9110640)*u,
                        Q(23323,13090)+Q(1336119,3036880)*u+b2/85,
                        Q(79,187)-Q(3595,8976)*u-Q(7,680)*b2]
        values = [sum(z*w for z,w in zip(row,widths)) for row in rows[:4]+[witness]]
        assert values == coefficients
    print('weighted states, safe states, edges:', len(edges), sum(bool(e) for e in edges),
          sum(map(len,edges)))
    print('F(N+2,u)-F(N+1,u)-u*F(N,u) for all N >= 2: '
          '79/187 - (3595/8976)u - (7/680)binom(u,2)')


if __name__ == '__main__':
    main()
