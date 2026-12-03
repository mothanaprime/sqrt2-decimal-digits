"""Compare the renewal equation with the digit/carry transition graph."""
from decimal import Decimal, localcontext
from math import isqrt


def renewal_root(length, digit=5):
    with localcontext() as ctx:
        ctx.prec = 65
        a, b = (0, 5) if digit == 5 else (1, 4)
        trace, det = (10, 14) if digit == 5 else (9, 4)
        for _ in range(length - 1):
            a, b = b, trace*b - det*a
        left, right = Decimal(9), Decimal(10)
        for _ in range(185):
            x = (left + right) / 2
            value = ((x**(length-1) * (x-1) * (x-9) - (x-trace)*a - b)
                     if digit in (4, 5) else x**(length-1)*(x-9) - 8**(length-1))
            if value > 0:
                right = x
            else:
                left = x
        return (right + left) / 2


def digit_graph_root(length, reflection_digit=5):
    # An outstanding color restriction can be called A by symmetry.
    edges = []
    for carry in range(2):
        for remaining in range(length):
            row = {}
            for digit in range(10):
                other = (reflection_digit - digit - carry) % 10
                next_carry = (digit + other + carry) // 10
                if digit == other == 7 or (remaining and other == 7):
                    continue
                if 7 in (digit, other):
                    next_remaining = length - 1
                else:
                    next_remaining = max(0, remaining - 1)
                state = next_carry * length + next_remaining
                row[state] = row.get(state, 0) + 1
            edges.append(row)
    v = [1.0] * (2*length)
    for _ in range(900):
        v = [sum(count*v[j] for j, count in row.items()) for row in edges]
        growth = max(v)
        v = [a/growth for a in v]
    return growth


def bracket(length, k, denominator=10**8):
    """Integer endpoints on a rational grid bracketing the unique root."""
    t = length - 1
    a, b = (0, 5) if k == 5 else (1, 4)
    trace, det = (10, 14) if k == 5 else (9, 4)
    for _ in range(t):
        a, b = b, trace*b - det*a
    def polynomial(n):
        if k not in (4, 5):
            return n**t*(n-9*denominator) - 8**t*denominator**(t+1)
        return (n**t*(n-denominator)*(n-9*denominator)
                - ((n-trace*denominator)*a + b*denominator)*denominator**(t+1))
    lo, hi = 9*denominator, 10*denominator
    while hi-lo > 1:
        mid = (lo+hi)//2
        if polynomial(mid) > 0:
            hi = mid
        else:
            lo = mid
    assert polynomial(lo) <= 0 <= polynomial(hi)
    return lo, hi


def verify_optimizers():
    for length in range(1, 15):
        target = 4 if length < 13 else 0
        bounds = {k: bracket(length, k) for k in (4, 5, 0)}
        assert all(bounds[target][1] < low for k, (low, _) in bounds.items() if k != target)
    for matrix, root_column, delta_column in [
            (((6, 2), (5, 4)), (1, 0), (5, 5)),
            (((5, 4), (4, 4)), (0, 1), (4, 4))]:
        for _ in range(14):
            root_column = tuple(sum(x*y for x, y in zip(row, root_column)) for row in matrix)
            delta_column = tuple(sum(x*y for x, y in zip(row, delta_column)) for row in matrix)
        assert min(root_column) > 8**14 and min(delta_column) > 8**15
    print("Verified minimizing classes for L=1..14 and both induction inequalities at t=14.")


def sqrt2_windows(positions, length, k):
    places = positions + length - 1
    scale = 10**places
    first = isqrt(2*scale**2) % scale
    second = ((k*scale - isqrt(162*scale**2) - 1)//9) % scale
    x = str(first).zfill(places)
    reflected = str(second).zfill(places)
    return sum("7" in x[i:i+length] and "7" in reflected[i:i+length]
               for i in range(positions))


if __name__ == "__main__":
    verify_optimizers()
    for length in [1, 2, 3, 4, 5, 6, 8, 12, 16, 24, 32, 64, 128]:
        roots = [renewal_root(length, k) for k in (5, 4, 0)]
        for k in range(9):
            root = roots[{5: 0, 4: 1}.get(k, 2)]
            assert abs(float(root) - digit_graph_root(length, k)) < 1e-11
        print(f"{length:3}", *(f"{root:.12f}" for root in roots))
    for length in [1, 12, 13, 32, 64]:
        print("sqrt2:", length, *(sqrt2_windows(1000, length, k) for k in (5, 4, 0)))
