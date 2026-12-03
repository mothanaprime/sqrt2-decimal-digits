"""Exact checks of the base-five example and the four-block avoidance construction."""

from fractions import Fraction
from random import Random


def check_base_five(depth=20):
    maximum_tail = Fraction(5, 24)
    prefixes = [(0, False)]
    for d in range(1, depth + 1):
        prefixes = [(5*w+digit, digit == 1)
                    for w, last_one in prefixes
                    for digit in (0, 1) if not (last_one and digit == 1)]
        base = 5**d
        def value(prefix):
            w, last_one = prefix
            tail = maximum_tail / 5 if last_one else maximum_tail
            return (w+(base+1)*tail)/base
        gap = 1-max(map(value, prefixes))
        expected = Fraction(7, 12) + (Fraction(5, 6*base) if d % 2 else 0)
        assert gap == expected
    print(f"Base five: both formulas verified at d=1..{depth}.")


def construct(d, prefix):
    base = 10**d
    partial_sum = 1
    constraints = [(1, 0)]
    for i in range(1, 5):
        partial_sum += (-base)**i
        unit = (-1)**i
        slope_remainder = partial_sum-unit*base**i
        constant = base*prefix*partial_sum//base**i
        constraints.extend([(unit, constant), (unit, constant+(1 if slope_remainder>0 else -1))])
    low = 0
    for i in range(d):
        place = 10**i
        for digit in range(10):
            candidate = low + digit*place
            if all((sign*candidate+offset)//place%10 != 7 for sign,offset in constraints):
                low = candidate
                break
        else:
            raise AssertionError("nine rows excluded every digit")
    numerator = (base*prefix+low)*partial_sum % base**5
    assert '7' not in str(numerator)
    assert ((base+1)*numerator % base**5)//base == prefix


if __name__ == '__main__':
    check_base_five()
    for target in range(10**4):
        construct(1, target)
    rng = Random(98)
    for d in (2, 3, 6, 12):
        base = 10**d
        for target in [0, base**4-1] + [rng.randrange(base**4) for _ in range(500)]:
            construct(d, target)
    print("Four decimal blocks: 10000 one-place targets and 2008 longer examples verified.")
