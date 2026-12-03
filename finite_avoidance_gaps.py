"""Exact longest gaps between the 34-multiplier avoidance hits for sqrt(2)."""
import argparse
from bisect import bisect_left, bisect_right
from decimal import Decimal, localcontext
from fractions import Fraction
from heapq import merge
from math import isqrt, lcm

from finite_avoidance_mass import safe_components


def survivor_sets(max_n):
    """Yield sorted disjoint half-open intervals in units of 1/scale."""
    safe = safe_components()
    unit = lcm(*(x.denominator for interval in safe for x in interval))
    initial = [(int(a * unit), int(b * unit)) for a, b in safe]
    intervals, scale = initial, unit
    for n in range(1, max_n + 1):
        yield n, scale, intervals
        if n == max_n:
            return
        new_scale = 10 * scale
        factor = new_scale // unit
        sources = [(a * factor, b * factor) for a, b in initial]
        index = 0
        output = []
        for digit in range(10):
            shift = digit * scale
            for u, v in intervals:
                left, right = u + shift, v + shift
                while index < len(sources) and sources[index][1] <= left:
                    index += 1
                i = index
                while i < len(sources) and sources[i][0] < right:
                    lo, hi = max(left, sources[i][0]), min(right, sources[i][1])
                    if output and output[-1][1] == lo:
                        output[-1] = (output[-1][0], hi)
                    else:
                        output.append((lo, hi))
                    i += 1
        intervals, scale = output, new_scale


def convergents(limit):
    """Convergents p/q of sqrt(2)-1, through the first q >= limit."""
    p, q, previous_p, previous_q = 0, 1, 1, 0
    fractions = [(p, q)]
    while q < limit:
        p, previous_p = 2*p + previous_p, p
        q, previous_q = 2*q + previous_q, q
        fractions.append((p, q))
    return fractions


def rational_rotation(scale, horizon):
    """Match all grid comparisons to sqrt(2)-1 through the given time."""
    return convergents(3*scale*horizon)[-1]


def phase_ranges(keys, low, high, scale):
    """Index ranges of residues in a cyclic closed search interval."""
    if high-low >= scale:
        return [(0, len(keys))]
    low, high = low % scale, high % scale
    if low <= high:
        return [(bisect_left(keys, low), bisect_right(keys, high))]
    return [(0, bisect_right(keys, high)), (bisect_left(keys, low), len(keys))]


def endpoint_hits(scale, intervals):
    """First forward/backward interior hits at every true circle boundary."""
    edges = {x % scale for pair in intervals for x in pair}
    if intervals[0][0] == 0 and intervals[-1][1] == scale:
        edges.discard(0)
    edges = sorted(edges)
    widths = [b-a for a, b in intervals]
    widest = max(widths)
    horizon = convergents(3*scale//widest + 1)[-1][1]
    fine_p, fine_q = rational_rotation(scale, horizon)
    fine_numerator = scale*fine_p
    forward = [0]*len(edges)
    backward = [0]*len(edges)
    pending = list(range(len(edges)))
    time_limit = max(1, scale//sum(widths))
    while pending:
        time_limit = min(time_limit, horizon)
        desired_q = max(time_limit, isqrt(time_limit*scale//widest)+1)
        fractions = convergents(3*desired_q+1)
        level = next(i for i, (_, q) in enumerate(fractions) if q >= desired_q)
        p, q = fractions[level]
        next_q = fractions[level+1][1]
        inverse_p = pow(p, -1, q)
        # Multiply all coordinates by q. The coarse rational mesh shifts
        # points at most padding/scale on this enlarged scale.
        padding = (time_limit*scale + next_q-1)//next_q
        cells = sorted((q*a % scale, a, b) for a, b in intervals)
        keys = [phase for phase, _, _ in cells]
        later = []
        for index in pending:
            e = edges[index]
            phase = q*e % scale
            groups = phase_ranges(keys, phase-q*widest-padding, phase+padding, scale)
            best_forward = best_backward = time_limit+1
            for start, stop in groups:
                for cell_index in range(start, stop):
                    _, a, b = cells[cell_index]
                    lower = q*(a-e)-padding
                    upper = q*(b-e)+padding
                    for residue in range(-((-lower)//scale), upper//scale+1):
                        j = residue*inverse_p % q
                        pos, neg = j or q, q-j
                        if not forward[index] and pos < best_forward:
                            point = (e + pos*fine_numerator//fine_q) % scale
                            if a <= point < b:
                                best_forward = pos
                        if not backward[index] and neg < best_backward:
                            point = (e - neg*fine_numerator//fine_q - 1) % scale
                            if a <= point < b:
                                best_backward = neg
            if best_forward <= time_limit:
                forward[index] = best_forward
            if best_backward <= time_limit:
                backward[index] = best_backward
            if not forward[index] or not backward[index]:
                later.append(index)
        if later and time_limit == horizon:
            raise ArithmeticError("convergent mesh failed to meet the widest interval")
        pending = later
        time_limit *= 2
    return dict(zip(edges, zip(forward, backward)))


def gap_law(scale, intervals, hits):
    """Mass for each return time as (a/scale + k*(sqrt(2)-1))."""
    horizon = max(b for _, b in hits.values())
    p, q = rational_rotation(scale, horizon)
    inside_on_right = {a for a, _ in intervals}
    events = []
    for e, (forward, backward) in hits.items():
        right = e in inside_on_right
        events.append((e*q, e, 0, forward if right else 0))
        # Interior cut y=e/scale-backward*beta; rational ordering and the
        # integer winding count coincide exactly with their real values.
        winding, key = divmod(e*q - backward*p*scale, scale*q)
        events.append((key, e - winding*scale, -backward,
                       backward if right else backward+forward))
    events.sort()
    first_key, first_a, first_k, first_time = events[0]
    events.append((first_key+scale*q, first_a+scale, first_k, first_time))
    law = {}
    for left, right in zip(events, events[1:]):
        key, a, k, time = left
        next_key, next_a, next_k, _ = right
        if next_key <= key:
            raise ArithmeticError("two distinct rotation cuts have collided")
        if time:
            current_a, current_k = law.get(time, (0, 0))
            law[time] = current_a + next_a-a, current_k + next_k-k
    # All return segments partition X, and all their disjoint orbit levels
    # partition the circle (Kac's identity).
    total = sum(b-a for a, b in intervals)
    if (sum(a for a,k in law.values()), sum(k for a,k in law.values())) != (total, 0):
        raise ArithmeticError("return segments do not partition the hit set")
    if (sum(r*a for r,(a,k) in law.items()), sum(r*k for r,(a,k) in law.items())) != (scale, 0):
        raise ArithmeticError("return towers do not partition the circle")
    return law


def no_hit_mass(law, length):
    """The measure of phases missing X over the next length positive times."""
    return (sum((r-length)*a for r, (a, k) in law.items() if r > length),
            sum((r-length)*k for r, (a, k) in law.items() if r > length))


def probability(a, k, scale, mass):
    """Numerical display of an exact probability, allowing for cancellation."""
    with localcontext() as ctx:
        ctx.prec = 25 + len(str(abs(a) + abs(k)*scale))
        return (Decimal(a) + Decimal(k*scale)*(Decimal(2).sqrt()-1)) / Decimal(mass)


def covers_circle(scale, intervals, length):
    """Independent circle-cover test using all shifts, without the endpoint formula."""
    p, q = rational_rotation(scale, length)
    circle = scale*q
    shifts = sorted((-j*p % q)*scale for j in range(length))

    def shifted_arcs(a, b):
        a, b = a*q, b*q
        for turn in [-circle, 0]:
            start = bisect_right(shifts, -b-turn)
            stop = bisect_left(shifts, circle-a-turn)
            for j in range(start, stop):
                shift = turn+shifts[j]
                yield a+shift, b+shift

    right = 0
    for a, b in merge(*(shifted_arcs(a, b) for a, b in intervals)):
        if a > right:
            return False
        right = max(right, b)
        if right >= circle:
            return True
    return False


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=8)
    parser.add_argument("--verify-through", type=int, default=4)
    parser.add_argument("--show-law", type=int, help="print every gap and its exact mass at this level")
    args = parser.parse_args()
    if args.max_n < 1 or args.verify_through < 0:
        parser.error("max-n must be positive and verify-through must be nonnegative")
    print("N components G_N endpoint forward backward gap_types max_gap_probability void_at_mean", flush=True)
    for n, scale, intervals in survivor_sets(args.max_n):
        hits = endpoint_hits(scale, intervals)
        e = max(hits, key=lambda edge: sum(hits[edge]))
        f, b = hits[e]
        gap = f+b
        law = gap_law(scale, intervals, hits)
        assert gap == max(law)
        mass = sum(right-left for left,right in intervals)
        if n <= args.verify_through:
            assert covers_circle(scale, intervals, gap)
            assert not covers_circle(scale, intervals, gap-1)
        print(n, len(intervals), gap, Fraction(e, scale), f, b, len(law),
              format(probability(*law[gap], scale, mass), ".8g"),
              format(probability(*no_hit_mass(law, scale//mass), scale, scale), ".8g"), flush=True)
        if n == args.show_law:
            print("return_time  probability_constant  probability_beta_coefficient")
            for r, (a, k) in sorted(law.items()):
                print(r, Fraction(a, mass), Fraction(k*scale, mass))


if __name__ == "__main__":
    main()
