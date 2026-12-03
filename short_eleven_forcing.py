"""Minimum forcing words for 11x, and the largest gap of 11E modulo one."""

import argparse
from fractions import Fraction
from functools import lru_cache


FULL = (1 << 11) - 1
WORD = "7017177"


def read_digit(mask, digit, wanted=7):
    result = 0
    for remainder in range(11):
        if mask & (1 << remainder):
            quotient, new_remainder = divmod(10*remainder + digit, 11)
            if quotient != wanted:
                result |= 1 << new_remainder
    return result


def forcing_layers(transitions, wanted):
    layer = {FULL: (1, "")}
    while 0 not in layer:
        following = {}
        for mask, (count, first) in layer.items():
            for digit, target in enumerate(transitions[mask]):
                word = first + str(digit)
                old_count, old_first = following.get(target, (0, word))
                following[target] = old_count + count, min(old_first, word)
        layer = following
        if wanted == 7:
            print("length", len(next(iter(layer.values()))[1]), "states", len(layer),
                  "least survivors", min(bin(state).count("1") for state in layer))
    count, word = layer[0]
    for initial in range(11):
        q = (initial*10**len(word) + int(word))//11
        assert str(wanted) in str(q).zfill(len(word))
    print("target", wanted, "shortest", len(word), "count", count, "lexicographically first", word)
    return len(word), count, word


def extremum(transitions, start, largest):
    order = range(9, -1, -1) if largest else range(10)
    state, number = start, 0
    visit = {}
    while state not in visit:
        length = len(visit)
        visit[state] = (length, number)
        digit = next(d for d in order if transitions[state][d])
        number = 10*number + digit
        state = transitions[state][digit]
    pre, integer = visit[state]
    length = len(visit)
    factor = 10**(length-pre) - 1
    return Fraction(integer*factor + number-integer*10**(length-pre), 10**pre*factor)


def largest_gap(transitions):
    # Shortest paths give the largest scale at which each state can recur.
    elements = [(FULL, "")]
    ways = {FULL: 1}
    distance = {FULL: 0}
    for state, prefix in elements:
        level = len(prefix) + 1
        for digit, target in enumerate(transitions[state]):
            if not target:
                continue
            if target not in distance:
                distance[target] = level
                ways[target] = 0
                elements.append((target, prefix + str(digit)))
            if distance[target] == level:
                ways[target] += ways[state]
    extrema = {s: (extremum(transitions, s, False), extremum(transitions, s, True))
               for s, _ in elements}
    assert extrema[FULL] == (0, 1)
    maximum, count, witness = Fraction(0), 0, None
    for state, prefix in elements:
        children = [(d, t) for d, t in enumerate(transitions[state]) if t]
        scale = 10**(len(prefix)+1)
        origin = 10*int(prefix or 0)
        for (d, left), (e, right) in zip(children, children[1:]):
            start = (origin + d + extrema[left][1])/scale
            end = (origin + e + extrema[right][0])/scale
            size = end - start
            if size > maximum:
                maximum, count, witness = size, ways[state], (start, end)
            elif size == maximum:
                count += ways[state]
    print("nonempty states", len(elements), "largest gap", maximum,
          "number of maximizers", count, "one gap", witness)
    return maximum, count, witness


def depth_eight_gaps(transitions):
    @lru_cache(None)
    def count(state, remaining):
        if remaining == 0:
            return int(state == 0)
        return sum(count(target, remaining-1) for target in transitions[state])

    def visit(state, remaining, prefix):
        if remaining == 0:
            yield prefix
            return
        for digit, target in enumerate(transitions[state]):
            if count(target, remaining-1):
                yield from visit(target, remaining-1, 10*prefix+digit)

    runs = []
    for word in visit(FULL, 8, 0):
        if runs and runs[-1][1] == word:
            runs[-1][1] += 1
        else:
            runs.append([word, word+1])
    longest = [start for start, end in runs if end-start == 11]
    assert count(FULL, 8) == 971 and max(end-start for start, end in runs) == 11
    assert longest == [70171737, 71673717, 71761717, 72371757,
                       72701717, 73723707, 73727927, 97372787]
    print("eight-digit inputs force in 971 cases, with longest intervals starting at", longest)


def rational_endpoint_example():
    denominator = 11*127
    rows = []
    for k in range(11):
        residue = 127*k+16
        seen = set()
        while residue not in seen:
            seen.add(residue)
            digit, residue = divmod(10*residue, denominator)
            if digit == 7:
                rows.append((len(seen), min(residue, denominator-residue)))
                break
        else:
            raise AssertionError("found a root avoiding seven")
    assert rows == [(19,391),(10,341),(5,181),(18,1),(2,686),(13,376),
                    (6,476),(3,256),(1,541),(12,191),(15,516)]
    distances = [Fraction(11*r, denominator*10**n) for n,r in rows]
    assert min(distances) == distances[3] == Fraction(1, 127*10**18)
    print("phase 16/127, nearest lift k=3, distance", min(distances))


def true_sample(length):
    from gmpy2 import mpz, isqrt

    scale = mpz(10)**length
    streams = []
    for radicand in (2, 242):
        value = radicand*scale**2
        p = isqrt(value)
        assert p*p <= value < (p+1)**2
        digits = p.digits()[-length:]
        assert len(digits) == length
        streams.append(digits)
    x, eleven_x = streams
    previous = -1
    while True:
        index = eleven_x.find(WORD, previous+1)
        if index < 0:
            break
        block = x[index:index+len(WORD)]
        assert "7" in block
        print("position", index+1, "input", WORD, "true block", block)
        previous = index


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--digits", type=int, default=0,
                        help="also search these certified digits (requires gmpy2)")
    args = parser.parse_args()
    expected = [(10,362880),(7,18),(7,1),(7,2),(7,5),
                (7,5),(7,2),(7,1),(7,18),(10,362880)]
    for wanted in range(10):
        transitions = [tuple(read_digit(mask, e, wanted) for e in range(10))
                       for mask in range(FULL+1)]
        length, count, first = forcing_layers(transitions, wanted)
        assert (length,count) == expected[wanted]
        if wanted == 7:
            assert first == WORD
            width, amount, _ = largest_gap(transitions)
            assert (width, amount) == (Fraction(11, 10**8), 8)
            depth_eight_gaps(transitions)
    rational_endpoint_example()
    if args.digits:
        true_sample(args.digits)
