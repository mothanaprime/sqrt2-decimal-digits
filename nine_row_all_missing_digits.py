"""Check the missing-digit certificates by independent forward and backward recursions."""

from itertools import product


TRIPLES = {
    0: (20, 202),
    1: (787, 878),
    2: (10, 101),
    3: (232, 323),
    4: (334, 444),
}


def target_rows(first, second):
    return (first, second) * 4 + (first,)


def reachable(forbidden, width, targets):
    modulus = 10**width
    words = {int("".join(digits)) for digits in product("0123456789", repeat=width)
             if str(forbidden) not in digits}
    states = words
    sizes = [len(states)]
    for target in targets:
        states = words & {(target-x-c) % modulus for x in states for c in (0, 1)}
        sizes.append(len(states))
    # In the reverse recursion start with no restriction on the final source.
    ends = words
    for target in reversed(targets):
        ends = {x for x in words if any((target-x-c) % modulus in ends for c in (0, 1))}
    assert bool(states) == bool(ends)
    return sizes


PHASES = [
    ("20", 4, (0, 1)), ("01", 3, (2,)), ("23", 3, (3,)),
    ("45", 4, (4,)), ("54", 4, (5,)), ("76", 3, (6,)),
    ("98", 3, (7,)), ("79", 4, (8,)), ("97", 3, (9,)),
]


def check_periodic_phases():
    for phase, width, digits in PHASES:
        u = int((phase*width)[:width])
        v = int((phase[::-1]*width)[:width])
        for e in digits:
            assert not reachable(e, width, target_rows(u, v))[-1]
    # Combining two phases differing by one shift allows a shared strip.
    pieces = [("20",4,(0,1)), ("01",3,(2,)), ("23",3,(3,)), ("45",5,(4,5)),
              ("76",3,(6,)), ("98",3,(7,)), ("79",4,(8,9))]
    u = "".join((phase*w)[:w] for phase,w,_ in pieces)
    v = "".join((phase[::-1]*w)[:w] for phase,w,_ in pieces)
    assert len(u) == len(v) == 25
    for phase, width, digits in pieces:
        for e in digits:
            # A long strip is blocked once a certified substrip is blocked.
            for certificate, length, covered in PHASES:
                if e in covered and (certificate*length)[:length] in (phase*width)[:width]:
                    break
            else:
                raise AssertionError(f"No certified substrip for {e}")
    print(f"25-digit strips U={u}, V={v}")


def main():
    check_periodic_phases()
    for digit, (u, v) in TRIPLES.items():
        sizes = reachable(digit, 3, target_rows(u, v))
        reflected = reachable(9-digit, 3, target_rows(999-u, 999-v))
        assert sizes == reflected and sizes[-1] == 0
        print(f"{digit}, {9-digit}: {u:03}/{v:03}; "
              f"{999-u:03}/{999-v:03}; {sizes}")
    for digit, u, v in ((0, 0, 20), (9, 99, 79)):
        sizes = reachable(digit, 2, target_rows(u, v))
        assert sizes == list(range(81, -1, -9))
        targets = target_rows(u, v)
        for i in range(9):
            for place in (1, 10):
                relaxed = list(targets)
                relaxed[i] += (1 if digit == 0 else -1) * (2 if place == 1 else 10)
                assert reachable(digit, 2, relaxed)[-1] > 0
        print(f"{digit}: {u:02}/{v:02}; {sizes}; 18 single relaxations checked")


if __name__ == "__main__":
    main()
