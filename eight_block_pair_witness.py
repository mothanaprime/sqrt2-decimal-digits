"""Construct eight-block approximations independently of the uniform C++ enumeration."""

from random import Random

from eight_block_typical_check import SIGNS, coefficients, exact_offsets


def entries(state, omitted):
    """For each reachable high carry state, keep one admissible units digit."""
    result = {}
    for w in range(10):
        values = [b+s*w for b, s in zip(state, SIGNS)]
        if all(v % 10 != omitted for v in values):
            result.setdefault(tuple(v//10 for v in values), w)
    return result


def advance(states, place, omitted):
    fresh = {}
    for state, word in states.items():
        for dest, w in entries(state, omitted).items():
            fresh.setdefault(dest, word + place*w)
    return fresh


def distance(a, b):
    return sum(abs(u-v) for u, v in zip(a, b))


def converge(a, b, limit, one_step, two_step, omitted):
    """Return low control words which end in the same state, padded to limit."""
    left = right = length = 0
    while a != b:
        f = distance(a, b)
        max_steps, target = (1, 2) if f >= 3 else ((two_step, 1) if f == 2 else (one_step, 0))
        paths = ({a: 0}, {b: 0})
        for step in range(max_steps):
            paths = tuple(advance(side, 10**step, omitted) for side in paths)
            pair = next(((u,v) for u in paths[0] for v in paths[1] if distance(u,v) <= target), None)
            if pair is not None:
                a,b = pair
                left += 10**length * paths[0][a]
                right += 10**length * paths[1][b]
                length += step+1
                break
        else:
            raise AssertionError("could not reduce a carry pair")
    assert length <= limit
    while length < limit:
        a,w = next(iter(entries(a,omitted).items()))
        left += 10**length*w
        right += 10**length*w
        length += 1
    return a, left, right


def orientation_chain(a, n, s):
    """Insert intermediate states when multiple floor functions jump together."""
    first = exact_offsets(a,n,0,s)
    last = exact_offsets(a,n,a-1,s)
    changes = []
    for i, (u,v) in enumerate(zip(first,last)):
        if u == v:
            continue
        lo, hi = 0, a-1
        while hi-lo > 1:
            m = (lo+hi)//2
            if ((a*n+m)*s[i])//a**(i+1)-SIGNS[i]*m == u:
                lo = m
            else:
                hi = m
        changes.append((hi,i))
    state = first.copy()
    chain = [tuple(state)]
    for at,i in sorted(changes):
        state[i] = last[i]
        chain.append(tuple(state))
    assert len(chain) <= 8
    return chain + [chain[-1]]*(8-len(chain))


def construction_lengths(omitted):
    if not 0 <= omitted <= 9:
        raise ValueError("omitted must be a decimal digit")
    depth_one = min(omitted+1,10-omitted,3)
    depth_two = min(omitted+1,10-omitted,2)
    pair_depth = 1+depth_one+depth_two
    return depth_one,depth_two,pair_depth,depth_one+2*pair_depth+3


def construct(d, n, omitted=7):
    """Return safe low/high input numerators and raw free tail t.

    For omitted=0 append the infinite all-1 tail to the returned 9d digits.
    """
    one_step,two_step,pair_depth,low_length = construction_lengths(omitted)
    if d < low_length or not 0 <= n < 10**(8*d):
        raise ValueError(f"use d >= {low_length} and an 8d-digit target")
    a = 10**d
    s,_ = coefficients(a,n)
    groups = [(v,{v:0}) for v in orientation_chain(a,n,s)]
    length = 0
    for limit in (one_step,pair_depth,pair_depth):
        fresh = []
        for (x, xs), (y, ys) in zip(groups[::2],groups[1::2]):
            common, wx, wy = converge(x,y,limit,one_step,two_step,omitted)
            paths = {v: u+10**length*wx for v,u in xs.items()}
            paths.update({v: u+10**length*wy for v,u in ys.items()})
            fresh.append((common, paths))
        groups = fresh
        length += limit
    (common, low_words), = groups
    candidates = [(common,0)]
    for i in range(length,d):
        fresh = []
        for state, t in candidates:
            options = []
            for w in range(10):
                if i >= length+3 and w == omitted:
                    continue
                values = [b+sg*w for b,sg in zip(state,SIGNS)]
                if all(v % 10 != omitted for v in values):
                    options.append((tuple(v//10 for v in values),t+w*10**i))
            count = 2 if i < length+3 else 1
            assert len(options) >= count
            fresh.extend(options[:count])
        candidates = fresh
    assert len(candidates) == 8
    for _, t in candidates:
        state = tuple(exact_offsets(a,n,t,s))
        if state != tuple(exact_offsets(a,n,t+10**length-1,s)):
            continue
        t += low_words[state]
        j = (a*n+t)*s[-1] % a**9
        delta = sum(10**i for i in range(low_length) if j//10**i % 10 == omitted)
        lo = j-delta if omitted else j+delta
        hi = j+delta if omitted < 9 else j-delta
        return lo,hi,t
    raise AssertionError("no stable high interval")


def main():
    random = Random(81027)
    for omitted in range(10):
        total = exact = 0
        low_length = construction_lengths(omitted)[-1]
        for d in (low_length,low_length+1,32,64):
            a = 10**d
            targets = [0,1,a**8-2,a**8-1] + [h*((a**8-1)//9) for h in range(10)]
            targets.extend(random.randrange(a**8) for _ in range(70))
            for n in targets:
                lo,hi,t = construct(d,n,omitted)
                assert 0 <= lo <= hi < a**9
                assert str(omitted) not in f"{lo:0{9*d}d}{hi:0{9*d}d}"
                raw = (a*n+t)*pow(a+1,-1,a**9) % a**9
                assert max(abs(raw-lo),abs(raw-hi)) <= (10**low_length-1)//9
                assert (a+1)*raw % a**9 == a*n+t
                total += 1
                exact += lo == raw
        print(f"omitted {omitted}: multiplied back {total} targets, {exact} needed no replacement")


if __name__ == "__main__":
    main()
