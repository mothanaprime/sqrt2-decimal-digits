"""Construct integer potentials for actual prime-row gaps when k = 3 mod 6."""

from collections import Counter
from functools import lru_cache


MODULUS = 231
SHORT = ((0, 1, -1),) + tuple(
    (1, digit, sign)
    for digit in (1, 3, 7, 9)
    for sign in ((1,) if digit == 1 else (-1, 1))
)


def allowed(phase, w):
    if w % 3 == 0 or w % 11 == 0:
        return False
    if phase == 3:
        return w % 7 != 0
    return (w * w - 2 * pow(10, 2 * phase, 7)) % 7 != 0


def solve(states, advance, num, den):
    edges = {}
    for a, w in states:
        transitions = []
        for g, digit, sign in SHORT:
            nxt = advance(a, w, g, digit, sign)
            if nxt in states:
                transitions.append((nxt, g))
        edges[a, w] = transitions
    values = dict.fromkeys(states, 0)
    while True:
        ceiling = max(values.values()) + num - 2 * den
        updated = {
            state: max(values[state], ceiling,
                       *(values[nxt] + num - den * g for nxt, g in out))
            for state, out in edges.items()
        }
        if updated == values:
            break
        values = updated
    return values, edges


def potential(singular):
    phases = (3,) if singular else range(3)
    num, den = (1, 5) if singular else (3, 10)
    states = {(a, w) for a in phases for w in range(MODULUS) if allowed(a, w)}
    def advance(a, w, g, digit, sign):
        return (3 if singular else (a + g) % 3,
                sign * (76 * 10**g * w - digit) % MODULUS)
    return solve(states, advance, num, den)


def odd_potential():
    states = {(a, w) for a in range(24) for w in range(357)
              if w % 3 and all((w*w - 2*pow(10, 2*a, p)) % p for p in (7, 17))}
    def advance(a, w, g, digit, sign):
        return (a + 45 + g) % 24, sign * (181 * 10**g * w - digit) % 357
    return solve(states, advance, 9, 31)


def forced_lap(values, edges, odd):
    """Prune every transient vertex; check that the remaining edges are one labelled cycle."""
    num, den = (9, 31) if odd else (3, 10)
    phase_count, modulus, k = (24, 357, 45) if odd else (3, 231, 3)
    zero = {x: [y for y, g in out if values[y] + num == values[x] + den*g]
            for x, out in edges.items()}
    live = set(zero)
    while True:
        src = {x for x in live if any(y in live for y in zero[x])}
        dst = {y for x in live for y in zero[x] if y in live}
        nxt = src & dst
        if nxt == live:
            break
        live = nxt
    start = (8, 269) if odd else (1, 188)
    assert start in live
    current, word, visited = start, [], set()
    while current not in visited:
        visited.add(current)
        a, w = current
        succ = [y for y in zero[current] if y in live]
        assert len(succ) == 1
        labels = []
        for g, digit, sign in SHORT:
            next_state = ((a+k+g) % phase_count,
                          sign*(pow(10,k+g,modulus)*w-digit) % modulus)
            if next_state == succ[0] and values[succ[0]]+num == values[current]+den*g:
                labels.append((g,digit,sign))
        assert len(labels) == 1
        word.append(labels[0])
        current = succ[0]
    assert visited == live and current == start
    @lru_cache(maxsize=None)
    def off_anchor_length(x):
        return max([0] + [1+off_anchor_length(y) for y in zero[x] if y != start])
    longest = max(off_anchor_length(x) for x in zero if x != start)
    return word, longest


def check_translation(word, prime, shift, qsign):
    assert pow(10,4368,prime) == 1
    assert pow(10,3693*len(word) + sum(g for g, _, _ in word),prime) == qsign % prime
    for start in range(prime):
        w = start
        for g, digit, sign in word:
            w = sign*(pow(10,3693+g,prime)*w-digit) % prime
        assert w == (start+shift) % prime


def one_coordinate_ranks(word, prime):
    """Count complete laps that avoid zero at every intermediate position."""
    successors = {}
    for x in range(1, prime):
        y = x
        for g, digit, sign in word:
            y = sign * (pow(10, 3693 + g, prime) * y - digit) % prime
            if y == 0:
                break
        else:
            successors[x] = y
    ranks = {}
    for x in range(prime):
        seen = set()
        y = x
        while y in successors:
            assert y not in seen
            seen.add(y)
            y = successors[y]
        ranks[x] = len(seen)
    return ranks


def six_laps(values, edges):
    start = 5
    zero = {w: [] for a, w in edges}
    for w in zero:
        for g, digit, sign in SHORT:
            v = sign*(76*10**g*w-digit) % MODULUS
            if v in zero and values[3,v]+1 == values[3,w]+5*g:
                zero[w].append((v,(g,digit,sign)))
    @lru_cache(maxsize=None)
    def off_anchor_length(x):
        return max([0] + [1+off_anchor_length(y) for y,_ in zero[x] if y != start])
    longest = max(off_anchor_length(x) for x in zero if x != start)
    def returns(x, word):
        if word and x == start:
            yield word
            return
        for y, label in zero[x]:
            yield from returns(y, word+[label])
    words = list(returns(start,[]))
    assert sorted(map(len,words)) == [10,15]
    states = {(w,z) for w in range(23) for z in range(23) if (w*w-2*z*z)%23}
    live = states
    ranks = dict.fromkeys(states,0)
    counts = [len(states)]
    while live:
        nxt = set()
        for w,z in states:
            for word in words:
                v,Q = w,z
                for g,digit,sign in word:
                    scale = 7*10**g
                    v,Q = sign*(scale*v-digit)%23, scale*Q%23
                    if (v*v-2*Q*Q)%23 == 0:
                        break
                else:
                    if (v,Q) in live:
                        nxt.add((w,z))
                        break
        assert len(nxt) < len(live)
        for state in nxt:
            ranks[state] += 1
        counts.append(len(nxt))
        live = nxt
    return words,longest,counts,ranks


if __name__ == "__main__":
    for (values, edges), num, den in ((potential(False),3,10), (potential(True),1,5),
                                      (odd_potential(),9,31)):
        assert max(values.values()) - min(values.values()) <= 2 * den - num
        assert all(values[nxt] - values[state] <= den * g - num
                   for state, out in edges.items() for nxt, g in out)
        print(num, den, len(values), sum(map(len, edges.values())),
              sorted(Counter(values.values()).items()))
        if num in (3,9):
            odd = num == 9
            word, longest = forced_lap(values,edges,odd)
            p, shift, qsign = (113,103,-1) if odd else (79,54,1)
            check_translation(word,p,shift,qsign)
            ranks = one_coordinate_ranks(word,p)
            assert max(ranks.values()) == (9 if odd else 15)
            print("maximum full nonzero laps", max(ranks.values()))
            print("forced cycle", len(word), "split prime", p, "translation", shift, qsign,
                  "longest off-anchor path", longest)
        else:
            words,longest,counts,_ = six_laps(values,edges)
            print("mod 23", "return lengths", sorted(map(len,words)), "counts", counts,
                  "longest off-anchor path", longest)
