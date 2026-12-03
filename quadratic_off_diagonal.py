"""Exact rational construction and verification of a two-column digit-7 test."""
from fractions import Fraction as F
from math import isqrt, lcm

LABELS = [(0, 0)] + [(m, r) for m in range(1, 7) for r in range(9)
                     if (m, r) != (3, 0)]
PREC = 7
SCALE = 10**PREC
CUT = F(1, 2000)


def breaks(base):
    # t in [0,1). Changes of floor(base*(m*t+r/9)).
    return sorted({F((9*j-base*r) % (base*m*9), base*m*9)
                   for m, r in LABELS for j in range(base*m)})


def digit_row(t):
    return [1]+[int(10*(m*t+F(r, 9))) % 10 for m, r in LABELS[1:]]


def real_row(t):
    return [1]+[9*((m*t+F(r, 9)) % 1) for m, r in LABELS[1:]]


def pair_orbits():
    # Simultaneously translating t by 1/3 permutes the labels.
    def shifted(i, h):
        m, r = LABELS[i]
        return LABELS.index((m, (r+3*m*h) % 9))
    return sorted({tuple(sorted({tuple(sorted((shifted(i,h), shifted(j,h))))
                                for h in range(3)}))
                   for i in range(len(LABELS)) for j in range(i+1)})


def build():
    # Fix one particular Q by deterministic column elimination. A free choice
    # could satisfy the diagonal identities but fail the separation test.
    pts = [t for t in breaks(10) if t < F(1, 3)]
    rows = [digit_row(t) for t in pts]+[[m for m, r in LABELS]]
    goal = [int(int(30*t) % 10 == 7) for t in pts]+[0]
    piv, history = {}, {}

    def reduce_column(vec, orbit=None):
        # One value and cyclic differences preserve the equations and sparsity.
        col = {j: F(v-vec[j-1]) for j,v in enumerate(vec) if v != vec[j-1]}
        if vec[0]:
            col[-1] = F(vec[0])
        weights = {}
        while col:
            j = min(col)
            factor = col[j]
            if j not in piv:
                assert orbit is not None
                piv[j] = {i: v/factor for i,v in col.items()}
                history[j] = orbit, factor, weights
                return
            weights[j] = factor
            for i,v in piv[j].items():
                new = col.get(i, 0)-factor*v
                if new:
                    col[i] = new
                else:
                    col.pop(i, None)
        return weights

    for orbit in pair_orbits():
        reduce_column([sum(row[i]*row[j] for i,j in orbit) for row in rows], orbit)
    weights = reduce_column(goal)
    coeff = {}
    for j in sorted(history, reverse=True):
        if weights.get(j, 0):
            orbit, factor, earlier = history[j]
            c = weights[j]/factor
            for pair in orbit:
                coeff[pair] = c
            for i,v in earlier.items():
                weights[i] = weights.get(i, 0)-c*v
    return coeff


def value(q, row):
    return sum(c*row[i]*row[j] for (i,j),c in q.items())


def verify(q):
    assert sum(map(abs, q.values())) < 1537
    assert value(q, [m for m,r in LABELS]) == 0
    pts = breaks(10)
    assert len(pts) == 1080
    for t in pts:
        assert value(q, digit_row(t)) == int(int(30*t) % 10 == 7)
    # The full weighted product is Q(real_row)/81, affine on every interval.
    whole = breaks(1)
    pieces = []
    for l,r in zip(whole, whole[1:]+[F(1)]):
        x = 3*l % 1
        mid = (l+r)/2
        y = value(q, real_row(l))/81
        slope = (value(q, real_row(mid))/81-y)/(3*(mid-l))
        intercept = y-slope*x
        assert abs(slope) < 5
        piece = x, x+3*(r-l), slope, intercept
        if l < F(1,3):
            pieces.append(piece)
        else:
            assert piece in pieces
    assert len(pieces) == 36
    assert len({(a,b) for l,r,a,b in pieces}) == 26
    # If the true digit is 7 and a competing phase has the same seven
    # digits of 2x, their difference is within 10^-7 of h/2.
    pad = F(1,10**7)
    tested = 0
    for l,r,a,b in pieces:
        for u,v,c,d in pieces:
            for shift in (F(-1,2), F(0), F(1,2)):
                left = max(l,F(7,10),u-shift-pad)
                right = min(r,F(8,10),v-shift+pad)
                if left > right:
                    continue
                tested += 1
                ends = [(a-c)*t+b-d-c*shift for t in (left,right)]
                assert max(ends) < F(1,100)-F(1,1000) or min(ends) > F(1,99)+F(1,1000)
    print("terms, used labels (excluding constant), interval checks:",
          len(q),len(({i for ij in q for i in ij}|{LABELS.index((6,0))})-{0}),tested)
    return pieces


def detect(q, pieces, words):
    # The only source data are the 53 seven-place integers in LABELS[1:] order.
    assert len(words) == len(LABELS)-1 and all(0 <= w < SCALE for w in words)
    nums = [(SCALE-1)//9]+words
    digits = [[int(d) for d in str(w).zfill(PREC)] for w in nums]
    # Direct cross-time products only. Each monomial uses distinct columns.
    estimate = sum(c*sum(digits[i][a]*digits[j][b]*10**(2*PREC-2-a-b)
                         for a in range(PREC) for b in range(PREC) if a != b)
                   for (i,j),c in q.items()) / SCALE**2
    z = F(nums[LABELS.index((6,0))], SCALE)
    for h in (0,1):
        for l,r,a,b in pieces:
            left = max(l,(z+h)/2)
            right = min(r,(z+h+F(1,SCALE))/2)
            if left > right:
                continue
            lo,hi = sorted((a*left+b,a*right+b))
            if lo-CUT <= estimate <= hi+CUT:
                return False
    return True


def sqrt2_word(n,m,r):
    scale = 10**(n+PREC)
    return ((isqrt(2*(3*m*scale)**2)+r*scale)//9) % SCALE


def integer_form(q):
    den = lcm(*(x.denominator for x in q.values()))
    return den, [(i,j,int(c*den)) for (i,j),c in q.items()]


def verify_four(q, pieces):
    # On each real phase piece use both ends, including its left limit at r.
    ends = []
    grid = breaks(1)
    for l,r in zip(grid, grid[1:]+[F(1)]):
        x,y = real_row(l),real_row((l+r)/2)
        ends.extend((x,[2*b-a for a,b in zip(x,y)]))
    scale = lcm(*(F(x).denominator for v in ends for x in v))
    vectors = [[int(x*scale) for x in v] for v in ends]
    den,terms = integer_form(q)
    largest = 0
    for x in vectors:
        row = [0]*len(x)
        for i,j,c in terms:
            row[i] += c*x[j]
            row[j] += c*x[i]
        largest = max(largest,max(abs(sum(a*b for a,b in zip(row,y)))
                                  for y in vectors))
    bound = F(largest,den*scale**2*81)
    assert bound == F(13083713,4009500) < F(327,100)
    pad = F(1,10**4)
    for l,r,a,b in pieces:
        for u,v,c,d in pieces:
            for h in (F(-1,2),F(0),F(1,2)):
                left = max(l,F(7,10),u-h-pad)
                right = min(r,F(8,10),v-h+pad)
                if left > right:
                    continue
                ends = [(a-c)*t+b-d-c*h for t in (left,right)]
                assert max(ends)+abs(c)*pad < F(1,100)-F(3,1000) or (
                    min(ends)-abs(c)*pad > F(1,99)+F(3,1000))


def pair_score(terms, x, y):
    return sum(c*(x[i]*y[j]+y[i]*x[j]) for i,j,c in terms)


def two_column_table(q):
    den,terms = integer_form(q)
    groups = {}
    extra = {}
    grid = breaks(100)
    assert len(grid) == 10800
    for s in grid:
        x,y = digit_row(s),digit_row(10*s)
        score = pair_score(terms,x,y)
        digits = (int(30*s)%10,int(300*s)%10)
        groups.setdefault(score,set()).add(digits)
        key = score,int(600*s)%100
        assert extra.setdefault(key,digits[0]==7) == (digits[0]==7)
    counts = {}
    ambiguous = []
    for score, pairs in groups.items():
        values = {d.count(7) for d in pairs}
        assert len(values) == 1
        counts[score] = values.pop()
        if len({d[0]==7 for d in pairs}) > 1:
            ambiguous.append(pairs)
    assert len(ambiguous) == 3
    print("two-column scores by number of sevens:",
          [list(counts.values()).count(i) for i in range(3)])
    print("ambiguous orders:",ambiguous)
    return terms,counts,extra


if __name__ == "__main__":
    q = build()
    pieces = verify(q)
    verify_four(q, pieces)
    terms,counts,extra = two_column_table(q)
    found = []
    for n in range(100):
        words = [sqrt2_word(n,m,r) for m,r in LABELS[1:]]
        result = detect(q,pieces,words)
        assert result == (isqrt(2*10**(2*n+2)) % 10 == 7)
        digits = [1]+[w//10**(PREC-1) for w in words]
        following = [1]+[(w//10**(PREC-2))%10 for w in words]
        score = pair_score(terms,digits,following)
        aux = words[LABELS.index((6,0))-1]//10**(PREC-2)
        assert extra[score,aux] == result
        assert counts[score] == str(isqrt(2*10**(2*n+4)))[-2:].count("7")
        if result:
            found.append(n+1)
    print("positive positions:", found)
