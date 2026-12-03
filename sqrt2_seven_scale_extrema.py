"""Limit points of F(h)/10**h for the first positive k with h leading 7s in {k*sqrt(2)}.

lambda = 1+sqrt(2). In the integral basis lambda**n, lambda**(n-1), write
P+Q*sqrt(2) with coefficients a,b. The desired congruences are P=7, Q=0
modulo 9. Put v=a+b/lambda and e=(-1)**(n+1)*(a-lambda*b). At phase
s=lambda**n/10**h in (1,lambda), admissibility is -7*s <= e < 2*s.
An equality at sampled h is impossible: Q*sqrt(2)-P would equal a nonzero
fraction with denominator 10**h (also impossible when Q=0). Positive v
selects positive Q for admissible lattice points at h>=1: Q=0 would force
P=0, and P+Q*sqrt(2)=2*Q*sqrt(2)+O(7/10). The order of v is exactly the
order of k=Q/9 since the two endpoint errors differ by less than 9/10.

For every phase class the scan checks a witness v<=29 admissible already
at s=1. Every potential winner thus has 0<v<=29 and |a-lambda*b|<7*lambda
<17. Subtraction gives |b|<46/(2*sqrt(2))<17, then |a|<29+17/lambda<37.
The box [-40,40]^2 contains every relevant point. All decisions use integer
arithmetic in Z[sqrt(2)]. On each winning interval F(h)/10**h differs from
s*v/(18*sqrt(2)) by O(10**(-2*h)). Since log_lambda(10) is irrational
(take norms of a putative equality of integer powers), log(s) is uniform
on (0,log(lambda)) within each of the 24 equally frequent residue classes.
Thus each interval image contributes its length divided by 24*log(lambda)
to the limiting mean. Run with --segments to display the local winners.
"""

import argparse
from dataclasses import dataclass
from functools import total_ordering
from math import gcd, isqrt


@total_ordering
@dataclass(frozen=True)
class Surd:
    a: int
    b: int = 0

    def __add__(self, other):
        return Surd(self.a + other.a, self.b + other.b)

    def __sub__(self, other):
        return Surd(self.a - other.a, self.b - other.b)

    def __mul__(self, other):
        return Surd(self.a * other.a + 2 * self.b * other.b,
                    self.a * other.b + self.b * other.a)

    def scaled(self, factor):
        return Surd(factor * self.a, factor * self.b)

    def __lt__(self, other):
        d = self - other
        if d.a * d.b >= 0:
            return d.a < 0 or d.b < 0
        return (d.a < 0) == (d.a * d.a > 2 * d.b * d.b)

    def fraction(self, denominator):
        divisor = gcd(gcd(self.a, self.b), denominator)
        a, b, c = self.a // divisor, self.b // divisor, denominator // divisor
        if not b:
            return str(a) if c == 1 else f"{a}/{c}"
        radical = "sqrt(2)" if abs(b) == 1 else f"{abs(b)}*sqrt(2)"
        if a:
            numerator = f"{a}{'+' if b > 0 else '-'}{radical}"
            return numerator if c == 1 else f"({numerator})/{c}"
        numerator = radical if b > 0 else "-" + radical
        return numerator if c == 1 else f"{numerator}/{c}"


ZERO, ONE = Surd(0), Surd(1)
LAMBDA, INVERSE = Surd(1, 1), Surd(-1, 1)
# Store 14*s to make all thresholds integral surds.
LOW, HIGH = Surd(14), LAMBDA.scaled(14)


@dataclass(frozen=True)
class Candidate:
    a: int
    b: int
    v: Surd
    threshold: Surd


@dataclass(frozen=True)
class Segment:
    residue: int
    left: Surd
    right: Surd
    winner: Candidate

    def image(self):
        # Both endpoints use the common denominator 252*sqrt(2).
        return self.left * self.winner.v, self.right * self.winner.v


def enumerate_segments(residue, power, previous):
    candidates = []
    for a in range(-40, 41):
        for b in range(-40, 41):
            if (a * power.a + b * previous.a - 7) % 9:
                continue
            if (a * power.b + b * previous.b) % 9:
                continue
            v = Surd(a) + INVERSE.scaled(b)
            e = (Surd(a) - LAMBDA.scaled(b)).scaled((-1)**(residue + 1))
            threshold = max(e.scaled(-2), e.scaled(7))
            if ZERO < v <= Surd(29) and threshold < HIGH:
                candidates.append(Candidate(a, b, v, threshold))
    assert any(c.threshold < LOW for c in candidates), (residue, "missing witness")
    cuts = sorted({LOW, HIGH} | {c.threshold for c in candidates if c.threshold > LOW})
    segments = []
    for left, right in zip(cuts, cuts[1:]):
        winner = min((c for c in candidates if c.threshold <= left), key=lambda c: c.v)
        if segments and segments[-1].winner == winner:
            left = segments.pop().left
        segments.append(Segment(residue, left, right, winner))
    return segments


def merge_images(segments):
    merged = []
    for left, right in sorted(segment.image() for segment in segments):
        if merged and left <= merged[-1][1]:
            merged[-1] = merged[-1][0], max(merged[-1][1], right)
        else:
            merged.append((left, right))
    return merged


def normalized(endpoint):
    return (endpoint * Surd(0, 1)).fraction(504)


def check_small(segments):
    for h in range(1, 5):
        scale = 10**h
        n, power, previous = 0, ONE, INVERSE
        while power < Surd(scale):
            n, power, previous = n + 1, power * LAMBDA, power
        point = power.scaled(14)
        part, = (g for g in segments if g.residue == n % 24
                 and g.left.scaled(scale) < point < g.right.scaled(scale))
        c = part.winner
        predicted, remainder = divmod(c.a * power.b + c.b * previous.b, 9)
        assert not remainder and predicted > 0
        word = 7 * (scale - 1) // 9
        first = next(k for k in range(1, predicted + 1)
                     if isqrt(2 * (k * scale)**2) % scale == word)
        assert first == predicted
        print(f"h={h}: F(h)={first}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--segments", action="store_true")
    args = parser.parse_args()
    power, previous = ONE, INVERSE
    period = []
    segments = []
    for residue in range(24):
        pair = power.a % 9, power.b % 9
        assert pair not in period
        period.append(pair)
        segments.extend(enumerate_segments(residue, power, previous))
        power, previous = power * LAMBDA, power
    assert (power.a % 9, power.b % 9) == (1, 0)
    if args.segments:
        for s in segments:
            print(f"n={s.residue:2d}  {s.left.fraction(14)} < s < {s.right.fraction(14)}"
                  f"  winner=({s.winner.a},{s.winner.b})")
    merged = merge_images(segments)
    print(f"{len(segments)} phase segments, {len(merged)} connected image interval(s)")
    for left, right in merged:
        print(f"[{normalized(left)}, {normalized(right)}]")
    total = ZERO
    for segment in segments:
        left, right = segment.image()
        total += right - left
    print(f"Sum of image lengths with multiplicity: {normalized(total)}")
    print(f"Limiting mean: ({normalized(total)})/(24*log(1+sqrt(2)))")
    for label, segment in (("minimum", min(segments, key=lambda s: s.image()[0])),
                           ("maximum", max(segments, key=lambda s: s.image()[1]))):
        endpoint = segment.left if label == "minimum" else segment.right
        print(f"{label}: n={segment.residue} mod 24, s={endpoint.fraction(14)},"
              f" winner=({segment.winner.a},{segment.winner.b})")
    check_small(segments)


if __name__ == "__main__":
    main()
