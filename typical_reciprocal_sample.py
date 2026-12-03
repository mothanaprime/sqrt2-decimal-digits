"""Exact common-prefix search for finitely many reciprocal and sqrt(2) tails."""
from math import isqrt


def check(n, length=30):
    end = 10*n
    root = str(isqrt(2*10**(2*(end+length))))
    prefix = int(root[:n+1])
    # A common prefix of adjacent sorted words spans all words between them.
    words = [(root[j+1:j+1+length], 0, j, 0) for j in range(end+1)]
    for c in range(-2, 3):
        den = prefix+c
        digits = str(10**(end+length)//den).zfill(end+length)
        for h in range(3*n, end+1):
            w = digits[h:h+length]
            assert int(w) == pow(10, h, den)*10**length//den
            words.append((w, 1, h, c))
    words.sort()
    best = -1
    for x, y in zip(words, words[1:]):
        if x[1] == y[1]:
            continue
        a, b = sorted((x, y), key=lambda z: z[1])
        size = next(i for i in range(length) if a[0][i] != b[0][i])
        if size > best:
            best = size
            witness = (b[3], b[2], a[2], b[0][:size+1], a[0][:size+1])
    print(n, best, witness)


if __name__ == "__main__":
    for n in (20, 40, 80, 160, 320):
        check(n)
