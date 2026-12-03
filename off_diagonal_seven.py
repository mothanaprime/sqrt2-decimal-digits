"""Integer certificates for the off-diagonal seven test (decimal sqrt(2))."""

from math import isqrt

DIGITS = tuple(d for d in range(10) if d != 7)
K, M, B, C = 8 * 18**9, 10**14, 10**9, 9**9 * 10080


def parameters(n):
    h = 8 * n + 36
    length = h + 24 + 9 * len(str(h + 99))
    return h, length


def off_diagonal(word):
    """10^L times the off-diagonal series through total index L.

    Partition tuples by the length r of the initial run of equal indices.
    suffix[l] is the weighted sum up to index l of all remaining factors,
    scaled by 10^l. Indices of digits start at 1.
    """
    length = len(word)
    powers = [10**j for j in range(length + 1)]
    factors = [[0] + [9 * (a - d) for a in word] for d in DIGITS]
    suffix = powers
    result = 0
    for r in range(8, 0, -1):
        row = factors[r]
        for j in range(1, (length - (9 - r)) // r + 1):
            first = 1
            for i in range(r):
                first *= factors[i][j]
            if first == 0:
                continue
            left = length - r * j
            result += first * sum(row[k] * suffix[left - k]
                                  for k in range(1, left - (8 - r) + 1)
                                  if k != j)
        suffix = [sum(row[k] * suffix[l - k] for k in range(1, l + 1))
                  for l in range(length + 1)]
    # Independent check via the full ordinary convolution minus the diagonal.
    full = sum(factors[0][k] * suffix[length-k] for k in range(1, length+1))
    diagonal = C * sum(powers[length-9*j] for j in range(1, length//9+1)
                       if word[j-1] == 7)
    assert result == full - diagonal
    return result


def floor_sum(n, m, a, b):
    """Sum floor((a*i+b)/m) for 0 <= i < n, including negative a,b."""
    total = 0
    while True:
        q, a = divmod(a, m)
        total += q * n * (n - 1) // 2
        q, b = divmod(b, m)
        total += q * n
        y = a * n + b
        if y < m:
            return total
        n, b = divmod(y, m)
        m, a = a, m


def captured(n, numerator):
    h, length = parameters(n)
    radius, anchor = M * 10**(8*n), K * 10**(9*n)
    # Common denominator D for the rational input and the sqrt(2) surrogate.
    digits = len(str(anchor + radius))
    D = 10**(2*length + 2*digits + 4)
    root = isqrt(2*D*D)
    offset = numerator * (D // 10**length) - (anchor-radius)*root
    eps = D // 10**h
    def count(x):
        return (floor_sum(x, D, -root, offset + eps)
                - floor_sum(x, D, -root, offset - eps))
    total = count(2*radius+1)
    assert total in (0, 1)
    return bool(total)


def check(n):
    h, length = parameters(n)
    den = 10**length
    tail = isqrt(2*(10**n*den)**2) % den
    word = list(map(int, str(tail).zfill(length)))
    value = off_diagonal(word)
    hit = captured(n, value)
    assert hit or 7 in word[:(h+5+8)//9]
    # A rational input at the nearest grid point to the centre b=radius
    # must pass. This checks a positive instance independently of the word.
    z = K*10**(9*n) + M*10**(8*n)
    assert captured(n, isqrt(2*z*z*den*den) % den)
    return hit, word[0]


if __name__ == "__main__":
    for a in range(-13, 14):
        for b in range(-13, 14):
            for m in range(1, 8):
                assert floor_sum(19, m, a, b) == sum((a*i+b)//m for i in range(19))
    for n in range(1, 25):
        hit, digit = check(n)
        print(n, parameters(n)[1], "capture" if hit else "escape", digit)
