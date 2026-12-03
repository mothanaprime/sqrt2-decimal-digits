"""Decode signed decimal 7 history from one late window of the reset L.

The decoder gets only the window, its zero-based start, and the known
quadratic multiplier. The generator and validation oracle are separate.
"""
from math import gcd, isqrt


def half_pair(values):
    """Three entries L[j-1:j+2], j even >= 2. Return S[j/2], W[j], W[j+1]."""
    if len(values) != 3:
        raise ValueError("need three entries")
    diffs = [y-x for x,y in zip(values,values[1:])]
    s = [(-d//40)%5 for d in diffs]
    bits = [(d//80)%2 for d in diffs]
    if max(s)>1 or any(d%80 for d in diffs):
        raise ValueError("invalid mask")
    # If both are 7, the first cannot be a lower-half 7.
    bit = bits[1] if s == [1,0] else bits[0]
    w = [2*(v^bit)-hit for v,hit in zip(bits,s)]
    if list(map(abs,w)) != s:
        raise ValueError("inconsistent pair")
    return bit, *w


def stop_for(n):
    a = n+2+(n%2)
    return 2*a+20+2*len(str(a+1))


def recover(n, late):
    a = n+2+(n%2)
    b = n+len(late)
    if n < 0 or b%2 or b < stop_for(n):
        raise ValueError("need an even exclusive stop at least stop_for(n)")
    tail = []
    half = []
    for j in range(a,b,2):
        bit,x,y = half_pair(late[j-n-1:j-n+2])
        half.append(bit)
        tail.extend((x,y))

    # A Pell denominator converts the one unknown integer into a congruence.
    p,q = 1,1
    while q < 10**(a+6):
        p,q = p+2*q,p+q
    scale = 10**(b-a)
    target = 0
    for val,w in zip(late[a-n:],tail):
        target = 10*target+q*val-800*p*w
    residue = (10*target+scale//2)//scale
    g = gcd(8000*p,q)
    if residue%g:
        raise ValueError("incompatible Pell residue")
    modulus = q//g
    lo = (residue//g)*pow(8000*p//g,-1,modulus)%modulus
    if 2*lo > modulus:
        lo -= modulus
    early = []
    for _ in range(a):
        w = {0:0,1:1,9:-1}[lo%10]
        early.append(w)
        lo = (lo-w)//10
    out = early[::-1]+tail
    if lo or list(map(abs,out[a//2:b//2])) != half:
        raise ValueError("incompatible history")
    return out


def check():
    from carry_reset_mirror import direct
    starts = (0,1,2,5,19,50,99,200,401,500)
    length = stop_for(max(starts))
    exact = [isqrt(800*100**j) for j in range(length)]
    oracle = [int(t%20 == 14)-int(t%20 == 15) for t in exact]
    _, data = direct(exact,5)
    for j in range(2,length,2):
        assert half_pair(data[j-1:j+2]) == (abs(oracle[j//2]),*oracle[j:j+2])
    for n in starts:
        b = stop_for(n)
        got = recover(n,data[n:b])
        assert got == oracle[:b]
        print(n,b,sum(map(abs,got[:n])),sum(map(abs,got)))


if __name__ == '__main__':
    check()
