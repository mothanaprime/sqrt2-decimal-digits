"""Certify rational recurrence orders on even prefixes by modular determinants."""
from math import isqrt
from carry_reset_mirror import direct
from carry_reset_decode import half_pair

P = 1000003

def determinant(seq, n):
    a = [[v % P for v in seq[i:i+n]] for i in range(n)]
    d = 1
    for j in range(n):
        k = next((k for k in range(j,n) if a[k][j]), None)
        if k is None:
            return 0
        if k != j:
            a[j],a[k] = a[k],a[j]
            d = -d
        d = d*a[j][j] % P
        inv = pow(a[j][j], -1, P)
        row = a[j][j+1:]
        for i in range(j+1,n):
            r = a[i][j]*inv % P
            if r:
                a[i][j+1:] = [(u-r*v) % P for u,v in zip(a[i][j+1:],row)]
    return d

def main():
    assert all(P % k for k in range(2,isqrt(P)+1))
    sizes = (64,128,256,512)
    N = max(sizes)
    a = [isqrt(800*100**j) for j in range(N)]
    _,l = direct(a,5)
    _,r = direct([-v-1 for v in a],15)
    w = [int(v%20 == 14)-int(v%20 == 15) for v in a]
    # For H=1-z integrate modulo 800 before applying the three-entry decoder.
    mix = [x-y for x,y in zip(l,[0]+r[:-1])]
    recovered = []
    for x in mix:
        recovered.append((x+(recovered[-1] if recovered else 0))%800)
    assert recovered == [v%800 for v in l]
    for j in range(2,N,2):
        assert half_pair(recovered[j-1:j+2]) == (abs(w[j//2]),w[j],w[j+1])
    for n in sizes:
        ds = [determinant(s,n//2) for s in (l,r,mix)]
        print(n,*ds)
        assert all(ds)

if __name__ == '__main__':
    main()
