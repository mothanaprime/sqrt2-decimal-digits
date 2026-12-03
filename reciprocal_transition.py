"""Integer-only common word lengths."""
from math import isqrt

def sample(n, shift, C=4):
    t = 10**n
    D = isqrt(2*t*t)+shift
    m = 2*n
    scale = 10**m
    root = isqrt(2*10**(2*(C*n+m)))
    true = [str(root//10**(C*n-j)%scale).zfill(m) for j in range(C*n+1)]
    def lcp(a,b):
        for i,(u,v) in enumerate(zip(a,b)):
            if u!=v:
                return i
        raise ValueError("increase m")
    off=late=dev=0
    rem=pow(10,2*n+1,D)
    for i in range(2*n+1,C*n+1):
        word=str(rem*scale//D).zfill(m)
        lengths=[lcp(word,x) for x in true]
        if i>=3*n:
            late=max(late,max(lengths))
        else:
            a=lengths.pop(i-n)
            dev=max(dev,abs(a-(3*n-i)))
            off=max(off,max(lengths))
        rem=10*rem%D
    return dev,off,late

if __name__=='__main__':
    print('n shift max-deviation max-other-before max-all-after')
    for n in (10,25,50,100):
        for c in (0,-1,17):
            print(n,c,*sample(n,c))
