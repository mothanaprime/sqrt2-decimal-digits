"""Certify four circular convolution bounds, using the project's integer FFT."""
from math import isqrt
from carry_half_counts import signs
from carry_reset_innovation import A,Q,fft

def check():
    assert Q==2**20 and A==2**100
    w=signs(2_000_000)
    assert (w.count(1),w.count(-1))==(99800,100178)
    for i,cap in zip(range(0,len(w),500_000),(812,889,817,879)):
        a=[A*x for x in w[i:i+500_000]]+[0]*(Q-500_000)
        b=max(x*x+y*y for x,y in fft(a))
        print(i, isqrt(b)//A+2,flush=True)
        assert b < ((cap-1)*A)**2

if __name__=='__main__':
    check()
