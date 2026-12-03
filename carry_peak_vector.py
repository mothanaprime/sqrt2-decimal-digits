"""Joint squared Fourier samples for the first four signed half-million blocks."""
from math import isqrt
from carry_half_counts import signs
from carry_reset_innovation import A, Q, fft


def check():
    assert Q == 2**20 and A == 2**100
    w = signs(2_000_000)
    assert (w.count(1), w.count(-1)) == (99800, 100178)
    energy = [0]*Q
    for i in range(0, len(w), 500_000):
        a = [A*x for x in w[i:i+500_000]]+[0]*(Q-500_000)
        for j,(x,y) in enumerate(fft(a)):
            energy[j] += x*x+y*y
        print(i, isqrt(max(energy))//A+3, flush=True)
    assert isqrt(max(energy))//A+3 <= 1074
    assert (71856000-68475200)**2*10*(Q-499999) > (800*9*1074)**2*Q
    print('maximizer', energy.index(max(energy)))


if __name__ == '__main__':
    check()
