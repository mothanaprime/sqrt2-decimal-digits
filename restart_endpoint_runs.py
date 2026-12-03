"""Uniform conflict certificates for .7 b^k a u, b=0 or 9, k>=2, a!=b."""
from functools import lru_cache
from collections import Counter

LIVE = [j for j in range(101) if j not in range(71,80)]
IDX = {j:i for i,j in enumerate(LIVE)}
# Every live cell accepts a terminating no-7 tail, no dead cell can accept one.
s = {0}
for _ in range(4):
    s = {(101*d+j)//10 for j in s for d in range(10) if d!=7}
assert s==set(LIVE)

def bits(labels):
    return sum(1<<r for r in labels)
def turn(mask,h):
    return bits(pow(10,h%4,101)*r%101 for r in range(1,101) if mask>>r&1)

OBS = [bits(r for r in range(1,101) if 707<=(i+10*r)%1010<808) for i in range(1010)]
ROWS = [[(IDX[(101*d+j)//10],101*d+j) for d in range(10) if d!=7] for j in LIVE]
START = (0,)*len(LIVE),(True,)*len(LIVE)

@lru_cache(None)
def step(state,observed,erase):
    if state is None:
        return None
    cost,good = state
    diff = [bool((observed^z)&~erase) for z in OBS]
    pairs = [min((cost[j]+diff[i],not good[j]) for j,i in row) for row in ROWS]
    gain = min(c for c,_ in pairs)
    keep = tuple(c==gain and not lost for c,lost in pairs)
    if any(keep):
        return tuple(c-gain for c,_ in pairs),keep
    return None

def read(state,seq,erase):
    for i in seq:
        state = step(state,OBS[i],erase)
        erase = turn(erase,1)
    return state,erase

def cells(word,y):
    seq = []
    for d in reversed(word):
        i = 101*int(d)+y
        seq.append(i)
        y = i//10
    return seq[::-1]

@lru_cache(None)
def prefixes(b,k,erase):
    # k>=3. The leading column is 707 or 807. Each of the first
    # k-3 background columns has at least four background digits.
    lead,rep = (707,0) if b=='0' else (807,1009)
    z = read(START,[lead]+[rep]*(k-3),erase)
    seen = []
    while z not in seen:
        seen.append(z)
        z = read(z[0],[rep]*4,z[1])
    return seen

def fails(b,k,a,y,erase=0):
    if k==2:
        return read(START,cells('7'+b*k+a,y),erase)[0] is not None
    suffix = cells(b*3+a,y)
    return any(read(st,suffix,m)[0] is not None for st,m in prefixes(b,k,erase))

def main():
    for k in range(2,7):
        counts=Counter()
        for b in '09':
            for a in range(10):
                if str(a)==b:continue
                for y in range(101):
                    missed=fails(b,k,str(a),y)
                    if a==7 and ((b=='0' and 63<=y<=92) or (b=='9' and 3<=y<=82)):
                        # Next true 7 has a non-7 predecessor and its tail
                        # lies in the independent three-column test region.
                        assert missed and 10*y>=17 and 10*(y+1)<=998
                        counts['next']+=1
                        continue
                    if b=='0' and 1<=a<=6 and 77-a<=y<=79-a:
                        i=63-10*a
                        erase=turn(bits([i,i+10]),-k-1)
                    elif b=='9' and a==8 and 72<=y<=79:
                        erase=turn(bits([83,93]),-k-1)
                    elif k==2 and b=='0' and a==9 and y>=91:
                        erase=bits([10])
                    elif k==2 and b=='9' and a==0 and y<=9:
                        erase=bits([91])
                    else:
                        assert not missed,(b,k,a,y)
                        counts['full']+=1
                        continue
                    assert missed and not fails(b,k,str(a),y,erase),(b,k,a,y)
                    counts['delete']+=1
        print(k,counts)
    print('max distinct transient + cyclic prefix states',max(len(prefixes(b,k,m)) for b in '09' for k in range(3,7) for m in [0]+[turn(bits([r,r+10]),-k-1) for r in [3,13,23,33,43,53,83]]))

if __name__=='__main__':main()
