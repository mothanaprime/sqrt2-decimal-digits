"""Check the integer local rule and real paired prefix states."""
from carry_shift_order import stream

def local():
    candidates=[]
    for a in range(-8,9):
        for b in range(-10,11):
            q=10*a-b
            if abs(q)>10:continue
            if any(abs(100*q+10*i-j)<=10 for i in range(-8,9) for j in range(-9,10)):
                candidates.append((a,b))
    assert candidates==[(-1,-10),(0,0),(1,10)]
    print('second width 10 admits',candidates)

def actual(n=10000):
    blocks=[]; counts=[]
    for s,h in enumerate((5,21)):
        _,a=stream(s,20,n)
        g,b=stream(s,24,n)
        _,c=stream(s,28,n)
        E=[x-2*y+z-32*(1-99*i) for i,(x,y,z) in enumerate(zip(a,b,c))]
        W=[{0:0,40:-1,43:1}[(v//99)%99] for v in E]
        assert W[:h+2]==[0]*h+[1,0]
        g[0]+=24
        blocks.append([i//99 for i in g])
        counts.append(sum(abs(v)>=98010 for v in E))
    # 10p0 - p1 = floor((24/11)100^j)+d_j.  d_j lives in [-9,1].
    d=10*blocks[0][0]-blocks[1][0]-2
    assert -9<=d<=1
    states={d}
    for a,b in zip(blocks[0][1:],blocks[1][1:]):
        d=100*d+10*a-b-18
        assert -9<=d<=1
        states.add(d)
    print('rows',n,'states',sorted(states),'above or at 98010',counts)
    return counts

def extra():
    for U,V in [(20251,20222),(20085,20388)]:
        # v -> v+5 moves every solution to (u+7,v+5).
        choice=min((u+v-U-V,u,v) for v in range(V,V+5)
                   for u in range(7*v//5,7*v//5+2)
                   if u>=U and abs(7*v-5*u)<=1)
        print('conditional extra, total upper, total lower',choice)
if __name__=='__main__':
    local();actual();extra()
