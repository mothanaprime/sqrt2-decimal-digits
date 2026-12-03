"""Recurrent states of the direct digit/indicator graph, using only integers."""
from math import gcd

def graph(p,q):
    # c=qE-px.  -p <= c <= max(0,(q-7p)/9).
    hi=max(0,(q-7*p)//9)
    return {c:[(d,t) for d in range(10) if -p <= (t:=10*c+p*d-q*(d==7)) <= hi] for c in range(-p,hi+1)}

def scc(g):
    # Iterative Kosaraju
    rev={v:[] for v in g}
    for v,row in g.items():
        for _,u in row: rev[u].append(v)
    seen=set()
    order=[]
    for v in g:
        todo=[(v,False)]
        while todo:
            w,post=todo.pop()
            if post: order.append(w);continue
            if w in seen:continue
            seen.add(w)
            todo.append((w,True))
            todo.extend((u,False) for _,u in g[w])
    seen.clear()
    for v in reversed(order):
        if v in seen:continue
        a=set()
        todo=[v]
        while todo:
            w=todo.pop()
            if w in a or w in seen:continue
            a.add(w)
            todo.extend(rev[w])
        seen.update(a)
        yield a

def branches(p,q):
    g=graph(p,q)
    for a in scc(g):
        h={v:[(d,u) for d,u in g[v] if u in a] for v in a}
        if any(len(row)>=2 for row in h.values()):
            yield h

def search(q):
    return {p:b for p in range(1,2*q) if gcd(p,q)==1 and (b:=list(branches(p,q)))}

def report():
    for q in [1,2,4,5,8,16,25,32,64,125,128,256]:
        a=search(q)
        print(q,len(a),list(a)[:30],flush=True)
        if q<=25:
            for p,b in a.items():print(p,b[:2])

def independent(p,q):
    # Reverse-coordinate state y=px-qE; transitive closure using bitsets.
    lo=min(0,-q)
    n=p-lo+1
    rows=[]
    for y in range(lo,p+1):
        rows.append([10*y-p*d+q*(d==7)-lo for d in range(10)
                     if lo<=10*y-p*d+q*(d==7)<=p])
    reach=[(1<<i)|sum(1<<j for j in set(row)) for i,row in enumerate(rows)]
    for j in range(n):
        for i in range(n):
            if reach[i]>>j&1:
                reach[i]|=reach[j]
    return any(sum((reach[j]>>i)&1 for j in row)>1 for i,row in enumerate(rows))

def audit():
    for q in (1,2,4,5,8,16,25,32,64):
        assert set(search(q))=={p for p in range(1,2*q)
                               if gcd(p,q)==1 and independent(p,q)}
    assert list(search(16))==[13]
    for word in ('615384','7384'):
        c=-8
        for d in map(int,word):
            c=10*c+13*d-16*(d==7)
        assert c==-8
    # Entropy constants without floating point.
    assert 16**1000>2**90*15**1000
    assert 8**100>2**19*7**100
    assert 20**20*3**19 < 2**38*19**19  # h2(1/20)+(19/20)log2(3)<1.9
    assert 4**100 < 2**90*3**75  # h2(1/4)<0.9
    print('Independent graph, loop and entropy checks passed.')

if __name__=='__main__':
    report()
    audit()
