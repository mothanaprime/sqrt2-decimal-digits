"""Exact union of survivor intervals. No assumed prefix of sqrt(2) is required."""
from math import isqrt
from folded_quadratic_test import floor_sum, count

def merge(rows):
    out=[]
    for l,h in sorted(rows):
        if h<l:
            continue
        if out and l<=out[-1][1]+1:
            out[-1]=(out[-1][0],max(h,out[-1][1]))
        else:
            out.append((l,h))
    return out

def solutions(n,l,h,*,guarded=True):
    """Closed integer intervals for t=w/q inside [l,h], one row only."""
    T=10**n
    q=T**3
    A=isqrt(8*T*T)
    guard=(q+10**(n//2)-1)//10**(n//2) if guarded else 0
    l=max(l,guard)
    h=min(h,q-guard)
    if l>h: return
    err=5*T*q
    den=q*q
    # a=-1 turns at 1/2. Each branch has min at u, max at v.
    def branch(i,j,u,v):
        if i>j: return
        def possibilities(a,b):
            size=b-a+1
            return (size+floor_sum(size,den,-q*u,err-u*u-a*q*u)
                    +floor_sum(size,den,q*v,err+v*v+a*q*v))
        stack=[(i,j)]
        while stack:
            a,b=stack.pop()
            if not possibilities(a,b): continue
            if a!=b:
                mid=(a+b)//2
                stack.extend([(mid+1,b),(a,mid)])
                continue
            for c in range(-((err+v*v+a*q*v)//den),
                           (err-u*u-a*q*u)//den+1):
                # Complete the square, choosing the monotone side.
                high=a*a*den-4*c*den+4*err
                low=high-8*err
                if high<0: continue
                left=0 if low<=0 else isqrt(low-1)+1
                right=isqrt(high)
                if u>v or (u==v and 2*u+a*q<0):
                    left,right=-right,-left
                x=max(min(u,v),(left-a*q+1)//2)
                y=min(max(u,v),(right-a*q)//2)
                if x<=y: yield x,y
    yield from branch(0,A,l,h)
    yield from branch(-A,-2,h,l)
    if l<=q//2: yield from branch(-1,-1,min(h,q//2),l)
    if h>=q//2: yield from branch(-1,-1,max(l,q//2),h)

def step(n,rows,*,guarded=True):
    q=10**(3*n)
    def generate():
        for l,h in rows:
            for p in range(l//q,h//q+1):
                for i,j in solutions(n,max(0,l-p*q),min(q-1,h-p*q),guarded=guarded):
                    yield p*q+i,p*q+j
    return merge(generate())

def run(s,N,prefix='',*,guarded=True):
    assert 2<=s<=N and len(prefix)<=4*s
    scale=10**(4*s-len(prefix))
    p=int(prefix or '0')
    rows=[(p*scale,(p+1)*scale-1)]
    for n in range(s,N+1):
        if n>s:
            rows=[(10000*l,10000*h+9999) for l,h in rows]
        rows=step(n,rows,guarded=guarded)
        if not rows: break
    return rows

def project(rows,n):
    return merge((l//10**n,h//10**n) for l,h in rows)

def size(rows):
    return sum(h-l+1 for l,h in rows)

def audit_prefix(N=25):
    # This part uses no digits after position 24.
    from fractions import Fraction
    known=414213562373095048801688
    assert (10**24+known)**2 < 2*10**48 < (10**24+known+1)**2
    rows=[(known*10**8,(known+1)*10**8-1)]
    margins=[]
    for n in range(8,N+1):
        if n>8:
            rows=[(10000*l,10000*h+9999) for l,h in rows]
        q=10**(3*n)
        for l,h in rows:
            assert l//q==h//q
            margins.append((Fraction(min(l%q,q-h%q)*10**(n//2),q),n))
        rows=step(n,rows,guarded=False)
        if n in (14,15,25,100):
            words=[str(x)[24:] for l,h in rows for x in range(l,h+1)]
            common=[i+25 for i,z in enumerate(zip(*words)) if set(z)=={'7'}]
            print('raw',n,len(rows),len(words),min(w.count('7') for w in words),
                  max(w.count('7') for w in words),common,flush=True)
    print('minimum before filtering',min(margins),flush=True)
    assert min(margins)[0]>=2373
    return rows

def check():
    # Compare the entire constrained 2nd row to independent point counts.
    n=2
    q=10**6
    A=isqrt(80000)
    for l,h in [(99980,100220),(499800,500200),(899800,900100),
                (123456,135790),(414213,414213)]:
        expected=[w for w in range(l,h+1) if 100000<=w<=900000 and
                  count(w,q,-A,A,500)>0]
        assert merge(solutions(n,l,h))==merge((w,w) for w in expected)
    # Check both orientation branches on single-grid-point intervals.
    for w in range(100000,900001,7919):
        assert bool(list(solutions(n,w,w)))==bool(count(w,q,-A,A,500))
    # Independent scan of all slopes and constants for row 2 via binary search.
    def brute():
        for a in range(-A,A+1):
            for l,h in ([(100000,500000),(500000,900000)] if a==-1 else [(100000,900000)]):
                sign=1 if 2*l+a*q>=0 else -1
                def f(w): return sign*w*(w+a*q)
                def first(z):
                    i,j=l,h+1
                    while i<j:
                        k=(i+j)//2
                        if f(k)>=z: j=k
                        else: i=k+1
                    return i
                err=500*q
                for target in range(-((err-f(l))//(q*q)),(f(h)+err)//(q*q)+1):
                    yield first(target*q*q-err),first(target*q*q+err+1)-1
    assert merge(brute())==merge(solutions(2,0,999999))
    s=8
    N=80
    root=str(isqrt(2*10**(8*N)))[1:]
    for n in range(s,N+1):
        q=10**(3*n)
        w=int(root[n:4*n])
        assert min(w,q-w)*10**(n//2)>=q
    for end in [9,12,20,40,80]:
        rows=run(s,end,root[:4*s])
        assert any(l<=int(root[:4*end])<=h for l,h in rows)
        print(end,len(rows),size(rows),size(project(rows,end)))
    rows=audit_prefix()
    assert rows==run(8,25,root[:24])
    assert any(l<=int(root[:100])<=h for l,h in rows)
    seven=[str(x)[24:].count('7') for l,h in rows for x in range(l,h+1)]
    assert (len(rows),len(seven),min(seven))==(8,38,5)
    # Independently check row membership for every survivor via point floor sums.
    for l,h in rows:
        for x in range(l,h+1):
            for n in range(8,26):
                q=10**(3*n)
                w=int(str(x)[n:4*n])
                assert min(w,q-w)*10**(n//2)>=q
                assert count(w,q,-isqrt(8*10**(2*n)),isqrt(8*10**(2*n)),5*10**n)
    print('24 to 100:',root[:24],len(rows),len(seven),min(seven),max(seven))
    for d in '68':
        assert not run(s,N,root[:4*s].replace('7',d))

if __name__=='__main__':
    import argparse
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--unguarded',action='store_true',help='omit the distance test (may have exponential output)')
    ap.add_argument('--audit-end',type=int,help='repeat the prefix-only calculation to this row, at least 8')
    ap.add_argument('--start',type=int)
    ap.add_argument('--end',type=int)
    ap.add_argument('--prefix',default='')
    args=ap.parse_args()
    import sys
    if hasattr(sys,'set_int_max_str_digits') and args.end:
        sys.set_int_max_str_digits(max(4300,4*args.end+20))
    if args.audit_end is not None:
        assert args.audit_end>=8
        audit_prefix(args.audit_end)
    elif args.start is None:
        check()
    else:
        for l,h in run(args.start,args.end,args.prefix,guarded=not args.unguarded):
            print(str(l).zfill(4*args.end),str(h).zfill(4*args.end))
