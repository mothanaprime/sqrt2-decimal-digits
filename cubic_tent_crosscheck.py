"""Independent check by evaluating the full cubic and subtracting its diagonal."""
from cubic_off_diagonal import P,D
from digit_residue_states import digits

def form(v):
    return sum(w*v[i]*v[j]*v[k] for (i,j,k),w in P.items())

def tent(x,t):
    return max(0,min(9*x-6*t,8*t-9*x))

def check():
    # Four points inside each cell. Both sides are cubic or lower on that cell.
    t=180*9
    for i in range(180):
        for u in (0,1,4,8):
            x=9*i+u
            v=[t,2*x%t]+[(x+j*(t//9))%t for j in (1,2,3)]
            assert form([9]+[10*a//t for a in v[1:]])==D*(10*x//t==7)
            assert 729*form(v)==D*tent(x,t)*t*t
    # Each normalized input differs by at most 10^-10, in [0,1].
    # The deleted diagonal has tail bounded by 729*10^-30/(1-10^-3).
    assert sum(map(abs,P.values()))<2*D
    assert (729*6+5)*10**20*999+729000 < 10**24*999

def sample(n=100000):
    # A certified prefix of x pins down every needed auxiliary block.
    d=digits(n+50)
    t=10**10
    w=10**40
    out=[]
    for i in range(n+2):
        a=int(''.join(map(str,d[i+1:i+41])))
        rows=[]
        for m,r in ((2,0),(1,1),(1,2),(1,3)):
            lo=(9*m*a+r*w)*t//(9*w)
            hi=((9*m*(a+1)+r*w)*t-1)//(9*w)
            assert lo==hi
            rows.append(lo%t)
        full=729*form([t-1]+rows)
        diag=729*D*sum(1000**(9-j) for j in range(10) if d[i+1+j]==7)
        z=rows[0]
        out.append(all(abs(2*(full-diag)-D*t*t*tent(z+e*t,2*t))*1250>2*D*t**3
                       for e in (0,1)))
    assert all(not v or d[i+1]==7 for i,v in enumerate(out))
    missed=[i for i in range(n) if d[i+1]==7 and not out[i]]
    assert all(out[i+2] for i in missed)
    print(n,sum(out[:n]),len(missed),[i+1 for i in missed])

if __name__=='__main__':
    check()
    sample()
