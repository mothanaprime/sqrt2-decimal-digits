"""Exact rational collision test. Only the independent check reads sqrt(2) digits."""
from math import isqrt

def experiment(start, count, length):
    # A finite stress test with more denominators than the asymptotic theorem needs.
    t10 = 10**start
    p,q = 1,0
    u_count=v_count=same=next_one=actual=found=0
    first=None
    missed=[]
    for t in range(start,start+count):
        while 2*(p*p+2*q*q)-1 < 25*t10:
            p,q=3*p+4*q,2*p+3*q
        a,b=p,q
        prev=False
        seen=False
        for i in range(length):
            assert b>1 and a*a-2*b*b==1
            # Direct modular inverses and conjugate formulas agree.
            m=t10//2
            u=m*a%b
            v=t10*b%a
            assert u==m*pow(a,-1,b)%b and v==(-m*pow(b,-1,a))%a
            left=7*b<=20*u<8*b
            right=(20*v-7*a)*a*a*b>=10*t10 and 20*v<8*a
            u_count+=left
            v_count+=right
            next_one+=prev and right
            prev=left
            if left and right:
                same+=1
                seen=True
                if first is None:
                    first=(t,i,10**6*u//b,10**6*v//a)
            a,b=3*a-4*b,3*b-2*a
        seven=isqrt(2*(10*t10)**2)%10==7
        assert not seen or seven
        actual+=seven
        found+=seen
        if seven and not seen: missed.append(t+1)
        t10*=10
    print('start,count,length',start,count,length)
    print('U,V,same,next',u_count,v_count,same,next_one)
    print('true,found,missed',actual,found,missed[:12])
    print('first (t,i,floor(1e6 U),floor(1e6 V))',first)

if __name__=='__main__':
    experiment(256,1000,48)
