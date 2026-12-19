"""All-direction one-layer improvement by a rational interval cover of the sector."""
from fractions import Fraction as F
from collections import Counter
from math import isqrt

from exact import ALPHA,U,ROOT3,C0,C1,bounds

if not __debug__:
    raise SystemExit("Enable assertions.")

# Before and after energy differences in units Q^-1. No transcendental evaluations.
Q=10**12
T=93*Q//20000
t=F(T,Q)
R=12
delta=F(13,10000)
assert t==F(93,20000) and (1+t)**6<C0<C1<3**3 and 1-t>F('0.855')
assert R>=2 and Q%20000==0
bhi=ROOT3[1]/2
tail=12*C1*t*F(4,5)/(R-F(1,2))**5

def square(n,x):
    """Squared distance after the outward move times Q^2."""
    return n*Q**2+2*T*x+T*T

def binomial(a,N,upper=False):
    """V(sqrt(N/Q^2)) + 1 with alpha = a/U."""
    d=U*N**3
    v=(a*Q**6-d)**2*Q
    return -((-v)//(d*d)) if upper else v//(d*d)

def pairs():
    values=[]
    for j in range(2*R+1):
        for i in range(1 if j==0 else -2*R,2*R+1):
            n=i*i+i*j+j*j
            if n>R*R:
                continue
            assert n==1 or n>=3
            old=binomial(ALPHA+(n>1),n*Q*Q)
            values.append((2*i+j,j,n,old))
    return values

def sector(a,z,den,points):
    # The slope variable u ranges over [a/den,z/den] in [0,1].
    assert 0<=a<z<=den
    # cos(theta) = sqrt(3/(3+u^2)), theta in [0,pi/6].
    c0=isqrt((3*den**2*Q**2)//(3*den**2+z*z))
    c1=min(Q,isqrt((3*den**2*Q**2)//(3*den**2+a*a))+1)
    h0=c0*(den+a)//(2*den)
    h1=min(Q,-(-c1*(den+z)//(2*den)))
    S=0
    for c,j,n,old in points:
        lo=c*den+j*a
        hi=c*den+j*z
        if n==1:
            x=c0*max(0,lo,-hi)//(2*den)
            w=min(x,h0)
            aext=ALPHA+1
            assert 0<=x<=Q
        else:
            x=-(-c1*max(abs(lo),abs(hi))//(2*den))
            w=min(x,h1)
            aext=ALPHA
        inc=binomial(aext,square(n,x),True)-old
        # The true increment at the chosen endpoint has fixed sign.
        # A nonnegative rounded upper bound on a negative number is also usable.
        assert inc>=0 or n==1
        S+=inc*w
    return F(S,Q*Q)

def verify():
    v=pairs()
    stack=[(0,1)]
    hist=Counter()
    worst=None
    while stack:
        a,d=stack.pop()
        up=sector(a,a+1,d,v)
        if up+tail+bhi*delta<=0:
            hist[d]+=1
            if worst is None or up>worst:
                worst=up
        else:
            assert d<2**18,(a,d,up)
            stack.extend([(2*a,2*d),(2*a+1,2*d)])
    assert sum(F(c,d) for d,c in hist.items())==1
    saving=-(worst+tail)/bhi
    assert saving>delta and len(v)==258 and sum(hist.values())==564 and max(hist)==2048
    assert tail<F("0.000000236")
    print('sector certificate',len(v),'pairs,',sum(hist.values()),'intervals,',sorted(hist.items()))
    print('before division, omitted part <=',bounds(tail,tail,13)[1])
    print('uniform gain >',bounds(saving,saving,12)[0])
    return hist

if __name__=='__main__':
    verify()
