"""Elementary rational bounds for the two lattice sums and reference scales."""
from collections import Counter
from fractions import Fraction as F
from math import comb, factorial, isqrt

if not __debug__:
    raise SystemExit('Enable Python assertions.')

def floor(v):
    return v.numerator//v.denominator

def ceil(v):
    return -floor(-v)

def decimal(k,places):
    assert type(k) is int
    if k<0:
        return '-'+decimal(-k,places)
    q,r = divmod(k,10**places)
    return f'{q}.{r:0{places}d}' if places else str(k)

def bounds(lo,hi,places):
    assert lo<=hi
    return (decimal(floor(lo*10**places),places),decimal(ceil(hi*10**places),places))

def bernoulli(p):
    nums = [F(1)]
    for n in range(1,p+1):
        nums.append(-sum(comb(n+1,j)*nums[j] for j in range(n))/(n+1))
    return nums

def progression(a,h,s,K=100,J=12):
    """Sum (a+hn)^(-s) for n>=0 by Euler--Maclaurin with explicit remainder."""
    assert h>0 and a>0 and s>=2 and K>0 and J>=1
    B = bernoulli(2*J)
    x = a+h*K
    partial = sum(F(1,(a+h*i)**s) for i in range(K))
    partial += F(1,h*(s-1)*x**(s-1))+F(1,2*x**s)
    for j in range(1,J+1):
        k = 2*j
        c = F(factorial(s+k-2)*h**(k-1),factorial(s-1)*factorial(k)*x**(s+k-1))
        partial += B[k]*c
    error = c*sum(abs(B[j])*comb(k,j) for j in range(k+1))
    return partial-error,partial+error

def epstein(s):
    z,w = progression(1,1,s)
    a,b = progression(1,3,s)
    c,d = progression(2,3,s)
    assert z>0 and a>d
    return 6*z*(a-d),6*w*(b-c)

PLACES = 30
U = 10**PLACES
RT = isqrt(3*U*U)
ROOT3 = F(RT,U),F(RT+1,U)
A0 = F('0.990193636287355187')
A1 = A0+F(1,10**18)
ALPHA = 1060911640402089195039944766321  # lower endpoint in units 1/U
C0,C1 = F(ALPHA,U),F(ALPHA+1,U)

def check_scales():
    a,b = epstein(3)
    c,d = epstein(6)
    assert C0<a/d<b/c<C1
    assert A0**6*C1<1<A1**6*C0
    e,f = -b**2/(2*c),-a**2/(2*d)
    assert F('-3.382123478611066302')<e<f<F('-3.382123478611066301')
    print('Z6, Z12, alpha, a*, e*')
    for v in [(a,b),(c,d),(C0,C1),(A0,A1),(e,f)]:
        print(*bounds(*v,18))
    return (a,b),(c,d)

def square_256():
    counts = Counter(i*i+i*j+j*j for i in range(-256,257) for j in range(-256,257))
    assert counts.pop(0)==1
    def power(k):
        s = sum((m*U)//(i**k) for i,m in counts.items())
        return F(s,U),F(s+len(counts),U)
    a,b = power(3)
    c,d = power(6)
    assert F('0.99019363629989')**6<c/b<d/a<F('0.99019363629991')**6
    return a/d,b/c

def machin():
    def atan(k):
        s = sum(F((-1)**i,(2*i+1)*k**(2*i+1)) for i in range(32))
        return s,s+F(1,65*k**65)
    a,b = atan(5)
    c,d = atan(239)
    return 16*a-4*d,16*b-4*c

if __name__=='__main__':
    check_scales()
    print('truncated alpha',*bounds(*square_256(),20))
    print('pi',*bounds(*machin(),25))
