"""Rational proofs for changing the origins of swept-area coordinates."""
from fractions import Fraction as F
from math import comb
import sympy as sy
from exact import machin,ROOT3

if not __debug__:
    raise SystemExit('Enable assertions.')

x=sy.Symbol('x')
r=sy.Rational
pi0,pi1=machin()
b0,b1=(t/2 for t in ROOT3)
P0,P1=pi0/3,pi1/3
c=F('0.162')
h=F('0.000893')
z=h/c
s=F('0.15')

def bern(p,l,u):
    a=sy.Poly(p,x,domain='QQ')
    n=a.degree()
    # Compose with l+(u-l)y, then convert the monomials to Bernstein basis.
    q=[F(a.nth(j)) for j in range(n+1)]
    coeff=[sum(q[j]*comb(j,k)*l**(j-k) for j in range(k,n+1))*(u-l)**k for k in range(n+1)]
    return [sum(coeff[k]*F(comb(j,k),comb(n,k)) for k in range(j+1)) for j in range(n+1)]

def positive(p,l,u,depth=0):
    a=bern(p,l,u)
    if min(a)>=0:
        assert max(a)>0
        return 1,len(a)
    assert depth<24,(l,u)
    m=(l+u)/2
    b=positive(p,l,m,depth+1)
    d=positive(p,m,u,depth+1)
    return b[0]+d[0],b[1]+d[1]

def base():
    assert c-61*h>1/b0-P0
    assert P0>F('1.047') and P1<F('1.048') and P1*b1<F('.907')
    assert b1<F('.8661') and b0>F('.866')
    assert P1/4<F('.262') and b1*(P1+c)<F('1.048')
    assert P1/(4*b0)<F('1/3') and c<F('1/3')
    assert b0*P0**2/2>F('.4748') and P1**3/4<F('.2872')
    assert (F(3,4)-F('.92')/12)*P1**4<F('.81')
    assert (1-F('.158')/2)*(1-F('.158')**2/30)>F('.92')
    assert pi0/6>F('.5235') and pi1**3/36<F('.862')
    assert F('.5235')-F('.862')*s*s>F('.5')
    assert F(9,52)-F('1.43435433')/12>F('0.05354')
    assert b1*F('1.048')**2*F('.15')/(2*F('.84'))<F('.086')
    assert P0/4-3*c/4>F('.14')
    assert F('.262')**2*s/(2*F('.7'))<F('.008')
    assert 2*F('.34')*(F('.42')-F('.008'))>F('.28')
    for l,u,a in ((F(0),s,r(0)),(z,s,r(c)*x-r(h))):
        w=r('.907')*x+r('.8661')*a
        d=w*(r(1,2)-3*w/8-w**2/6)
        lower=(r('.5235')*x-r('.862')*x**3)**2
        assert F('.907')*s+F('.8661')*c*s<F('.158')
        p=r('.4748')*x**2*(r('1.047')*x+a)-3*a**2/4-r('.2872')*x**3*(r('1.048')*x+a)-r('.81')*x**4
        print('small',a,'negative angle',positive(lower-d*d-a*a,l,u),
              'positive angle',positive(p,l,u))
    assert F('3.14159')<pi0

def large(l,u,v,w,depth=0):
    # x in [l,u], v_arg in [v,w]. The last radial bound is increasing.
    if v>F('1.048')*u:
        return 1
    d=w*(F(1,2)-3*w/8-w*w/6)
    a=max(c*u,F('.262')*u-F('.866')*(v*v/2-v**3/3))
    t=F('3.14159')*l
    g=(t-t**3/6+t**5/120-t**7/5040)/6
    if d*d+a*a < g*g:
        return 1
    assert depth<30,(l,u,v,w)
    if u-l>w-v:
        m=(l+u)/2
        return large(l,m,v,w,depth+1)+large(m,u,v,w,depth+1)
    m=(v+w)/2
    return large(l,u,v,m,depth+1)+large(l,u,m,w,depth+1)

def obstruction():
    x0=F(1,62)
    l,u=P0*x0,P1*x0
    d=l*l/2-l**4/24
    assert (P1+pi1/6)*x0<F('.026')
    assert u*u/4+b1*u<x0
    assert 2*d*(1-x0/2)+x0**2-2*b1*x0*(u-u**3/6+u**5/120) > ((pi1*x0-(pi1*x0)**3/6+(pi1*x0)**5/120)/6)**2
    assert -62*F('.026')>-5
    print('62 equally spaced hexagons obstruct simultaneous origins')

if __name__=='__main__':
    base()
    print('large terminal boxes',large(s,F(1,2),F(0),F(1,2)))
    obstruction()
