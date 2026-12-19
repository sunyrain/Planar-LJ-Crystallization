"""Finite hexagons and infinite edge limits. All acceptance tests are rational."""
from collections import Counter
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import sys

from exact import ALPHA,C0,C1,RT,ROOT3,U,bounds,ceil,floor,check_scales,square_256

if not __debug__:
    raise SystemExit('Enable Python assertions.')

BASE = Path(__file__).resolve().parents[1]
A = (ALPHA,ALPHA+1)
SHELLS = (*range(2,41),48,64,96,128)
T = F(3,800)
DEN = 800**2*U

def count(m):
    return 1+3*m*(m+1)

def metric(i,j):
    return i*i+i*j+j*j

def tri(t):
    return (t+2)*(t+1)//2 if t>=0 else 0

def overlap(m,u,v):
    assert u>=0 and v>=0 and u+v<=2*m
    a,b = 2*m+1-u,2*m+1-v
    return a*b-2*(tri(m-1)-tri(m-1-a)-tri(m-1-b)+tri(m-1-a-b))

def shells(m):
    c = Counter()
    for h in range(1,2*m+1):
        for i in range(h):
            j = h-i
            n = overlap(m,i,j)
            assert n>=0
            c[metric(i,j)] += 3*n
    assert sum(c.values())==count(m)*(count(m)-1)//2
    return c

def dilation(c,a):
    def coeff(k):
        l,r = a[0]**k,a[1]**k
        s = U**(2-k)
        lo = sum(l*s*m//(q**(3*k)) for q,m in c.items())
        hi = sum(-((-r*s*m)//(q**(3*k))) for q,m in c.items())
        return F(lo,U**2),F(hi,U**2)
    x,y = coeff(2)
    v,w = coeff(1)
    assert x>w
    return (x-2*w,y-2*v),((x-w)**2/y,(y-v)**2/x)

def segments(m,j):
    # Inclusive horizontal runs (k0,k1,p,r), target normal (sqrt(3)*p/2,r/2).
    a,b = -m+max(0,-j),m-max(0,j)
    if j==0:
        yield a,b,0,0
    elif abs(j)==m:
        yield a,a,0,0
        yield b,b,0,0
        yield a+1,b-1,0,2 if j>0 else -2
    else:
        yield a,a,-1,1 if j>0 else -1
        yield b,b,1,1 if j>0 else -1
        yield a+1,b-1,0,0

def edge_pairs(m):
    # (q,k,l) means squared distance q + sqrt(3)*k*t + l*t^2.
    c = Counter()
    for j in range(-m,m+1):
        v = m-j
        for a,b,p,r in segments(m,j):
            if r==2:
                continue
            w = 6 if (p,r)==(0,0) else 3
            assert (2-r-p)%2==0 and (3*p*p+(2-r)**2)%4==0
            for u in range(1-m-b,-a):
                mult = min(-1,b+u)-max(1-m,a+u)+1
                assert mult>0
                q = metric(u,v)
                k = -p*u+(2-r-p)*v//2
                l = (3*p*p+(2-r)**2)//4
                assert q>0 and k>=0
                c[q,k,l] += w*mult
    n,d = count(m),6*(m-1)
    assert sum(c.values())==d*(n-d)+15*(m-1)**2
    return c

def pair(q,k,l,a):
    # Interval for U^2 times the potential at the target distance.
    x = q*DEN+9*l*U+3*800*k*RT
    lo,hi = x+min(0,2400*k),x+max(0,2400*k)
    assert lo>0
    u = a[0]*DEN**3//hi**3-U
    v = -((-a[1]*DEN**3)//lo**3)-U
    x,y = u*u,v*v
    return (0 if u<=0<=v else min(x,y))-U*U,max(x,y)-U*U

def change(c,sgn,a=A):
    lo = hi = 0
    for (q,k,l),m in c.items():
        x,y = pair(q,0,0,a)
        u,v = pair(q,sgn*k,l,a)
        lo += m*(x-v)
        hi += m*(y-u)
    return F(lo,U**2),F(hi,U**2)

def brute(m):
    # Independent finite-coordinate enumeration for cross-checks.
    pts = {}
    for i in range(-m,m+1):
        for j in range(-m,m+1):
            if abs(i+j)>m:
                continue
            act = [(p,r) for test,p,r in ((j,0,2),(-j,0,-2),(i,1,-1),
                   (-i,-1,1),(i+j,1,1),(-i-j,-1,-1)) if test==m]
            pts[i,j] = act[0] if len(act)==1 else (0,0)
    sc,edge = Counter(),Counter()
    for (i,j),(p,r) in pts.items():
        for (a,b),(e,f) in pts.items():
            if (a,b)>=(i,j):
                continue
            u,v = i-a,j-b
            q = metric(u,v)
            sc[q] += 1
            if (p,r)!=(e,f):
                k = (p-e)*(2*u+v)+(r-f)*v
                l = 3*(p-e)**2+(r-f)**2
                assert k%2==l%4==0
                edge[q,k//2,l//4] += 1
    assert sc==shells(m) and edge==edge_pairs(m)

def normalized(interval,n):
    z = isqrt(n*U*U)
    values = [x*U/k for k in (z,z+1) for x in interval]
    return min(values),max(values)

def finite(a,physical):
    rows = ['m,N,rest_lo,rest_hi,scale_gain_lo,scale_gain_hi,outward_lo,outward_hi,inward_lo,inward_hi,outward_normalized_lo,outward_normalized_hi']
    prev_pos = prev_neg = None
    for m in SHELLS:
        if m<=8 and physical:
            brute(m)
        n = count(m)
        c = edge_pairs(m)
        e,g = dilation(shells(m),a)
        pos,neg = change(c,1,a),change(c,-1,a)
        assert neg[1]<0<pos[0]
        assert g[1]<pos[0] if m>=4 else pos[1]<g[0]
        t1,t2 = normalized(pos,n),normalized(neg,n)
        if prev_pos is not None:
            assert prev_pos[1]<t1[0] and prev_neg[0]>t2[1]
        prev_pos,prev_neg = t1,t2
        if m==128 and physical:
            r = (m+1)//2
            err = 96*T*(6*(m-1)+12+3*(r-1))/(r-1)**5
            for gain,edge,interval in [
                    (pos,('0.0012563402708','0.0012563402710'),('0.0004525','0.0004533')),
                    (neg,('-0.0030482955184','-0.0030482955181'),('-0.0002643','-0.0002634'))]:
                lo = gain[0]-6*(m-1)*F(edge[1])-err
                hi = gain[1]-6*(m-1)*F(edge[0])+err
                assert F(interval[0])<lo<hi<F(interval[1])
                print('corner',*bounds(lo,hi,11))
        line = [m,n]
        for interval in [e,g,pos,neg,normalized(pos,n)]:
            line.extend(bounds(*interval,11))
        rows.append(','.join(map(str,line)))
    return '\n'.join(rows)+'\n'

def limits(K=256):
    (_, _),(zlo,zhi) = check_scales()
    # S=sum h*(alpha/q^3-alpha^2/q^6) and far-bond normal derivative bound.
    hsum0 = hsum1 = deriv = 0
    top = Counter()
    for h in range(1,K+1):
        for i in range(h):
            q = metric(i,h-i)
            hsum0 += (6*h*(A[0]*U*q**3-A[1]**2))//q**6
            hsum1 -= (-6*h*(A[1]*U*q**3-A[0]**2))//q**6
        def add(i,j):
            nonlocal deriv
            q = metric(i,j)
            top[q,j,1] += 1
            if q>1:
                deriv -= (-6*(RT+1)*j*A[1])//q**4
        for j in range(1,h):
            add(-h,j)
            add(h-j,j)
        for i in range(-h,1):
            add(i,h)
    assert sum(top.values())==3*K*(K+1)//2-K
    # h-shell, q >= 3 h^2/4, at most 6h points (3h in the open half-plane).
    # derivative majorant 6 alpha sqrt(3) j / q^4 <= 40 h^-7.
    assert 6*C1*ROOT3[1]*F(4,3)**4<40
    assert 6*C1*F(4,3)**3<18
    s = F(hsum0,U**2),F(hsum1,U**2)+F(6,K**3)
    dep = F(deriv,U**2)+F(24,K**5)
    assert dep<F('0.801')
    assert F('0.4828')<s[0]<s[1]<F('0.483')
    lim = 2*s[0]**2/(3*C1**2*zhi),2*s[1]**2/(3*C0**2*zlo)
    print('S',*bounds(*s,10),'dilation limit',*bounds(*lim,10))
    assert F('0.02298')<lim[0]<lim[1]<F('0.02299')
    # Absolute one-site change in the tail <= 40 t h^-7.
    assert (12*C1*(1-2*T)**(-7))**2*F(4,3)**7<40**2
    for sign in (1,-1):
        x,y = change(top,sign)
        tail = 24*T/K**5
        x,y = x-tail,y+tail
        ns = [2*r*t for r in ROOT3 for t in (x,y)]
        print(sign,'edge',*bounds(x,y,13),'normalized',*bounds(min(ns),max(ns),12))
        if sign==1:
            assert F('0.0012563402708')<x<y<F('0.0012563402710')
            assert F('0.004352090')<min(ns)<max(ns)<F('0.004352091')
        else:
            assert F('-0.0030482955184')<x<y<F('-0.0030482955181')
    # Uniform inequalities used for every radius m, including beyond the table.
    assert 6*C0*(C0-1)>F('0.38')
    assert 6*C1*(C1-1)<F('0.39')
    assert 6*C0*((C0/(1+T**2)**3)-1)/(1+T**2)**4>F('0.37')
    assert 6*C1*(F(1,256)+F(1,7*128))<F('0.04')
    assert 6*F(9,5)*(C0/F(27)-C1**2/F(729))>6*C1*(C1-1)
    assert 4-7*C1/27>3
    assert 3*(1+2*T)**(-10)>2
    assert F('0.801')*(1-2*T)**(-8)+2*F('0.39')*T<2*F('0.38')*(ROOT3[0]-T)
    assert F('0.483')**2*F(11,2)**2/(3*C0**2*80)<F('0.027')
    return lim

if __name__=='__main__':
    limits()
    x,y = square_256()
    for true,filename,alpha in [(True,'hexagons.csv',A),(False,'hexagons-256.csv',(floor(x*U),ceil(y*U)))]:
        text = finite(alpha,true)
        path = BASE/'data'/filename
        if sys.argv[1:]==['--write-new']:
            with path.open('x') as f:
                f.write(text)
        else:
            assert len(sys.argv)==1 and path.read_text()==text
        print('PASS',filename)
