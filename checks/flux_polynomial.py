"""Exact Bernstein checks for edge-adapted Delaunay flux with constant 26/9.
All coefficients are integers or fractions. No floating-point operations,
subdivision search, table of radial nodes, or trigonometric enclosures."""
from math import comb
from itertools import product
from fractions import Fraction as F
from collections import defaultdict
assert __debug__

def add(*ps):
    q = defaultdict(int)
    for p in ps:
        for e,c in p.items():
            q[e] += c
    return {e:c for e,c in q.items() if c}

def times(p,k):
    return {e:k*c for e,c in p.items() if k*c}

def mul(p,q):
    out = defaultdict(int)
    for (i,j,k),a in p.items():
        for (r,s,t),b in q.items():
            out[i+r,j+s,k+t] += a*b
    return {e:c for e,c in out.items() if c}

def power(p,m):
    q = one
    for _ in range(m):
        q = mul(q,p)
    return q

one = {(0,0,0):1}
v = [{(1,0,0):1},{(0,1,0):1},{(0,0,1):1}]
def const(c):
    return times(one,c)

# Transform t_i to (l+h s_i)/(1+s_i) and clear the denominator.
def coeff(p,i,l,h):
    d = max(e[i] for e in p)
    q = defaultdict(int)
    for e,c in p.items():
        n = e[i]
        for j in range(n+1):
            if l == 0 and j < n:
                continue
            b = c*comb(n,j)*l**(n-j)*h**j
            for k in range(d-n+1):
                q[e[:i]+(j+k,)+e[i+1:]] += b*comb(d-n,k)
    return {e:c for e,c in q.items() if c}

def verify(p,box):
    for i,(l,h) in enumerate(box):
        p = coeff(p,i,l,h)
    # A stronger test than needed: every tensor entry is present and positive.
    assert min(p.values()) > 0
    count = 1
    for i in range(3):
        count *= 1+max(e[i] for e in p)
    assert len(p)==count
    return count

def P(t,neg):
    # t=r²−1, flux on a short directed edge z is z⁵ P(t)
    if neg:
        return add(one,times(t,-5),times(power(t,2),-15),times(power(t,3),100))
    return add(one,times(t,-5),times(power(t,2),4))

def W(t,neg):
    # lower bound on C w
    if neg:
        return times(mul(add(one,times(t,-2)),power(t,2)),26)
    return times(power(t,2),9)

def cross(a,b,c):
    # 2 Re(z1^5 conj(z2)^5) for z1+z2+z3=0, |z_i|²=a,b,c
    h = add(c,times(a,-1),times(b,-1))
    q = mul(a,b)
    return add(power(h,5),times(mul(q,power(h,3)),-5),
               times(mul(power(q,2),h),5))

C,D,B = F(26,9), F(445,1000), F(10284,10000)
d = 3*B/4
def scalar():
    assert B <= 4*C*D/5 and d == F(7713,10000)
    assert C*D >= F(257,200)
    assert 2*1120**2 <= 1584**2
    assert F(855,1000)**2 >= F(73,100)
    assert F(112,100)**2 <= F(127,100)
    assert 1-F(93,100)**2 >= F(1,14)
    assert F(112,100)**8 * F(212,100)**2 * 9 <= 104
    r = v[0]
    t = add(power(r,2),const(-1))
    n=0
    segments = [855,930,980,990,1000,1120]
    for l,h in zip(segments,segments[1:]):
        f = mul(power(r,5),P(t,h<=1000))
        w = times(power(add(r,const(-1)),2),C*(32 if h<=930 else 36))
        for bound in (const(B),add(const(F(111,10)),times(r,-10))):
            for s in (-1,1):
                n += verify(add(w,mul(power(r,8),add(bound,times(f,s)))),
                            [(F(l,1000),F(h,1000))])
    # middle interval. C w >= (5/2)r−11/5 >= 3/5.
    assert F(3,5) >= B/2
    price=add(times(r,F(5,2)),const(-F(11,5)))
    p=add(times(power(add(r,const(-1)),2),104),times(mul(power(r,8),price),-1))
    n+=verify(p,[(F(112,100),F(131,100))])
    return n

def three_short(sig):
    a=[add(one,t) for t in v]
    p=[P(t,s) for t,s in zip(v,sig)]
    cost=add(*(W(t,s) for t,s in zip(v,sig)))
    M=power(cost,2)
    for i,j,k in ((0,1,2),(1,2,0),(2,0,1)):
        M=add(M,times(mul(power(a[i],5),power(p[i],2)),-1),
              times(mul(cross(a[i],a[j],a[k]),mul(p[i],p[j])),-1))
    assert min(map(sum,M)) >= 4
    # Dominant absolute deviation first. (T,U,V) in [0,1]^3.
    signs=[-27 if s else 27 for s in sig]
    n=max(map(sum,M))
    q={(i+j+k-4,j,k):m*signs[0]**i*signs[1]**j*signs[2]**k*100**(n-i-j-k)
       for (i,j,k),m in M.items()}
    return verify(q,[(0,1)]*3)

def mixed(sig,virtual):
    # Variables t1, t2, r3 (length, not squared length).
    x,y,r=v
    a,b,c=add(one,x),add(one,y),power(r,2)
    u,w=P(x,sig[0]),P(y,sig[1])
    Z=const(F(257,200)) if virtual else add(times(r,F(5,2)),const(-F(11,5)))
    cost=add(Z,W(x,sig[0]),W(y,sig[1]))
    M=add(power(cost,2),times(mul(power(a,5),power(u,2)),-1),
          times(mul(power(b,5),power(w,2)),-1),times(mul(cross(a,b,c),mul(u,w)),-1))
    if virtual:
        # f3=−z3^5/r3^5, so its squared modulus is 1.
        M=add(mul(add(M,const(-1)),power(r,5)),mul(cross(a,c,b),u),
              mul(cross(b,c,a),w))
    R=F(27,100)
    intervals=[(-R,0) if s else (0,R) for s in sig]
    intervals.append((F(131,100),F(1584,1000)) if virtual else (F(112,100),F(131,100)))
    return verify(M,intervals)

if __name__=="__main__":
    print('scalar',scalar())
    print('three-short',[three_short(sig) for sig in product([0,1],repeat=3) if sig[1]<=sig[2]])
    for virtual in (False,True):
        print('double ear' if virtual else 'middle',
              [mixed(sig,virtual) for sig in ((0,0),(0,1),(1,1))])
