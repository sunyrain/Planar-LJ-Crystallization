"""Exact inequalities for Part XVI. Run with Python assertions enabled.

All decimal strings below denote rationals. The particle identification,
insertion, force comparison and geometric reductions are proved in the note.
"""
from fractions import Fraction as F
from math import isqrt
from metric import L, U, J
from intrinsic import up

if not __debug__:
    raise RuntimeError("This certificate requires Python assertions.")

l, t, u, D = map(F, (".9957", "1.0036", "1.0043", "1.64"))
R, d = F("4.48"), F(".01")
b = F(".866025403")
tol = F("1e-9")
assert b*b < F(3, 4) < (b+tol)**2
assert F(".16")**7/5040+F(".16")**8/40320 < tol

def root(q):
    return F(isqrt(q*10**20//1), 10**10)

def trig(z):
    assert abs(z) <= F(".16")
    return z-z**3/6+z**5/120, 1-z*z/2+z**4/24-z**6/720

def sn(z, sign=-1):   # sine(pi/3 + z)
    a, c = trig(z)
    return b*c+a/2+sign*3*tol

def cs(z, sign=-1):   # cosine(pi/3 + z)
    a, c = trig(z)
    return c/2-b*a+sign*3*tol

def angle(a, c, s):
    return (a*a+c*c-s*s)/(2*a*c)

a1, a2 = F(".00535"), F(".000806")
def fans():
    assert u*u < 2*l*l
    assert cs(d,1) < angle(l,l,u)
    assert cs(-d) > angle(u,u,l)
    assert cs(a1,1) < angle(l,t,u) and cs(a2,1) < angle(t,t,u)
    # An exposed angle exceeds (pi + 3d)/2, two marked tips are contacts.
    assert D**2 > 2*u*u*(1+3*d/2)
    assert 2*u*u-2*l*l*cs(5*d) < D*D
    assert b-(u-l)-u*d > F(".8")
    print("sector and marked-tip bounds PASS")

def insert():
    h, radius = F(".82"), F(".90")
    x0,x1,y0,y1 = map(F, (".96","1.04",".841",".89"))
    assert l*(F(1,2)+cs(4*d)) > x0 and u*(F(1,2)+cs(-4*d,1)) < x1
    assert l*sn(-4*d)>y0 and u*sn(4*d,1)<y1
    # w projects at most u/2 on any contact ray outside the vacant sector.
    assert h*sn(4*d,1)-l/2*cs(4*d)<l/2
    q0, q1 = (l/2)**2+h*h, (u/2)**2+h*h
    assert q0 > radius**2 and q0+l*l-u*u > radius**2
    assert radius**6>U/2 and D**2>(u/2)**2+(radius-h)**2
    # Absolute abscissa in one of 900 closed intervals.
    count = 0
    for i in range(900):
        left,right = F(i,1000), F(i+1,1000)
        lo = root(D*D-max(abs(u/2-left),abs(right-l/2))**2)
        hi = h+root(radius**2-left**2)+tol
        if lo>hi:
            continue
        assert lo>y1 and x0>right
        near = (x1-left)**2+(hi-y0)**2
        far = (x1+right)**2+(hi-y0)**2
        far_min = (x0+left)**2+(lo-y1)**2
        assert near<l*l or (far_min>u*u and far<D*D), i
        count += 1
    def gain(q):
        return 2*L/q**3-U*U/q**6
    base = min(map(gain, (q0,q1)))
    side = min(map(gain, (x0*x0,x1*x1+(y1-h)**2)))
    assert 2*(base+side)>F("3.48")
    print("insertion boxes",count,"of 900, four gains above",F("3.48"))

def pull(r,lower=False):
    a,c = (L,U) if lower else (U,L)
    return 12*a*(1-c/r**6)/r**8

def push(r,a=L):
    return 12*a*(a/r**6-1)/r**7

def alt(x,y):
    return root(x*x-((x*x-y*y+u*u)/(2*u))**2)

ep = (u*u-1)*5/3
gap = 2*l*(1-(3*d/2)**2/2)
small = 2*alt(l,l)
wid = 5*(u-1)+F(75,2)*d

def shell(high):
    sums, counts = {},{}
    for k in range(6):
        for j in range(-5,6):
            m = max(abs(j),k,abs(j+k))
            n = j*j+j*k+k*k
            if not 2<=m<=5 or n>(R+wid)**2:
                continue
            r = root(n*(1-ep-4*(m-1)**2*ep**2/(1-ep)))
            if n==3:
                r = alt(l,l)+alt(t if high else l,t if high and k==2 else l)
            if n==4:
                r = gap+(t-l)*(1-(3*d/2)**2/2) if high and k==2 else gap
            assert r>D
            # First horizontal components at m=2 are booked separately.
            v = sum((3*i+F(3,2))*d for i in range(int(m==2 and k<m),m-k))
            off = F(3,2) if m==k else F(1,2)
            v += sum(b+tol+(3*i+off)*d/2 for i in range(m-k,m))
            y = min(r,u*v)
            sums[m] = sums.get(m,0)+pull(r)*y
            counts[m] = counts.get(m,0)+1
    print("counts",counts,"upper millionths",{k:up(v,10**6) for k,v in sums.items()})
    return sum(sums.values())

def force():
    assert L>u**6 and 7*D**6>14*U
    assert F(".578")**2>F(1,3)
    assert J*J>F(4,3) and J*(R+F(".578"))<6
    assert F(".578")+wid<l and (R+wid)**2<24
    assert l*l+u*u>2 and 1-ep>0
    rlo,rhi = 2*l*sn(-2*d), 2*u*sn(2*d,1)
    assert rlo>D
    tip = l*sn(-F(11,2)*d)*pull(rhi,True)
    reserve = 2*push(u)-u*(pull(rlo)+2*pull(small)+2*pull(gap))
    assert reserve>F(".1")
    short = (push(u)+push(t))*sn(-3*d/2)-3*d*push(l,U)
    long = 2*push(u)*sn(-a2/2)*(1-d*d/2)-2*push(l,U)*(a1+a2/2)
    def remainder(rho):
        return F("12.74")*F(2,5)/(F("3.14159")*rho**2*(R-rho)**5)
    tail = remainder(l/2)
    local = remainder(F(".855")/2)
    assert local<F(".008121")
    print("lower millionths tip, reserve, short, long, negative tail",
          [-up(-v,10**6) for v in [tip,reserve,short,long,-tail]])
    assert short>F(".733") and long>F(".7127") and tip>F(".1115")
    assert tail<F(".006536") and reserve>F(".244")
    for high,lower in enumerate((short,long)):
        inner = shell(high)
        need = inner+tail
        assert inner+local < [F(".8399"),F(".819")][high]
        net = lower+tip-need
        print("inward upper, net lower millionths",up(need,10**6),-up(-net,10**6))
        assert need<[F(".8383"),F(".8174")][high]
        assert net>F(".006")
        assert lower+tip-inner-local>F(".0046")
    assert F(".0046")*F("5e-7")-4500*F("5e-7")**2>F("1e-9")

if __name__=="__main__":
    fans()
    insert()
    force()
