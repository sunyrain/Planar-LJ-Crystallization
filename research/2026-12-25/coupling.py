"""Rational inequalities in Parts XXII and XXIII. For the band sums also run joint.c."""
from math import isqrt
from seam import w, coslo
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")
L, U = F("1.060911"), F("1.060912")
Q = 10**6
threshold = F("3.38212") - F(".00053")
gain = F(".001")


def p(x):
    assert x >= F("1.010")
    t = U / x**6
    return t*(2-t)


def bands():
    assert F("1.019")**3 < L < U < F("1.020")**3
    assert F(".88")**2 > F(".76")**2 + F(".44")**2
    assert F(".70") + 7*F(".63") > F("4.8")
    assert U/(2*F(".44")**2*F("4.36")**4) < F(7583,Q)
    assert F(".88")**2-F(".20")**2 > F(".84")**2
    a = F("3.78")
    assert 8*U*(1/a**6+1/(5*F(".44")*a**5)) < F(".008")
    assert F("3.37") < threshold-gain
    assert F("6.76218") == 2*threshold-gain
    # The six trailing bands are on the decreasing side of -V.
    assert (F(".74")+F(".63"))**6 > U


def compression():
    assert F(".88")**2-F(".32")**2 > F(".81")**2
    # For the largest cyclic gap z, if z>2 then 4-z>=1.62.
    assert 2*F("1.005")+p(F(4,3))+p(2)+F(".00106") < F("2.41")
    assert F("2.41")+2*F("2.735025")+F("1.680393") < 3*threshold-gain
    assert F(".84")**2 > 2*F("1.31")*F(".28")-F(".28")**2
    for i in range(1000,1310):
        r, s = F(i,1000), F(i+1,1000)
        assert 36*(r-1)**2/s**8 > F("1.1")*(s-1)-F(".02")
    assert F(".445") > F("1.1")*F(".31")-F(".02")
    assert F("1.1")*F(".56")-4*F(".02") > F(".445")
    assert F("3.017")-F(".445") == F("2.572")
    assert 2*F(".88")**2 > 1
    eta = F(".000015")
    assert F(".00001")/(3*eta)+14400*eta < F(".44")
    avg = F("2.297502")+F(".260742")+F(".082159")+F(".012")*F(".44")+F(".015")*F("2.572")
    assert avg == F("2.684263")
    assert F("2.084")+3*avg < 3*threshold-gain


def summit():
    ray = F(".00106")
    short = L/F(".94")**6
    assert short > 1 and short*(2-short) < F(".711")
    assert p(F("2.85"))+ray < F(".0052")
    assert p(F("1.15"))+p(2)+ray < F(".742")
    assert F("1.626702")+F("1.005")+F(".742") < threshold-gain
    a, b = F(".939"), F("1.099")
    # Upper bounds on the two Hessian eigenvalues. Factor out r^-6
    # beyond b and use the positive parts of the remaining terms.
    assert (156*U**2/a**6-84*L)/a**8 < 280 and 12*U/a**8 < 280
    assert (156*U**2/b**6-84*L)/b**2 < 12 and 12*U/b**2 < 12
    eta = F(".000145")
    assert F(".00001")/eta+(2*280+32*12)*eta/2 < F(".14")
    assert F("3.38") < threshold-gain



def exterior():
    # Lower sums on two rectangles, in 10^-10. Only the two first-row
    # terms j=0,1 include 36q-D. As in seam.py use b in [(h-1)/S,h/S].
    S, T, h = 10**9, 10**10, 866025404
    assert 4*(h-1)**2 < 3*S*S < 4*h*h
    terms = [(k,j) for k in range(1,11) for j in range(-10,10)]
    def value(x,y):
        z = 0
        for k,j in terms:
            v = (1000*j-500*(k%2)-x)*10**6
            low = y*10**6+k*(h-1)
            m, M = v*v+low**2, v*v+(low+k)**2
            z += 2121822*T*S**6//(10**6*M**3)
            z -= (1060912**2*T*S**12+10**12*m**6-1)//(10**12*m**6)
            if k == 1 and j in (0,1):
                dr = max(0,S-isqrt(M)-1,isqrt(m)-S)
                z += 36*T*dr**2*S**6//M**4-445*T//1000
        return z
    for X,Y in [(192,68),(172,76)]:
        assert (500-X)**2+(866-Y)**2 > 850**2
        assert (500+X)**2+(867+84)**2 < 1310**2
        curvature = 0
        for k,j in terms:
            if k == 1 and j in (0,1):
                continue
            v = 1000*j-500*(k%2)
            m = F(max(v-X,-v,0)**2+(866*k-Y)**2,10**6)
            assert m > F("1.31")**2
            curvature += 90/m**4
        # The eigenvalue bound 8 on the modified pair terms is in seam.py.
        assert curvature+16+F("20.4") < 90
        slack = min(value(x,y) - 14586*T//10000 - 57*T*y//100000
                    + (102*y*y+32*x*x)*T//10**7
                    for x in range(0,X+1,4) for y in range(-Y,85,4))
        print("exterior grid",X,Y,"slack in 1e-10",slack)
        assert slack > 90*4**2*T//(4*10**6)


def rim():
    d,sep,u = F(".10"),F(".88"),F("1.31")
    assert sep**2-d**2 > F(".874")**2 and 4-3*F(".874") == F("1.378")
    assert F("1.5")*F(".126") == F(".189")
    assert sep**2-F(".689")**2 > F(".54")**2 and d/F(".874") < F(".115") < F(".44")/u
    assert F(".798")**2+F(".311")**2 > F(".855")**2
    assert d*d < 2*F(".874")*F(".006")
    # The first positive path eigenvalue is 2-sqrt(2).
    assert (2-1/F("1.708"))**2 > 2
    for a,b in [(F("3.2"),F(".20")),(F("3.532"),F(".22"))]:
        c = a*F("1.708")/36
        assert c < b and c*F(".072")**2 < F(".004")*(1-c/b)
    budget = 4*(F("1.288873")+F("1.2902"))+F(".00005")-8*F(".445")
    budget -= 4*F("1.4586")+4*F(".57")*F(".007")
    budget += F("10.2")*(d*d+4*F(".007")**2)+F(".004")
    assert budget < F("1.014")
    assert F("1.26")-1-4*F(".006") >= 3*F(".078")
    assert F(".80")*(w(F("1.26"))+108*F(".078")**2*(1+8*F(".078"))) > F("1.014")
    assert sep**2-F(".63")**2 > F(".614")**2
    assert F(".791")+F(".614") > F("1.40")
    assert 4*(u*u-F(".514")**2) < (3*F(".874"))**2
    a = F(".56")
    pair = a*(2-4*d-4*F("1.44")*F(".012"))-F(".022")
    pair -= a*a/4*(F(2,3)**2+2*(2*F("1.44")/6)**2/F(".80"))
    assert pair > F(".755")
    for j in range(10000,13100):
        r,s = F(j,10000),F(j+1,10000)
        assert F(".146")*(s*s-1) < F(".28")*w(r)+F(".0026")
    assert (F(".073")/3)**2 < 4*F(".08")*F(".0019")
    assert 2*F(".0026")+F(".0019") < F(".0075")
    def tips(n):
        return n*(F(".1864")-F(".0075"))-F(".503")*(F(".007")*n+F(".075")*min(n,4-n))
    assert 3*F(".445") > F("1.014")
    assert F(".755")+tips(2) > F("1.014") and 2*F(".445")+tips(2) > F("1.014")
    assert F(".445")+tips(3)+F(".72")*F(".113") > F("1.014")
    assert tips(4)+F(".72")*F(".435") > F("1.014")


def quad():
    a,b = F(".945"),F("1.083")
    assert min(w(a),w(b)) > F(".13") and 2*a*a > F("1.31")**2
    assert 2*b*b*(1-coslo(74)) < F("1.31")**2
    assert (b-a)**2+2*b*b*(1-coslo(40)) < a*a
    assert 2*74+40 > 180
    assert 2*(1-coslo(81)) < F("1.31")**2
    for c,h,f in [(1,F(".866"),F(".161")),(F("1.31"),F(".755"),F(".22"))]:
        assert 1-c*c/4 > h*h and (b**4/6)**2*(1-h*h/(b*b)) < (f*h)**2
    assert 1/(6*F(".866")) < F(".193")
    pi = F("3.1415")
    loss = (5*F(".193")**2+4*F(".322")**2+2*F(".381")**2)*F(".13")
    assert loss < (21*pi/180)**2
    assert 4*(F(".28")**2+F(".24")**2)*F(".13") < (16*pi/180)**2
    assert 3*104+74 > 360 and a*(1+2*coslo(76)) > b
    assert 2*F(".115")*b < F(".514")
    assert w(F(".915")) > F(".435") and 2*F(".915")**2 > F("1.26")**2
    assert 5*(F(".61")**2+F(".316")**2)*F(".435") < (pi/3)**2
    assert 2*(F(".61")**2+F(".316")**2)*F(".435") < (pi/3-F(".23"))**2


def strain():
    assert F(".20")*F(".435")+F(".004") < F("3.2")*F(".17")**2
    assert F(".791")**2+F(".33")**2 > F(".855")**2
    q = -4*F(".001326")+F(".00005")+4*(F("1.4594")-F("1.4586"))
    q += F("10.532")*F(".10")**2+F(".004")
    assert q < F(".108")
    a,b = F(".945"),F("1.093")
    assert 36*F(".93")**8 < 32
    assert F(".78")*min(w(a),w(b)) > F(".118")
    for i in range(10000,13100):
        r,s = F(i,10000),F(i+1,10000)
        diff = w(r)-F(".166")*(s*s-1)
        assert diff > -F(".001")
        if r >= b:
            assert diff > F(".118")
        else:
            assert diff > F("13.7")*(s-1)**2-F(".0015")
    assert F(".78")*36/b**8 > F("13.7")
    for error,cost in [(".001",F(".118")),(".0015",F("13.7")*F(".095")**2)]:
        val = F(".108")+8*F(".192")*F(error)/F(".166")
        assert val < cost
    h2 = a*a-(b/2)**2
    assert h2*F("1.30")**2>1 and h2*F(".82")**2 > (1-a*a/(2*b*b))**2
    R = F(".095")
    assert (F("1.30")**2+2*F(".82")**2)*R**2 < F(".166")**2
    assert (3*F("1.30")**2+10*F(".82")**2)*R**2 < F(".327")**2
    assert F("2.45")**2 > 6
    assert (4+F("2.45")*R)*F(".327")/4 < F(".355")-F(".355")**3/6
    assert R*R+b*(F(".355")+F(".166"))**2 < F(".556")**2
    assert F(".101")**2+F(".10")**2 < F(".15")**2
    for t in (F(".15"),F(".556")):
        assert F("1.10")*R+F("1.45")*t*t < t


if __name__ == "__main__":
    bands()
    compression()
    summit()
    exterior()
    rim()
    quad()
    strain()
    print("Parts XXII and XXIII: scalar inequalities passed.")
