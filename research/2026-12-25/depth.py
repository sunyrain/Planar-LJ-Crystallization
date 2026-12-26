"""Explicit depth and film comparison, Parts XXXI and XXXII. Integer and rational checks."""
from fractions import Fraction as F
from math import isqrt

if not __debug__:
    raise RuntimeError("assertions must be enabled")

pi_lo = F("3.14159")
pi_hi = F("3.14160")
lo = F("1.06091")
hi = F("1.061")
b = F(".866")
assert 4*b*b < 3 < 4*F(".867")**2


def development():
    # Connection by a circle and choice of one slab.
    lap = 72*lo/F("1.82")**8*(1-2*hi/F("1.21")**6)
    assert lap*F(".1")**2/4 > F(".00001")
    assert 7*F("1.31") < 10 and 3*F("1.31") < 4
    assert 10+67*44 == 2958 and 61*F(".037") > F("2.223")
    l, u = F(".97"), F("1.04")
    for x in (l, u):
        assert 36*(x-1)**2/x**8 > F(".037")
    R = F(".038")
    assert u**8*F(".037") < 36*R**2
    assert 2*l*l > u*u and 21*b*l*l/2 > 8*u
    # Maximal metric distortion and the rotation jumps.
    d = F("1.09")
    assert 1-F("2.04")*R > F(".96")**2
    assert d*F(".96")*F("1.96") > F("2.04") and d*R < F(".042")
    assert F(".043")-F(".043")**3/6 > d*R
    assert F("1.10")*(1-(F("1.10")*R)**2/6) > d
    assert (F("2.20")*R)**2*40 < F(".53")**2
    assert F(".53")+2*F(".043") < F(".62")
    assert (4*F(".958")*(1-F(".31")**2/2))**2 > 13
    assert (4*F("1.042"))**2 < 19
    assert {x*x+x*y+y*y for x in range(-6, 7) for y in range(-6, 7)
            if 13 < x*x+x*y+y*y < 19} == {16}
    assert F("20.5")*F(".958") > F("19.5")
    assert (F("20.5")*F(".867"))**2+4 < F("19.5")**2
    # Norm over 41 rows.
    assert F(".04")**2+u*F(".477")**2 < F(".49")**2
    c = F("2.26")
    assert c*R/(1-c*F(".49")/2) < F(".2")
    a = F(".2")
    for _ in range(4):
        a = c*(R+a*a/2)
    assert a*a < F(".0096")
    print("slab, angle transport and 41 rows passed")


def shells():
    # G_l = row sum of inverse eighth powers, omitting unit steps.
    # Horizontal offsets through 20. The remote rows use an integral.
    terms = []
    for k in range(1, 41):
        terms.append(sum(F(4, x*x+3*k*k)**4 for x in range(-40, 41)
                         if (x-k) % 2 == 0 and x*x+3*k*k > 4)
                     + 2*(F(1, 20**8)+F(1, 7*20**7)))
    # Per remote row use 2 y^-8 + integral_R (x^2+y^2)^-4 dx.
    def tail(j):
        return 2/(b**8*7*j**7)+5*pi_hi/(16*b**7*6*j**6)
    total = sum(max(1, F(2*l+1, 2)**2)*(sum(terms[l:])+tail(40))
                for l in range(40))
    # For l >= 40 use (l+1/2)^2 <= 1.03 l^2, then sum by integrals.
    total += F("1.03")*(2/(7*b**8*4*39**4)+5*pi_hi/(16*6*b**7*3*39**3))
    assert total < F(".114")
    print("weighted shell bound in millionths", -(-total*10**6//1))


def seam():
    # Hessian and separation margins.
    assert 2*F(".0005") < F(".035")**2
    r = F(".965")
    assert 156*hi**2/r**14-84*lo/r**8 < 172
    assert 12*hi/r**8*(1+hi/r**6) < 172
    assert 2*F(".12") < F(".14")*F("1.732")
    for t, coeff in [(F(".86"), 300), (F(".8"), 540)]:
        assert 3*t*t > F("1.31")**2 and 84*hi/t**8 < coeff
    assert (172+150*F(".114"))*F(".0096")/22 < F(".086")
    assert F(".086")/172 == F(".0005")
    assert sum(F(x, 8)**2 for x in (-3, -1, 1, 3)) == F(5, 16)
    assert F(".0096")*(F(5, 16)+F("9.5")/8) == F(".12")**2
    assert 10*b-2*F(".12") > F("8.4")
    d = F(".42")
    far = 4*4*2*hi/(pi_lo*d*d)**2*pi_hi/(32*F("7.56")**3)
    assert far < F(".026") and F(".086")+F(".026")+F(".00001") < F(".113")
    assert 36*F(".083")**2/F("1.083")**8 > F(".113")
    assert 36*F(".055")**2/F(".945")**8 > F(".113")
    print("first cut, far cost in millionths", -(-far*10**6//1))


def decay():
    # A_i <= .4 T_i by the 5-row inequality.
    assert F("5.08")*F("1.083")**8/(36*(1-F("2.26")*F(".075"))**2) < F(".4")
    M = F(".4")*F(".113")
    assert M/2 < F(".151")**2
    assert 2*F(".151") < F(".2")*F("1.732")
    assert 4*(F(1, 4)+F(2, 8))*M < F(".2")**2*F(".75")*4
    # Dividing by k^2 makes the left side decreasing for k >= 2.
    assert (F(5, 16)+F("500.5")/8) < 250*F(".5")
    assert (172+270*F(".114"))*F(".4") < 82
    assert 82*F(".113")/250 < F(".086")
    # Clearance from the remote upper part and its gradient.
    assert 2*F(".151")/15+F(".42")/250 < b-F(".8")
    assert 12*hi*(3*pi_hi/32)/(pi_lo*F(".42")**2) < 7
    assert (14/F(".8")**5*(F(1, 250)+F(2, 7)))**2*F(".8") < 20**2
    # Iterate T_{p+2n} <= 82 T_p/n + 20 sqrt(T_p / n^7).
    def step(t, n):
        scale = 10**50
        val = t/n**7
        upper = F(isqrt(scale**2*val.numerator//val.denominator)+1, scale)
        return F(-(-(82*t/n+20*upper)*scale//1), scale)
    t = F(".113")
    for j in range(1, 31):
        t = step(t, 250)
        if j % 10 == 0:
            k = {10: 6, 20: 11, 30: 14}[j]
            assert t < F(4, 10**k)
            print("height", 3000+500*j, "gap per length below 1e-"+str(k))
    p = 15000
    for n in [1000, 1500, 1600, 2000, 2500, 3000, 3400, 3900]:
        t = step(t, n)
        p += 2*n
    assert p == 52800 and t < F("1.5e-22")
    assert t*66000**7 < 10**12
    assert F(82, 6600)*F(5, 4)**7+F(20, 10**6)*F(55, 4)**4 < 1
    print("induction in the film height passed")


def shallow():
    # Squared length errors on all short pairs, including blocked ones.
    h = F(1, 2500)
    assert F(".98") == 1-F(".02") and h == F(".02")**2
    assert 36*h/F(".98")**8 < F(".13")-F(".113")
    assert 8*F(".00466")*F(".00548") < h
    assert 2958+F("1.31") < 3000 and 4750*F(".79") > 3701
    assert 4*(8000+F(".855")) < 55741*pi_lo*F(".4275")**2
    print("shallow condition and film packing passed")


if __name__ == "__main__":
    development()
    shells()
    seam()
    decay()
    shallow()
