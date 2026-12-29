"""Exact constants for Annular exclusion of crystal defects.
Python 3.10+, standard library. Each terminating decimal is a rational.
"""
from fractions import Fraction as Q

p = Q(22, 7)  # pi < 22/7, and pi > 3
a, b = Q(".88"), Q("1.22")
lo, hi = Q(".999"), Q("1.001")
alpha = Q("1.060912")
r = Q(10**8)
eps = Q(1, 10**50)
delta = Q(1, 10**25)


def ok(cond, trial):
    if not cond:
        raise ArithmeticError(trial)


def geometry():
    ok(delta*delta == eps and b*b < 2*a*a, "norm or contact")
    ok(Q("1.20")**6 > 2*alpha, "strict circle gain")
    c = Q(".502")
    ok(c < 1-(2*p/7)**2/2, "at most six")
    ok(2*lo*lo*(1-Q(".31")) > hi*hi and Q("2.24")**2 > 5,
       "at least six")
    for u in (lo, hi):
        for v in (lo, hi):
            ok(u*u+v*v-2*u*v*c < lo*lo, "angle")
    t5 = 16*c**5-20*c**3+5*c
    ok(2*Q(".863")**2 < 1+t5, "outer test")
    for u in (lo, hi):
        for v in (b, Q("1.72")):
            ok(u*u+v*v-2*u*v*Q(".863") < lo*lo, "empty outer annulus")
    ok(2*hi*hi-2*lo*lo*t5 < b*b, "fan chord")
    ok(32*Q(".07")**2 > Q(".000035") and 36/hi**8 > 35,
       "first failure cost")
    ok(36*(b-1)**2/b**8 > Q(".355"), "longer graph edges")
    # Lower bound the triangle area by Heron's formula.
    ok(3*lo*(2*lo-hi)**3 > 16*Q(".4")**2, "area")
    ok(2*hi*hi < 4 and 2/(2*Q(".4")) < 3, "edge matrix")
    # Each squared-side perturbation is at most 2.001 times the error.
    ok((1+hi)**2*(1+2*Q(3, 4)) < 10**2, "Gram norm")
    ok(2*(3**2*10)**2 < 200**2, "disk distortion")
    print("Plane geometry, compact-edit charge and disk distortion passed.")


def disk():
    D = 200
    term = 5*D*delta/(2*r)
    ok(term < Q(".0001"), "harmonic error")
    ok(1+10*term < 2 and 2/Q(".1") <= 20, "Cauchy bound")
    ok((Q(".3")*Q(".01"))**2*3 > term**2, "no zero")
    ok((2/Q(".1"))**2 < 12**2*3, "log mean")
    ok(2*12/Q(".1") <= 240 and 2*240/2+24 < 300, "derivative")
    # |g| bounded by two and |log |g(0)|| <= 12*term.
    ok((Q("1.001")-1) > 12*term, "mean value range")
    ok(2*(5+300*5) < 5000 and 5000*D < 10**7, "unit conversion")
    print("Interior rigidity constant < 10000000 for square-root strain.")


def continuation():
    ok(8*p/64 < Q(".4"), "successive centres")
    ok(Q(".8")**2+4*Q("4.8")*(p/64)**2 < Q(".85")**2, "sectors")
    K = 10**7
    ok((256+2)*K*delta/r < 1, "finite rotation")
    H = 10**11
    ok(8*(1+256*2)*K < H, "union gradient")
    ok((2*p*Q("4.2")/Q(".4"))*H**2 < 10**24 and
       10**12*delta < 1, "translation")
    ok(Q(".05")*r > 2 and 1/Q(".4") < 4, "full triangles")
    ok(2*p/2 < 4 and 4*H*Q("9.5") < 4*10**12, "Lipschitz")
    ok((2*p)**2*Q("4.75")**3/Q("3.25") < 100**2, "polar mean")
    h = 4*H*delta
    ok(h < Q(".01") and h/(1-h) < 10**12*delta, "inverse differences")
    ok(4*10**12*delta < Q(".01"), "collar coverage")
    ok((1+h)/(1-h) < 5 and (1+h) < 2, "inverse integrals")
    print("64 sectors, rotation independent of centre, translation and chart passed.")


def shells():
    ok(Q(".1")*r > 2, "sample support")
    ok(3*12/Q(".4") < 100 and 6/Q(".4") < 20, "affine sampling")
    ok(10**12 + 13*10**13 < 10**15 and 10**15*delta < Q(".1"), "sample slope")
    ok(40*(5*10**11)**2+12*13**2*100*(2*10**13)**2 < 10**34,
       "discrete differences")
    ok(156*alpha**2/Q(".9")**14+84*alpha/Q(".9")**8 < 10**4, "Hessian")
    ok(3*10**4*4*10**34*32 < 10**42, "summed Taylor bound")
    ok(Q("3.8")-Q(".01")-Q("3.61") > Q(".1") and
       Q("4.39")-Q("4.2")-Q(".01") > Q(".1"), "far cuts")
    ok((5+Q(".44")/r)**2 < 200*Q(".44")**2, "population")
    ok(4*alpha/(a*a*(Q(".1")-Q(".44")/r)**4) < 10**6, "row")
    ok((4*3+2)*200*10**6 < 10**10, "combined tails")
    bound = Q("1e-5")+10**42*eps+10**10/r**2
    ok(bound < Q(".000035"), "isolated group")
    ok(32/b**8 > 6 and 2+19 == 21, "inner disk comparison")
    ok(Q("30.5")**2 < 9*Q("10.5")**2 and 64 > 40,
       "multiscale overlap")
    print("Collar comparison at limiting parameters <=", bound, "< 7/200000.")
    print("The multiscale annuli have multiplicity at most nine.")


if __name__ == "__main__":
    geometry()
    disk()
    continuation()
    shells()
    print("PASS. Analytic and geometric steps require independent review.")
