# SPDX-License-Identifier: CC-BY-4.0
"""Check the scalar identities and constant comparisons in Sharp-Orientations.

These checks are independent of typesetting. No sampling or float arithmetic
enters them. The geometric, variational and BV arguments remain on paper.
"""
from fractions import Fraction as Q
from math import factorial

from sympy import Rational as S
from sympy import acos, atan, cos, diff, simplify, sin, sqrt, symbols, trigsimp


def identities():
    a, u, x, s, z = symbols("a u x s z", positive=True)
    b = symbols("b", positive=True)
    h = sqrt(3)/2
    # In a frame with the first major axis horizontal, the difference of
    # projections has trace zero and entries [[xx, xy], [xy, -xx]].
    xx, xy = 1-cos(u)**2, -cos(u)*sin(u)
    yield "(6a) projections", xx**2 + xy**2 - sin(u)**2
    f = b * u**2 / sqrt((1 + b**2) * u**2 - 1) - u
    r = sqrt(b**2 + sin(u)**2)
    angle = atan(sin(u) / b)
    envelope = (sqrt(z) * atan(sqrt(1 - z) / b) + (a - acos(sqrt(z))) / b) / (a * b)
    yield "(23b) triple angle", (4*x**3 - 3*x)/6 - (x-h) - S(2, 3)*(x+2*h)*(x-h)**2
    den = (1+b**2)*u**2 - 1
    yield "(12c) f - u f'", f - u*diff(f, u) - b*u**2/den**S(3, 2)
    yield "(12c) f''", diff(f, u, 2) - b*(den+3)/den**S(5, 2)
    yield "R'", diff(r, u) - sin(u)*cos(u)/r
    yield "R''", diff(r, u, 2) - (b**2*(1-2*sin(u)**2) - sin(u)**4)/r**3
    yield "F'", diff(angle, u) - b*cos(u)/r**2
    yield "F''", diff(angle, u, 2) + b*sin(u)*(b**2+2-sin(u)**2)/r**4
    yield "(13) L'", (2*a*b*sqrt(z)*diff(envelope, z) - atan(sqrt(1-z)/b)
                       - (1+b**2)*sqrt(1-z)/(b*(b**2+1-z)))
    yield "(15) radial speed", (1-s)*(1+2*s)**2 - (1+3*s-4*s**3)
    yield "(16) convexity", diff(b/(b**2+z), b, 2) - 2*b*(b**2-3*z)/(b**2+z)**3
    ratio = b*(b**2+2-z)/(b**2+z)**S(3, 2)
    yield "(22) monotonicity", diff(ratio, b)*(b**2+z)**S(5, 2) - (b**2*(5*z-4)+z*(2-z))
    # The sector parametrization uses omega = b / cos(u) for 0 <= u <= a.
    # With q = b^2 Lambda, check both velocity components of (14).
    lam, height, y = symbols("Lambda height y", positive=True)
    omega = b/cos(u)
    q = lam*b**2
    yield "(12b) side density", omega*b*diff(sin(u), u) - b**2
    yield "(14) polar velocity", q/(r**2*omega) - lam*diff(angle, u)
    yield "(14) radial velocity", (r*diff(r, u)*b*lam*y/(height*sin(u))
                                    - q*y/(height*omega))
    yield "(16) lower endpoint", (1+2*x**2)*(1-x**2) - 1 - x**2*(1-2*x**2)
    # At the endpoint the cosine in (20) is the scalar product with
    # (b,sin u)/r. This checks the exact projection length before estimates.
    yield "(20) projection", ((1-r)**2 + 2*(r-b*cos(u)-sin(u)**2)
                               - (cos(u)-b)**2)
    yield "(22) average curvature", (diff(r, u, 2) - (1-2*sin(u)**2)/r
                                      + sin(u)**2*cos(u)**2/r**3)
    k, d, cost, speed, v, tau = symbols("k d cost speed v tau", positive=True)
    affine = 2*k*d - cost + (k**2-speed**2)*tau
    yield "(23) affine reduction", ((d+k*tau)**2 - d**2
                                     - tau*(cost+speed**2*tau) - tau*affine)
    yield "(23) right endpoint", affine.subs(tau, v) - (k*(d+(d+k*v))-cost-speed**2*v)
    yield "(24) polygon area", (b**2+s)*x/b - b*x - x*s/b
    # If H bounds the remainder R, gain >= weight * (fraction_bound - H).
    weight, deficit, remainder, fraction_bound = symbols("weight H R L", positive=True)
    yield "(24b) combination", (deficit+weight*(fraction_bound-deficit)
                                 - weight*fraction_bound - (1-weight)*remainder
                                 - (1-weight)*(deficit-remainder))
    b = h  # remaining polynomial endpoint identities at n = 6
    yield "(16) angular speed", (S(49, 36)*(b**2+z)**2 - b**2*(1+2*z)**2*(1-z)
                                  - (3*z**3 + S(49, 36)*z**2 - S(5, 24)*z + S(1, 64)))
    yield "(22) derivative", (S(225, 16)*(b**2+z)**3*(1-z) - b**2*(1+2*z)**2*(S(11, 4)-z)**2
                              - S(3, 1024)*(1-4*z)*(1456*z**3+712*z**2+95*z+89))


    # Sections 12–16. Work in a moving frame with complex z*exp(-inu)
    # written as (x,y). Its norm is one on the boundary.
    m, q, l, r, v, y = symbols("m q l r v y", positive=True)
    yield "(26) speed", 1-2*q+q**2/m**2 - (1-m**2+m**2*(q/m**2-1)**2)
    yield "(29) cut", (1+2*v-(1+v**2)**2) - v*(2-2*v-v**3)
    # v is sqrt(p(1-p)) in the cut, hence v is between 0 and 1/2.
    mass, moment = symbols("mass moment", positive=True)
    reward = (mass+2*v*x)/(moment+x)**S(3, 2)
    yield "(30) derivative", (diff(reward, x).subs(x, 0)
        - (2*v/moment-S(3, 2)*mass/moment**2)/sqrt(moment))

    def unit(poly):
        from sympy import expand
        return expand(poly).subs(y**2, 1-x**2)

    # Y, normal and dN/du after rotation by exp(-iu).
    xx, yy = 1+r*x, r*y
    nx, ny = 1-l*r*x, -l*r*y
    dnx, dny = -l**2*r*y, 1+l**2*r*x
    yield "(31) area density", unit(xx*nx+yy*ny) - (1-l*r**2-(l-1)*r*x)
    yield "(31) normal length", unit(nx**2+ny**2) - (1+l**2*r**2-2*l*r*x)
    yield "(31) curvature", (unit(nx*dny-ny*dnx) -
        ((1+l*r)*(1-l**2*r)+l*(l-1)*r*(1+x)))
    yield "(32) common parameter", unit((1+l*r*x)*nx+l*r*y*ny) - (1-l**2*r**2)
    yield "(32) area derivative", (1-l*r**2 + l*r**2*(1-l) - (1-l**2*r**2))
    yield "(32) support minimum", 1-l*r**2-(l-1)*r - (1+r)*(1-l*r)
    yield "(32) density ratio", (1-l**2*r**2)/((1+r)*(1-l*r)) - (1+l*r)/(1+r)
    # A layer with w = (x,y), c = 2 Re(w) / |w|^2.
    c = 2*x/(x**2+y**2)
    yield "(16, section) coating label", (1-c*x)**2+(c*y)**2-1
    yield "(16, section) normal", (x+l*r-l*r*(1-c*x))-(1+l*r*c)*x
    yield "(16, section) projection", ((x+l*r)-l*r*(1-c*x))*y-(y+l*r*c*y)*x


def atan_bounds(n):
    """Two consecutive alternating sums for atan(1/n)."""
    x = Q(1, n)
    lower = sum((-1)**i*x**(2*i+1)/(2*i+1) for i in range(8))
    return lower, lower + x**17/17


def cosine_sum(x, n):
    """Alternating cosine series through degree 2n for x in [0, 1]."""
    return sum((-1)**j * x**(2*j) / factorial(2*j) for j in range(n+1))


def bounds():
    p, q = atan_bounds(5)
    r, s = atan_bounds(239)
    pi_lo, pi_hi = 16*p - 4*s, 16*q - 4*r  # Machin's identity
    amin, a = Q(".523"), Q(".524")
    bmin, b = Q(".866"), Q(".8661")
    yield "a", amin < pi_lo/6 < pi_hi/6 < a
    yield "b", bmin**2 < Q(3, 4) < b**2
    yield "(3) normal lift", 1 + Q(1, 2)/Q(3, 4) < 3
    yield "(13) L' at b^2", (1+Q(7, 8)/(bmin*amin))/(2*bmin**2) < 2
    yield "(16) discriminant", Q(5, 24)**2 < 4*Q(49, 36)*Q(1, 64)
    yield "(16) other endpoint", Q(4, 9*6) < Q(1, 9)
    yield "(22) derivative sign", Q(3, 4)*(Q(5, 4)-4)+Q(1, 2) < 0
    yield "(22) average", (2+bmin**(-3))/3 < Q("1.19")
    edge = Q(".32")
    yield "(22) cutoff", edge-edge**3/6 > Q(5, 16)
    for t in (Q(0), edge):
        yield f"(22) secant at {t}", (1-Q("1.19")*(a*a+a*t+t*t)
                                      > Q(5, 8)-t+t**3/6)
    yield "(23) cosine chord", Q(1, 2)-a**2/24 > Q(".488")
    yield "(23) breakpoint", Q(".488")-Q(".08") >= Q(".4")
    yield "(23) zero", 2*Q(".488")-Q(5, 6) >= Q(".14") > Q(2, 100)
    yield "(23) positive", Q(1, 4)+Q(1, 4*24)-Q(1, 4) >= Q(1, 100)
    yield "(23) negative coefficient", 1/(2*(1+bmin)) < Q(".27")
    for w in (Q(0), Q(2, 5), Q(1)):
        loss = min(Q(1, 3), 2*(1-w)/(9*w)) if w else Q(1, 3)
        yield f"(23) negative at {w}", Q(1, 2)-Q(".27")*w*w-Q(1, 9)-loss > Q(1, 100)
    yield "(23) contraction", (3/pi_hi)**2/1600 > Q(1, 2000)
    yield "(23b) jump gain", 2*bmin*(pi_lo/4)**2 > 1
    yield "(24) initial margin", Q(1, 4000*25) >= Q(1, 4*25000)
    yield "(24) removed area", 8*pi_hi/(1-Q(1, 100)) < 26
    yield "(24) change of square roots", 26**2 < 18**2*pi_lo*bmin**2
    yield "(24) trimming gain", (1-Q(18, 25))/25 > Q(1, 25000)
    yield "(15) speed slack", 1-3*Q(1, 4) >= Q(1, 4)
    yield "(16) convexity domain", Q(3, 4) >= 3*Q(1, 4)
    yield "(22) curvature minimum", 1-3*Q(1, 4)+Q(1, 4)**2 >= Q(5, 16)
    yield "(23) left split", Q(5, 6)*Q(2, 5)*Q(2, 5)/Q(3, 5) >= Q(2, 9)
    yield "(23) right split", Q(5, 6)*Q(2, 5) >= Q(1, 3)
    yield "(24) retained disc", Q(1, 25) <= Q(1, 2)
    # For 62 equally spaced labels a-beta is exactly 5*pi/31.
    clo, chi = cosine_sum(5*pi_hi/31, 5), cosine_sum(5*pi_lo/31, 6)
    blo, bhi = Q(".86602540378"), Q(".86602540379")
    low = 1 / (12+8*(chi+2*bhi)*(chi-blo))
    high = 1 / (12+8*(clo+2*blo)*(clo-bhi))
    yield "62 equal gaps", (blo**2 < Q(3, 4) < bhi**2 and
                            Q(".08214559637") < low < high < Q(".08214559638"))
    radius = Q("1.43435433")  # Input from the separate particle estimates
    yield "(25) linear coefficient", Q(9, 52)-radius/12 > Q(".05354739")
    yield "30 degrees", Q(9, 26)-radius*(1-blo) > Q(".15398680")


    yield "(26) area ratio", 12 < (Q(9, 8)*pi_lo)**2
    yield "(26) speed cap", 1-Q(3, 4)*(1-Q(1, 64)) == Q(67, 256)
    yield "(26) speed at switch", Q(67, 256)*(pi_hi/10)**2 < Q(".161")**2
    yield "(26) diameter", (1-blo)**2+(pi_hi/36)**2 < Q(".161")**2
    yield "(26) sine at switch", (Q(".161")*20-1)**2 < 5
    yield "(27) selection margin", Q(1, 6)-Q(22, 15)/10 == Q(1, 50)
    yield "(29) cut comparison", 2-2*Q(1, 2)-Q(1, 2)**3 > 0
    yield "(29a) linear addition", Q(3, 2)/16/12 == Q(1, 128)
    yield "(29a) angle addition", Q(3, 2)/16/2 == Q(3, 64)
    yield "(30) absorption", (1+Q(3, 8))/(1-Q(5, 8)) == Q(11, 3)
    yield "(30) reward", (1+2*Q(11, 3))/16 < Q(9, 16) < 1
    yield "(32) normalized sixfold example", Q(1, 25)/(1+Q(1, 25)) == Q(1, 26)


if __name__ == "__main__":
    algebra = list(identities())
    comparisons = list(bounds())
    for name, residual in algebra:
        if trigsimp(simplify(residual)) != 0:
            raise ArithmeticError(name)
    for name, valid in comparisons:
        if not valid:
            raise ArithmeticError(name)
    print(f"PASS {len(algebra)} identities and {len(comparisons)} rational comparisons")
