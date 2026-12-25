"""Pressure comparison and the two-row transition. Integer intervals only.

Run with assertions enabled beside layer_switch.py, layers.py and surface.py.
All decimal inputs below are rational. The bracket uses explicit trials and
the lower supporting line with a different pressure from the free minimum.
"""
from fractions import Fraction as F
from surface import B, Q, iv, down, row_derivative
from layer_switch import alpha, addition
from cap import substrate
from layers import rows


def pair_of_rows(a, g, h):
    # g is the excess gap at the substrate. h is the excess at the surface.
    assert 0 < g < F(".01") and 0 < h < F(".01")
    n = 512
    E = dg = dh = iv(0)
    for k in range(1, n+1):
        y = k*B
        old = rows(y, k % 2, (3, 6))
        for i, offset in enumerate([iv(g), iv(h)+(g if k > 1 else 0)]):
            t = y+offset
            u = rows(t, k % 2, (3, 6, 4, 7))
            E += a**2*(u[1]-old[1])-2*a*(u[0]-old[0])
            force = 12*a*t*(u[2]-a*u[3])
            if i == 0 or k > 1:
                dg += force
            if i == 1:
                dh += force
    err = F(70, 5*n**5)
    return E+iv(0, (2*g+h)*err), dg+iv(0, 2*err), dh+iv(0, err)


def enclosure(a, g, h, p):
    E, dg, dh = pair_of_rows(a, g, h)
    z = 2*B+g+h
    r2 = (dg+p).mag()**2+(dh+p).mag()**2
    # The actual minimizer of H+p*height lies on the alternating branch.
    print("trial", g, h, "height", z)
    print("energy change", E, "gradient", dg, dh)
    print("squared residual bound", iv(r2))
    return E, z, r2


def transition():
    a = alpha()
    first = addition(a, F(0), F(".00464378463"))
    print("one row", first)
    E, z, r2 = enclosure(a, F(".00059010624"), F(".00465184350"), 0)
    second = E+iv(-r2/156, 0)
    print("free two rows", second, "extra saving", first-second)
    p = F(".05109010")
    E, z, r2 = enclosure(a, F(".000175630441"), F(".004213828338"), p)
    # Lower at the lower endpoint, upper at the upper endpoint.
    lo, hi = F("1.736440266347"), F("1.736440266348")
    low = E+p*(z-lo)-r2/156
    print("lower margin", low-first)
    print("trial margin", E-first)
    assert (first-second).inside(".00002175037650", ".00002175037652")
    assert second.inside("-.0013253570340", "-.0013253570339")
    assert r2 < F("8e-18")
    assert lo < F(z.l, Q) and z.h < down(hi)
    assert (10**15*(low-first)).inside("7", "12")
    assert (10**15*(E-first)).inside("-38", "-33")
    print("two-row height threshold PASS", lo, hi)


def pressure_constants():
    # Refine the first two tail margins in Section 36.
    for step, bound in ((".69", "7.5"), (".82", "2.5")):
        total = F(0)
        for j in (7, 6):
            power = sum(F(1, k**(j-1)) for k in range(2, 41))
            power += F(1, (j-2)*40**(j-2))
            total += 13*power/F(step)**j
        assert total < F(bound)
    p, gap, a = F(".10"), F(".0013"), F(".006")
    assert p/78 < gap and (B-gap).l > down(".8647")
    assert row_derivative(iv(".8647", ".88"), iv(".5"), True).h < 200*Q
    assert 2*p**2/400 > F(".0013266706")-F(".00130360664")
    assert 100*F(".0036")**2 < F(".00130360664")
    assert a-F(".004650") <= F(".00135")
    # n/(n-1)^2 <= 2 at every n>=2.
    assert 2*100*F(".00135")**2 < 39*F(".0031")**2
    assert F("0.004652002581952")-F(".00000117") > F(".00465")
    # Distance to the pressure profile from a small value of the functional.
    assert 39*(F(".88")-F(".867")-a)**2 > F(".0001")
    assert F(".0001")*(1/F(".275")+F(1, 39)) < F(".02")**2
    # Reference lengths, direction and the two Taylor remainders.
    r, alpha_hi, rt = 1-gap, F("1.061"), F("1.732")
    assert rt**2 < 3 and B.inside(".866", ".867")
    assert 12*alpha_hi/r**8*(alpha_hi/r**6-1) < F(".9")
    assert (a/rt+gap/F(".866"))/(1-gap/F(".866")) < a
    assert 1-gap/F(".866") > F(".883")
    assert 1-a*a/2-F(".20")/rt > F(".883")
    short = 38*(1-F(".053")*F("3.75"))**2-F(".9")*14
    u = F(".9984")
    m = (u-F(".117"))/u
    assert 1-gap/F(".866") > u
    assert 4*alpha_hi*(m**-6-1+6*(m-1)) < 130*(1-m)**2*u**8
    long = 130*F(".188")/3*(1+a*F("3.75"))**2
    assert short-long > 3
    print("pressure range, branch spacing and long period stability PASS")


def local_constants():
    s, eps = F(".85"), F("1e-11")
    a = F("1.061")
    # V and derivative majorants and annular sums.
    assert a*a/s**6 < 3 and 2*a < 4
    radial = 24*F(5, 4)/s**6
    assert radial < 100 and 4*radial+4 < 400
    assert 4*radial*(2*s)**4 < 3000
    assert 1-10*eps > F(".99")
    assert 12*a*(1+a/F(".8")**6)/F(".99")**7 < 100
    assert F(".855")-eps > s and s*F(".99") > F(".8")
    assert F(".855")**2 > (F(".5")+eps)**2+(F(".69")+eps)**2
    assert F(".5")+eps < F(".51") and 1+eps < 2
    assert 5*(800+1000*radial) < 10**6 and 5*2*3000*16 < 10**6
    # Here the number of atoms in each window of width two is <= N.
    # Values at N=1 suffice after cancelling matching powers of N.
    L = 10**9
    assert 10**6*(eps+F(1, L**4)) < F(".00005")
    assert (L+2)*eps+F(".02") < F(".04")
    assert 2*F(".04")+F(".006") < F(".10")
    seam = 2*(3*800+16*3000*F(1, 3*3**3))
    assert seam < 10000
    assert F(".00005")*L > 2*10000
    assert 40*(400*L+2*10000) < 2*10**13
    assert F(2, 3)**2+(F("1.74")-F(".693"))**2/4 < F(".855")**2
    print("track, field, boundary and fault charges PASS")


if __name__ == "__main__":
    pressure_constants()
    local_constants()
    assert F(".41")+F(".10")*(F("1.50")-F(".85")) < F(".48")
    assert 2*100*F(".00135")**2 < F(".000365")
    assert 39*F(".86")**2 > 3*F(".000365") and F(".05")*F(".86") > F(".000365")
    assert F("3.2")*(F(".995")-F(".88"))**2 > F(".04")
    assert F(".005")*F(".04") == F(".0002")
    assert F(".41")+F(".10")*(F("2.20")-F(".85")) == F(".545")
    assert F("1.73")-F(".41")-F(".82") == F(".50")
    assert F("1.74")-F(".995") == F(".745") < F(".75")
    assert F("2.20")-F(".745") > F("1.43")
    assert F(".70")-F(".55") > 2*F(".07")
    assert B.l > down(".85") and B.h < down(".87")
    substrate(F(".10"))
    transition()
