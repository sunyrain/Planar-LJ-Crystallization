"""Rational scalar bounds for a freely relaxed double row up to height 1.80.

Run alongside core.py and lift.py with assertions enabled. Variables in
normalized steps are x,y for horizontal and vertical displacements.
"""
from fractions import Fraction as F
from surface import Q, B, PI, iv, up, down, fourier, row_derivative
from core import A, T, S, coeff, trials, chord_bounds, long_steps, substrate, edges
from cap import cover, front
from zig_field import fields


if not __debug__:
    raise RuntimeError("This certificate requires assertions enabled.")


def constants():
    # Lower bounds on two-step spans and ordinary horizontal steps.
    assert 6510**2+5535**2 < 8549**2
    assert 8480**2+1000**2 < 8549**2
    assert 2750**2+8000**2 < 8549**2
    assert 2*560 > 1107 and 2*275 < 651
    assert (2*B+iv(".00059010624")+iv(".00465184350")
            +iv("-.0000002", ".0000002")).inside("1.737292", "1.737293")
    from cap import LINE6, LINE12
    from layer_switch import alpha
    a = alpha()
    assert (a**2*LINE12-2*a*LINE6).h < -up("1.0328117060")
    # Modified third-chord directions and guard for ordinary middle.
    assert 2*F(".56")*F(".04") < F(".045")
    assert 790+275 > 1060
    assert F("1.13") < 3*F(".848")
    assert (3*F(".848")+F(".848"))/2 > F("1.6")
    assert (2*A/iv("1.6")**6).h < down(".5")
    assert 3*F("1.107")*F(".00012") < F(".0004")
    assert (F("1.107")+3*F(".547"))*F(".0005") < F(".003")
    assert F(".944")*F("1.577")+F(".329")*(3*F(".56")-2*F("1.107"))-F(".003") > F("1.13")
    assert F(".970")*F("2.228")+F(".241")*(4*F(".56")-3*F("1.107"))-F(".003") > F("1.13")
    assert F(".981")-F(".191")*F(".547")/F(".651") > F(".82")
    assert F(".82")*4*F(".651") > F("1.13")
    assert 2*F(".651") > F("1.13")
    tail = sum(F(1, k**6) for k in range(4, 129))+F(1, 5*128**5)
    assert F("2.122")*tail < F(".00076")
    # Positive phase wrap. Each step separately gains at least .30.
    assert (F(".4")*(1-PI*F(".07"))).l > up(".30")
    for i in range(693, 870):
        y = iv(F(i, 1000), F(i+1, 1000))
        gain = (fourier(y, 1, False)-4*fourier(y, 2, True)
                -10*fourier(y, 3, True)-2*fourier(y+B, 1, True))
        assert gain.l > up(".4"), (i, gain)
    trial = front(iv(".87"), iv(0))
    n = cover(".87", "1.24", ".215", ".5", lambda y, w:
              (front(y, w)-trial-F(".055")*w).l > up(".30"))
    print("upper part of phase-wrap test PASS", n)
    assert 275-60 == 215
    assert F(".225")/2 > F(".084")+F(".60")*F(".03")
    assert F(".21")/2+2*F(".07")**2 > F(".084")+F(".60")*F(".03")+F(".004")
    assert F(".21")-F(".02")*F(".07")**2 > F(".084")+F(".60")*F(".03")+F(".004")
    print("height, prices, chord and phase bounds PASS")


def higher_field():
    v = fields(1800)
    assert v[870-693] <= 0
    # Use the grid as a common minorant for the field at the low phase.
    # Minimum is at (.5, b+.00464378463) up to the one-row trial error.
    # Enclose F_l(ell)-min F and F_l'(ell) from Section 72 and the
    # two reference displacements. See also the check in ceiling.py.
    from layer_switch import alpha, addition
    a = alpha()
    eta = addition(a, F(0), F(".00464378463"))
    x = addition(a, F(0), F(".00059010624"))
    # The same bounds work for the expanded stacks.
    ell = iv(".8662", ".8667")
    y0 = F(".866")*6
    tail = sum(13*(1/y0**k+1/((k-1)*F(".866")*y0**(k-1))) for k in (6, 7))
    for point in (".8662", ".8667", ".8708"):
        bound = sum(row_derivative(iv(point)+i*DB, iv(F((i+1)%2, 2))) for i in range(5))
        if point == ".8708":
            assert bound.l > 0
        else:
            assert (bound+iv(0, tail)).inside("-.56", "-.48"), bound
    assert (x-eta+F(".56")*F(".0005")+DG*F(".576")).h < down(".002")
    assert (B+iv(".00059010624")).inside(".8665", ".8667")
    # Angular gain at phase magnitude >=.39 via 1+cos(.22*pi).
    assert (2-(F(".22")*PI)**2/2).l > up("1.76")
    for i in range(938, 1000):
        y = iv(F(i, 1000), F(i+1, 1000))
        gain = (fourier(y, 1, False)-4*fourier(y, 2, True)
                -10*fourier(y, 3, True)-2*fourier(y+B, 1, True))
        lo = F(min(v[i-693], v[i+1-693]), 10**8)
        w = y-ell
        rem = lo-F(".002")+F(".48")*w-24*w**2
        assert gain.l >= 0 and rem.l > up(".02") and (rem+F("1.76")*gain).l > up(".21"), (i, gain, rem)
    for i in range(1738, 1800):
        y = iv(F(i, 1000), F(i+1, 1000))
        gain = (-fourier(y, 1, False)-4*fourier(y, 2, True)
                -10*fourier(y, 3, True)-2*fourier(y+B, 1, True))
        assert gain.l > 0
    assert 4*F(".07")**2 < F(".02")
    print("extended vertical fields and clipped phases PASS")


def normalized():
    assert 16*F(".68")*F("1.97")**2-F(".78") > 41
    assert F(".78")+16*F(68, 32)*F(".13")**2 < F("1.4")
    assert 2*F("1.4")+F(".60") < F("3.5")
    assert 41-F("6.5") > 34 and 34-24 == 10
    assert 4*30*F("1.99")*F(".07")**2 > F(".6")**2
    assert F("52.6") > (F("7.2")+F(60, 7))**2/F("6.4")+F(60, 7)**2/F("15.92")
    assert F("11.99")*F(".81")/F("11.18") < F(".87")
    g = 6*A*(1-A/S**3)/S**4
    counts = []
    for sx in (-1, 1):
        for sy in (-1, 1):
            for swap in (False, True):
                def test(r, w):
                    x, y = (sx*w, iv(sy)) if swap else (iv(sx), sy*w)
                    if (r*y).l > up(".06") or (r*y).h < -up(".071"):
                        return True
                    n = x**2+y**2
                    q = x+2*T*y
                    u = q+r*n
                    rest = coeff(S, iv(F((r*u).h, Q)))*u**2+g*n-iv(".60")*q**2
                    rest -= iv(".01")*n
                    # High shared, after minimizing in the common height.
                    high = rest+iv("8.49")*y**2-(iv("11.99")*y+4*x)**2/iv("8.18")-x**2
                    # Low shared, after minimizing in the low displacement.
                    p = 8*x+iv(".81")*y
                    L = iv("29.18") if p.h <= 0 else iv("11.18")
                    low = rest-iv("3.26")*y**2-16*x*y-p**2/L
                    low -= (iv("3.6") if sx < 0 else iv(-2))*x**2
                    downstep = rest+(iv("29.99") if sy > 0 else iv("-.87"))*y**2
                    downstep -= iv("2.45")*y**2+(iv("3.6") if sx < 0 else iv(-2))*x**2
                    return min(low.l, high.l, downstep.l) > 0
                counts.append(cover(0, ".08", 0, 1, test))
    print("shared high and shared low estimates PASS", counts, sum(counts))


DG = F(".00014")
DB = B+iv(0, DG)


def stack():
    # Distances to a deeper row may increase by up to j*DG.
    # The last gap t has only one crossing interval at each k.
    diff = 17*DG/78
    top = 17*(diff/4+DG/8)/78
    assert diff < F(".000031") and top < F(".000006")
    assert (B+iv(".00059000624", ".00059020624")+iv(0, diff)).inside(".8665", ".8667")
    assert (B+iv(".00465174350", ".00465194350")+iv(0, top)).inside(".87023", ".87069")
    assert F("1.737293")+diff+top < F("1.738")
    from layers import TRIAL
    assert max(TRIAL[2:])/F(10**15)+F(".00000117") < DG
    # Upper estimates on the increases of F at the two reference sites.
    for y, p, goal in [(".8665", 1, ".576"), ("1.73729", 0, ".074")]:
        s = sum(j*row_derivative(iv(y)+j*B, iv(F((j+p) % 2, 2))) for j in range(1, 9))
        tail = 13*sum(F(".866")**(-k)/((k-2)*8**(k-2)) for k in (6, 7))
        assert (s+tail).h < down(goal)
    assert -F(".001303")+DG*F(".576") < -F(".00122")
    assert F(".00002175037650")-DG*(F(".074")+F(".0043")*F(17, 4)) > F(".000008")
    # The eta in the exterior bound is the perfect value. The support
    # parameters are allowed to come from any of these expanded stacks.
    J, eta = F("-1.0328117060"), F("-.001304")
    # On line two, lambda=2 eta_gamma-rho_gamma can exceed eta_gamma.
    assert -2*F(".00122")+F(".001326") < -F(".00111")
    for D, goal in [(F(".651"), "2.06310"), (F(".94"), "2.0640")]:
        assert -2*J+2*(eta+F(".00122")) > F(goal)
        assert -2*J+2*eta+D*F(".00111") > F(goal)
        assert -2*J+2*eta-F(".002")+D*F(".00322") > F(goal)
    for lo, hi, phase, goal in [(693, 867, 1, "120"), (867, 903, 1, "60"),
                                (903, 938, 1, "28"), (1493, 1614, 0, "-4.4"),
                                (1614, 1800, 0, "-2.8")]:
        for j in range(lo, hi):
            y = iv(F(j, 1000), F(j+1, 1000))
            d = sum(row_derivative(y+k*DB, iv(F((phase+k) % 2, 2)), True)
                    for k in range(5))
            assert d.l > up(F(goal)+F(".01")), (j, d)
    print("expanded reference gaps, affine supports and second derivatives PASS")


def cells():
    # For D>=5 retain -rho D and at most one narrow price.
    assert F(".8648")*5-F(".51")*3*F("1.107") > F("2.5")
    assert F("2.122")/F("2.5")**6 < F(".009")
    assert (F(".074")+2*F(".00260")+6*F("2.122"))/5**6 < F(".01")
    assert F("2.06")-1-3*F(".009")-F(".01") > F(".561")+F(".084")+16*F(".163")*F(".063")+F(".048")
    assert F(".00122")*5 > F(".004")
    assert 2*F(".000008") > F(".00001")
    assert F(".002")*(1-F(".003326")/F(".55")) > F(".001")
    assert 4*100000*2 < 10**6 and 7*1000*2 < 10**6
    assert 300 < 100000 and F(".01")*F(".04")**2 > F(".00001")
    print("cell charges and wide steps PASS")


def repair():
    a, s = F(".90"), F(".855")
    assert 2*a**6 > F("1.061") and 2*F(".866")-F(".20") > a
    assert F(".866")-F(".10")-(a+F(".5")+F(".10"))/9 > 0
    assert (PI+F(2, 9)).h < down("3.4")
    cosine = 1-F(".85")**2/2
    for x in (s/2, a):
        for y in (s/2, a):
            assert x*x+y*y-2*x*y*cosine < s*s
    assert 4+5*F("32.1") < 165
    print("repair cost and angular packing PASS")


if __name__ == "__main__":
    trials()
    substrate()
    edges()
    chord_bounds()
    long_steps()
    constants()
    stack()
    cells()
    repair()
    normalized()
    higher_field()
