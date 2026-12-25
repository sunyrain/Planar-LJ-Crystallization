"""Analytic estimates for two alternating gaps. Rational arithmetic throughout.

Run beside ceiling.py with assertions enabled. In the proof t is the vertical
separation of the two rows at their constrained period-one optimum.
"""
from fractions import Fraction as F
from math import isqrt
from surface import Q, B, PI, iv, up, down, expneg, fourier, row_derivative
from cap import cover, LINE6, LINE12
from ceiling import pair_of_rows
from layer_switch import alpha, addition

A = iv("1.06091164", "1.06091165")
T = iv(".87023", ".87069")
S = iv(".25")+T**2


def trials():
    a = alpha()
    assert a.inside("1.06091164", "1.06091165")
    eta = addition(a, F(0), F(".00464378463"))
    J = a**2*LINE12-2*a*LINE6
    assert eta.inside("-.001304", "-.001303")
    # The three affine supports, with the least favorable rho=eta.
    for z, goal in [(F(".675"), "2.063"), (F(".94"), "2.0641")]:
        assert (-2*J).l > up(goal)
        assert (-2*J+(2-z)*eta).l > up(goal)
        assert (-2*J+(2-z)*eta+F(".002")*(z-1)).l > up(goal)
    assert (2*eta+iv(".001326")).h < -up(".00128")
    for g, h, p in [(F(".000175630441"), F(".004213828338"), F(".05109010")),
                    (F(".00059010624"), F(".00465184350"), 0)]:
        E, x, y = pair_of_rows(a, g, h)
        assert (x+p).mag()**2+(y+p).mag()**2 < F("1e-14")
        if p:
            assert (E-eta).h < 0 and (2*B+g+h).h < down("1.736440266348")
        else:
            assert (E-F("1e-14")/156).l > -down(".001326")
        eps = F("1e-7")
        assert 39*eps**2 > p*F("1e-12")+eps*F("1e-7")
        assert (B+iv(g-eps, g+eps)).inside(".8662", ".8667")
        assert (B+iv(h-eps, h+eps)).inside(".87023", ".87069")
        assert (2*B+g+h+2*eps).h < down("1.738")
    # Horizontal linear term in the calibrated pair.
    s = iv(0, ".003326")
    for k in range(1, 65):
        r2 = iv(F(k*k, 4))+(T**2 if k % 2 else 0)
        s += 6*A*k*k*(1-A/r2**3)/r2**4
    s += iv(0, F(7*256, 5*64**5))
    assert s.inside("-.60", "-.57"), s
    print("reference gaps and slope PASS", s)


def substrate():
    # Fourier modes from rows below the leading row.
    assert expneg(2*PI*B).h < down(".01")
    assert (128*expneg(2*PI*iv("1.55"))).h < down(".01")
    assert (F(4, 3)**7*expneg(2*PI*iv(".693"))).h < down(".1")
    for lo, hi, sign, goal in [(693, 938, 1, ".225"), (1493, 1738, -1, "0")]:
        for j in range(lo, hi):
            y = iv(F(j, 1000), F(j+1, 1000))
            gain = (sign*fourier(y, 1, False)-4*fourier(y, 2, True)
                    -10*fourier(y, 3, True)-2*fourier(y+B, 1, True))
            assert gain.l > up(goal), (j, gain)
    assert (2*PI**2-(2*PI)**4*F(".07")**2/24).l > 18*Q
    assert 18*F(".225") > 4
    # Bound beyond the first five rows using Section 36.
    z = F(".693")+5*F(".866")
    assert sum(90*(z**-k+z**(1-k)/(F(".866")*(k-1))) for k in (7, 8)) < F(".01")
    for lo, hi, phase, goal in [(693, 867, 1, "120"), (867, 903, 1, "60"),
                                (903, 938, 1, "28"), (1493, 1614, 0, "-4.4"),
                                (1614, 1738, 0, "-2.8")]:
        for j in range(lo, hi):
            y = iv(F(j, 1000), F(j+1, 1000))
            d = sum(row_derivative(y+k*B, iv(F((phase+k) % 2, 2)), True)
                    for k in range(5))
            assert d.l > up(F(goal)+F(".01")), (j, d)
    assert F(3*60+28, 8) >= 24
    assert (3*F("2.8")+F("4.4"))/8 <= F("1.6")
    assert 24*F("1.6")/(24-F("1.6"))/2 < F(".87")
    print("phase gain and vertical remainder PASS")


def rem(s, d, j):
    # ((s+d)^(-j)-s^(-j)+j*d/s^(j+1))/d^2 at h=d/s.
    # (1+h)^(-j) is the product of j copies of (1+h)^(-1).
    r = s/(s+d)
    return sum((j+1-i)*r**i for i in range(1, j+1))/s**(j+2)


def coeff(s, d):
    return A**2*rem(s, d, 6)-2*A*rem(s, d, 3)


def edges():
    # Second step chord, squared length 1+z. Its second derivative is
    # decreasing through this range. The third derivative changes sign
    # when (1+z)^3 = 336 alpha / 120.
    assert F("1.03")**2+F(".13")**2 < F("1.078")
    assert 120*F("1.078")**3 < 336*F("1.06")
    assert coeff(iv(1), iv(".078")).l > 8*Q
    assert (12*A*(1-A)).l > -down(".78")
    assert 16*F(".3")*F("1.97")**2-F(".78") > 17
    assert F(".78")+16*F(3, 7)*F(".13")**2 < F(".91")
    assert 16*4-F(".78") > 63
    assert 2*F(".91")+F(".60") < F("2.45")
    # Nearest step: scale (a,b) by max(|a|,|b|). On each of
    # the eight half-faces only radius and one direction vary.
    g = 6*A*(1-A/S**3)/S**4
    counts = []
    for sx in (-1, 1):
        for sy in (-1, 1):
            for swap in (False, True):
                def test(r, w):
                    x, y = (sx*w, iv(sy)) if swap else (iv(sx), sy*w)
                    if (r*y).l > up(".06") or (r*y).h < -up(".071"):
                        return True
                    norm = x**2+y**2
                    z = x+2*T*y
                    u = z+r*norm
                    # Use monotonicity of this divided difference.
                    d = iv(F((r*u).h, Q))
                    value = coeff(S, d)*u**2+g*norm-iv(".60")*z**2
                    value += (iv(30) if sy > 0 else iv("-.87"))*y**2
                    value -= iv("2.45")*y**2
                    value -= (iv("3.6") if sx < 0 else iv(-2))*x**2
                    return value.l > 0
                counts.append(cover(0, ".08", 0, 1, test))
    assert 120*F("1.25")**3 < 336*F("1.06")
    assert (S+F(".08")*(1+2*T+F(".16"))).h < up("1.25")
    print("second chord and nearest step PASS", counts)


def chord_bounds():
    assert ((A/iv("1.13")**6-1)**2-1).l > -down(".7595")
    assert F(".675")**2+(F("1.045")/2)**2 < F(".8549")**2
    assert F(".20")**2+F(".56")**2 < F(".8549")**2
    assert F(".56")*2 > F("1.045")
    assert F(".56") < F(".60") and F(".60")*F(".14") == F(".084")
    assert F(".084")+F(".048") == F(".132")
    # Sum powers up to 128 and use the integral beyond.
    def power(j, n):
        return sum(F(1, k**j) for k in range(n, 129))+F(1, (j-1)*128**(j-1))
    v = F("2.122")
    even = 2*v*power(6, 2)
    assert even < F(".073605") and A.l**2 > F("1.12")*Q**2
    p = sum((1-F(3, k))*F(2, k)**6 for k in range(5, 129, 2))
    p += F(64, 5*128**5)
    q = sum(F(3, k)**7 for k in range(5, 129, 2))+F(3**7, 6*128**6)
    assert even+2*v*p < F(".082414") and v*q < F(".066371")
    # Verify one-sided (horizontal) and two-sided (vertical) roundings.
    for n, c, q, tol in [(1, ".8648", ".5019", ".00012"),
                          (2, ".944", ".329", ".0005"),
                          (3, ".970", ".241", ".0005"),
                          (4, ".981", ".190", ".0005"),
                          (5, ".987", ".156", ".0005")]:
        u = iv(F(2*n+1, 2))
        r2 = u**2+T**2
        assert (F(c)**2*r2-u**2).h < 0
        assert (1/(1+u**2/T**2)).inside((F(q)-F(tol))**2, (F(q)+F(tol))**2)
    assert 3*F("1.045")*F(".00012") < F(".0004")
    assert (F("1.045")+3*F(".485"))*F(".0005") < F(".003")
    assert (F(".98")+5*F(".29"))*F(".0005") < F(".003")
    assert F(".944")*F("1.55")+F(".329")*(3*F(".56")-2*F("1.045"))-F(".003") > F("1.13")
    assert F(".970")*F("2.225")+F(".241")*(4*F(".56")-3*F("1.045"))-F(".003") > F("1.13")
    assert F(".981")-F(".191")*F(".485")/F(".675") > F(".82")
    assert F(".981")-F(".191")*F(".29")/F(".94") > F(".91")
    assert F(".82")*4*F(".675") > F("1.13")
    assert v*power(6, 4)/F(".82")**6 < F(".00260")
    assert v*power(6, 6)/F(".91")**6 < F(".000225")
    # Price at one boundary of a run. Bound Z-z from above.
    seam = F(0)
    for n in range(2, 11):
        x = F(".94")*n+F(".30")
        w = F(2*n+1, 2)
        r2 = w*w+T**2
        # Use an upper bound on c and on q from the squared norm.
        den = F(isqrt(r2.l*Q), Q)
        d = (w/den-1)*x+F(".87069")/den*(F(".98")+F(".29")*n)
        assert d > 0
        seam += (2*n-1)*v*(x**-6-(x+d)**-6)
    seam += 2*v*power(5, 11)/F(".94")**6
    assert seam < F(".048")
    print("outer tails and boundary cost PASS", iv(seam))


def long_steps():
    # Taylor loss for k>=3. Use divided differences of the attractive
    # inverse power alone, with the largest loss at the left endpoint.
    D = X = Y = iv(0)
    for n in range(1, 11):
        c = iv(F(2*n+1, 2))
        r2 = c**2+T**2
        r = iv(F(isqrt(r2.l*Q), Q), F(isqrt(r2.h*Q)+1, Q))
        lo = (c*(F(".97")*n+F(".42"))+T*(F(".80")-n*F(".13")))/r
        assert lo.l > up("1.13")
        L = 2*A*rem(r, lo-r, 6)
        D += 3*L*c**4/r**2
        X += L*c**2/r**2
        Y += 3*L*T**2/r**2
        if n >= 2:
            D += 4*A*n**2*rem(iv(n), iv(-F(".03")*n), 6)
    # From n=11 on, both arguments exceed .9 n.
    assert F(".99")**2*(1+(F(".871")/11)**2) < 1
    assert F(".99")*F(".97")-F(".08")*F(".13") > F(".9")
    assert F(".871")/11 < F(".08")
    for j, total, fac, goal in [(6, D, 6, "6.5"), (8, X, 1, ".60"), (8, Y, 3, ".60")]:
        tail = F(45*fac, (j-1)*10**(j-1))/F(".9")**8
        assert (total+tail).h < down(goal), (j, total)
        print("Taylor upper bound", goal, total+tail)
    assert 3*F("1.05")**2+2 < 6
    # Clipping the endpoint phases: a positive quadratic form.
    assert F("1.6")*4 > 0
    assert F("52.6") > (F("7.2")+F(60, 7))**2/F("6.4")+F(60, 7)**2/16
    assert F("44.5")*4*2*F(".07")**2 > F(".6")**2
    assert F(".225")/2 > F(".084") + F(".60")*F(".03")
    assert F(".17")/2 > F(".084")
    assert (F(".225")*(1-PI*F(".02"))).l > up(".20")
    # Piecewise linear cost at prescribed density and the two joins.
    assert F(".225")/2-F(".084")-F(".6")*F(".03") > F(".01")
    assert F(".005")*F("1.14")*F(".6") > F(".002")
    assert F("1.7364")-F(".88") > F(".85")
    assert F(".5")**2+F(".85")**2 > F(".98")**2
    assert F("1.061") < 2*F(".98")**6
    loss = sum(F(k)/(k-F(".5"))**6 for k in range(2, 11))
    loss += F(4, 3)/(4*F("9.5")**4)
    assert 8+8*F("2.122")*loss < 12


if __name__ == "__main__":
    trials()
    substrate()
    edges()
    chord_bounds()
    long_steps()
