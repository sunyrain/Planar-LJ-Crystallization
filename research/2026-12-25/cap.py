"""Rational enclosures for the arbitrary cap comparison (working paper, Part V).

Run python -B cap.py in this folder with assertions enabled.
Uses the integer intervals and row sums supplied with Parts III and IV.
"""
from fractions import Fraction as F
from surface import A, PI, B, I, Q, down, up, iv, expneg, fourier
from layers import rows


def tail(y, j):
    # All rows at nominal distances y+0.69*l, l>=1.
    step = F(".69")
    end = y+40*step
    return (sum(1/(y+l*step)**j for l in range(1, 41))
            + 1/((j-1)*step*end**(j-1)))


def deep():
    for y, M in ((".69", "3.55"), (".80", "2.21")):
        assert 13*(tail(F(y), 7)+tail(F(y), 6)) < F(M)
    assert 90*(tail(F(".84"), 8)+tail(F(".84"), 7)) < F("8.5")
    assert 2*F("1.061")*(tail(F(".85"), 6)+F("1.2")*tail(F(".85"), 5)) < F(".55")
    ray = iv("1.38")
    c = fourier(ray, 1, True)
    assert expneg(2*PI*ray).h < down(".00018")
    assert expneg(2*PI*iv(".69")).h < down(".014")
    assert (2*PI*c/(1-64*F(".00018"))/(1-F(".014"))).h < down(".055")
    assert F(".055")/16 < F(".004")
    assert F("1.061")**2 < F("1.13")**12
    assert F(".855")**2-F(".5")**2 > F(".693")**2
    print("deeper substrate estimates PASS")


def front(y, w, order=0):
    # Phase 1/2-w. Pair 0 and 1 give the two nearest sites.
    # Omitted horizontal distances >= 8, on each side.
    cost = iv(0)
    xx = xy = yy = iv(0)
    for m in range(-7, 9):
        x = m-iv(".5")+w
        s = y**2+x**2
        p = A/s**3
        if order == 0:
            cost += (p-1)**2-1
        else:
            radial = 12*A/s**4
            c = radial*(1-p)
            if order == 1:
                cost += c*y
            else:
                t = radial/s*(14*p-8)
                xx += c+x**2*t
                xy += x*y*t
                yy += c+y**2*t
    if order == 2:
        eps = F(180, 7*7**7)
        err = iv(-eps, eps)
        return xx+err, xy+err, yy+err
    err = F(26, 6*7**6) if order else F(5, 5*7**5)
    return cost+iv(-err, err)


def cover(x0, x1, y0, y1, predicate):
    stack = [(iv(x0, x1), iv(y0, y1))]
    n = 0
    while stack:
        x, y = stack.pop()
        if predicate(x, y):
            n += 1
            continue
        assert max(x.h-x.l, y.h-y.l) > 1000 and n < 300000, (x, y, n)
        if x.h-x.l >= y.h-y.l:
            m = (x.l+x.h)//2
            stack.extend([(I(x.l, m), y), (I(m, x.h), y)])
        else:
            m = (y.l+y.h)//2
            stack.extend([(x, I(y.l, m)), (x, I(m, y.h))])
    return n


def substrate(pressure=F(0), clip=F(".14")):
    assert F(".07") <= clip <= F(".14")
    assert 0 <= pressure <= F(".10")
    trial = front(iv(".87"), iv(0))

    def central(y, w):
        xx, xy, yy = front(y, w, 2)
        return (xx.l > 16*Q and yy.l > 16*Q
                and ((xx-16)*(yy-16)-xy**2).l > 0
                and front(y, w).l > -down("2.18"))

    def lower(y, w):
        a, c = F(y.l, Q), F(w.h, Q)
        lost = F("3.55")*max(0, F(".8")-a)+F("2.21")*min(F(".07"), max(0, F(".87")-a))
        lost += pressure*max(F(0), F(".87")-a)
        return F(front(y, w).l-trial.h, Q)-lost-F(".055")*c

    def outside(y, w):
        t = min(F(".46"), max(F(".88")-F(y.l, Q), F(y.h, Q)-F(".85")))
        phase = max(0, F(w.h, Q)-clip)
        return lower(y, w) > F("3.2")*t*t+F("1.14")*phase

    bounds = [cover(".84", ".90", 0, ".04", central),
              cover(".85", ".85", 0, ".004", lambda y, w: front(y, w, 1).h < -3*Q),
              cover(".88", ".88", 0, ".004", lambda y, w: front(y, w, 1).l > 0)]
    limits = ((".693", ".84", 0, ".5"), (".84", ".90", ".04", ".5"),
              (".90", "1.32", 0, ".5"))
    bounds += [cover(*b, outside) for b in limits]
    for lo, hi, threshold in (("1.32", "1.32", "1.53"), ("1.43", "1.43", "1.73"),
                              (".693", ".75", "1.4"), (".693", ".74", "1.9"),
                              (".693", ".71", "3.7"), (".693", ".70", "4.5")):
        bounds.append(cover(lo, hi, 0, ".5", lambda y, w: lower(y, w) > F(threshold)))
    assert F("3.2")*F(".46")**2+F("1.14")*(F(".50")-clip) < F("1.53")
    print("substrate interval counts", bounds, flush=True)


def zeta(j):
    return iv(sum(F(1, m**j) for m in range(1, 129)))+iv(0, F(1, (j-1)*128**(j-1)))


LINE6, LINE12 = zeta(6), zeta(12)
J = A**2*LINE12-2*A*LINE6
S = 12*A*(LINE6-A*LINE12)


def potential(s):
    return (A/s**3-1)**2-1


def tangential(d):
    return A**2*LINE12/d**12-2*A*LINE6/d**6


R = iv("1.13")
V0, V1 = potential(R**2), iv("2.67")


def affine_tail(d):
    # All uses have d>=0.28. For k>=5 the linear segment is unnecessary.
    total = iv(0)
    for k in (2, 3, 4):
        if k*d < F("1.13"):
            total += V0+V1*(k*d-R)
        else:
            total += potential(iv(k*d)**2)
    gap = iv(d)
    h12, h6 = [sum(F(1, k**j) for k in range(1, 5)) for j in (12, 6)]
    return total+A**2*(LINE12-h12)/gap**12-2*A*(LINE6-h6)/gap**6


def chord_tests():
    assert S.inside("-.56", "-.55") and J.inside("-1.04", "-1")
    assert 3*F("1.06091")**2 > F("3.36")
    assert (13*A-7*R**6).h < 0 and V1.l > 0
    assert 7*F("1.119")**6 < 13*F("1.06091")
    assert F(12*7*6, 13**2) < F("2.67")*F("1.119")
    assert (tangential(iv("1.1"))-J).l > up(".172")
    assert (13*A*LINE12-7*LINE6*iv("1.1")**6).l > 0
    assert (A*LINE12-LINE6*iv("1.1")**6).h < 0
    a0 = iv(".994")
    assert (6*A/a0**8*(1-A/a0**6)).l > -down(".76")
    assert F(".28")**2+F(".807")**2 < F(".8549")**2
    assert (J+S*(iv(".60")-1)-affine_tail(F(".60"))+1).h < down(".854")

    assert (J+S*(a0-1)+1-affine_tail(F(".994"))).h < down(".02")

    def bound(d, t, margin):
        x, z = F(d.l, Q), F(t.h, Q)
        if F(d.h, Q)**2+z*z < F(".8549")**2:
            return True
        w = J+S*(iv(x)-1)-affine_tail(x)-potential(d**2+t**2)
        return w.h < (iv(margin) if margin else iv(".76")*t**2).l

    counts = []
    for lo, hi, margin in (("0", ".63", None), (".63", ".74", ".73"),
                           (".74", ".75", ".82"), (".75", ".76", ".94"), (".76", ".79", "1.42"),
                           (".79", ".80", "1.92"), (".80", ".807", "2.47")):
        counts.append(cover(".28", ".994", lo, hi, lambda d, t: bound(d, t, margin)))
    print("chord interval counts", counts, flush=True)


def assemble():
    share = F(".995")/2
    for lhs, rhs in ((".73", "1.53"), (".82", "1.73"), (".854", "1.73"),
                     (".94", "3.13"), ("1.42", "3.63"), ("1.92", "5.43"),
                     ("2.47", "6.23"), (".76", "1.6"), (".56", "1.14")):
        assert F(lhs) < share*F(rhs)
    assert F(".005")*F("1.14")*F(".60") > F(".002")
    assert F(".46")**2 > F(".63")**2/2
    assert F(".172") > F(".56")*F(".3")+F(".002")
    assert F(".8549")**2-F(".60")**2 > F(".60")**2
    r = F("1.20")
    assert 1+(14*F("1.061")/r**6-8)*r**2/(r**2+F(".807")**2) < 0
    tail8 = sum(F(1, n**8) for n in range(2, 11))+F(1, 7*10**7)
    assert tail8 < F(".0041") and 7-4*F(".78")-360*tail8 > 2
    assert F(".85495")-2*F(".00002") > F(".8549")
    print("charging, island and perturbation margins PASS")


if __name__ == "__main__":
    deep()
    substrate()
    chord_tests()
    assemble()
