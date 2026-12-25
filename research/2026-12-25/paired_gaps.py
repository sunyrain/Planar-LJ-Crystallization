"""Two-gap lower bound for arbitrary additions through height 1.55.

Integer intervals only. Run next to cap.py and surface.py.
"""
from functools import lru_cache
from fractions import Fraction as F
from cap import J, S, V0, V1, R, cover, front, potential, affine_tail
from surface import Q, I, iv, down, up, PI, expneg, fourier


def low(r):
    if r < F("1.13"):
        return V0+V1*(iv(r)-R)
    return potential(iv(r)**2)


def larger(a, b):
    return I(max(a.l, b.l), max(a.h, b.h))


def geometry():
    s, span = F(".8549"), F(".857")
    assert s**2-(span/2)**2 > F(".739")**2
    # Two gaps below .42 are impossible. The following four rows
    # improve the two-step length when the first gap has a lower bound.
    for start, total, height in ((".38", ".84", ".720"), (".32", ".83", ".685"),
                                 (".25", ".81", ".645"), (".15", ".78", ".577")):
        d, a, t = map(F, (start, total, height))
        assert max(F(".42"), a-d)**2+t*t < s*s
        assert 2*t > span and a*a+(span-t)**2 < s*s
    assert F(".739")*2 > F("1.13")
    assert (V0+V1*(iv(".84")-R)+2+low(F("1.42"))).l > 0
    assert F(".42") > F(".739")/2
    assert F(".855")-2*F("1e-6") > s
    assert 13*(1+F("1.061")/F(".85")**6)*100/F(".85") < 6000
    assert F(".005")*F("1.73") > F(".006")
    a = F("1.20")
    assert 1+(14*F("1.061")/a**6-8)*a**2/(a**2+span**2) < 0
    assert F(".41")+F(".10")*(F("1.55")-F(".85")) == F(".48")
    print("three-atom geometry and endpoint checks PASS")


@lru_cache(None)
def paired(x):
    # Sum over k>=3 with weights 1 - (k mod 2)/k.
    assert x >= F(".3695")
    n = 32
    w = sum(low(k*x)*F(k-k%2, k) for k in range(3, n+1))
    return w+iv(-F("2.122")/(5*n**5*x**6), 0)


@lru_cache(None)
def single(x):
    # Odd terms. For k=2i+1, i>=2, the actual chord spans i full pairs.
    n = 32
    z = larger(low(3*x)/3, iv(-1))
    for i in range(2, n+1):
        k = 2*i+1
        z += larger(low(k*x)/k, low(i*F(".739")))
    return z+iv(-F("2.122")/(5*n**5*F(".739")**6), 0)


@lru_cache(None)
def corrected(d):
    if d >= F(".42"):
        return affine_tail(d)
    v = larger(low(2*d), -2-low(2*(F("1.13")-d)))
    a = next(F(y) for x, y in ((".38", ".84"), (".32", ".83"),
                                (".25", ".81"), (".15", ".78"), ("0", ".739"))
             if d >= F(x))
    assert 2*d <= a
    return v+single(d)+2*paired(a/2)-paired(a-d)


def field():
    # The phase comparison in Section 37 with a shorter distance.
    assert (F(4, 3)**7*expneg(2*PI*iv(".693"))).h < down(".1")
    for i in range(693, 800):
        y = iv(F(i, 1000), F(i+1, 1000))
        assert (fourier(y, 1, False)-4*fourier(y, 2, True)-10*fourier(y, 3, True)).l > 2*Q
    assert F(".055")**2 < 4*16*F(".00005")
    n = cover("1.49", "1.49", 0, ".5",
              lambda y, w: (front(y, w)-TRIAL-F(".055")*w).l > up("1.80"))
    print("low and high fields PASS", n)


TRIAL = front(iv(".87"), iv(0))


@lru_cache(None)
def pin(t):
    # t is the lower end of a height-difference interval.
    y = F("1.55")-t
    assert F(".693") <= y <= F(".80")
    bottom = front(iv(y), iv(0))-TRIAL-F(".00005")-F("3.55")*(F(".8")-y)-F("2.21")*F(".07")
    bottom -= F(".10")*(F(".87")-y)  # uniform in the applied pressure
    top = F("1.80") if t >= F(".797") else F("1.73")
    return F(".995")*(bottom+top)/2


def check(d, t):
    if d.h**2+t.h**2 < down(".8549")**2:
        return True
    x, y = F(d.l, Q), F(t.l, Q)
    margin = (potential(d**2+t**2)+corrected(x)-J
              +pin(y)-S*(iv(x)-1))
    return margin.l > 0


if __name__ == "__main__":
    geometry()
    field()
    counts = [cover(0, ".60", a, b, check) for a, b in ((".75", ".797"), (".797", ".857"))]
    print("all gaps including zero PASS", counts)
