"""Exact interval checks for planar surfaces (version 3).

All decision arithmetic is integral or rational. Run with assertions enabled.
No search procedure, floating-point arithmetic or external files are needed.
"""
from fractions import Fraction as F
from math import isqrt

Q = 10**26


def down(v):
    return F(v)*Q//1


def up(v):
    return -((-F(v)*Q)//1)


class I:
    __slots__ = ("l", "h")

    def __init__(self, l, h):
        assert type(l) is int and type(h) is int and l <= h
        self.l, self.h = l, h

    def __add__(self, z):
        z = iv(z)
        return I(self.l+z.l, self.h+z.h)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.h, -self.l)

    def __sub__(self, z):
        return self+-iv(z)

    def __rsub__(self, z):
        return -self+z

    def __mul__(self, z):
        if type(z) is int:
            return I(self.l*z, self.h*z) if z >= 0 else -self*(-z)
        z = iv(z)
        t = (self.l*z.l, self.l*z.h, self.h*z.l, self.h*z.h)
        return I(min(t)//Q, -(-max(t)//Q))

    __rmul__ = __mul__

    def __truediv__(self, z):
        z = iv(z)
        assert z.l > 0
        return I(self.l*Q//(z.h if self.l >= 0 else z.l),
                 -((-self.h*Q)//(z.l if self.h >= 0 else z.h)))

    def __rtruediv__(self, z):
        return iv(z)/self

    def __pow__(self, j):
        assert type(j) is int and j >= 1
        a, b, den = self.l**j, self.h**j, Q**(j-1)
        if j % 2 == 0:
            a, b = (0 if self.l <= 0 <= self.h else min(a, b)), max(a, b)
        return I(a//den, -(-b//den))

    def mag(self):
        return F(max(self.h, -self.l), Q)

    def inside(self, a, b):
        return up(a) < self.l and self.h < down(b)

    def __repr__(self):
        def dec(x):
            return ("-" if x < 0 else "")+f"{abs(x)//Q}.{abs(x)%Q:026d}"
        return f"[{dec(self.l)}, {dec(self.h)}]"


def iv(a, b=None):
    if isinstance(a, I):
        return a
    if type(a) is int and b is None:
        return I(Q*a, Q*a)
    return I(down(a), up(a if b is None else b))


def atan_inv(k):
    s = sum(F((-1)**i, (2*i+1)*k**(2*i+1)) for i in range(28))
    return iv(s, s+F(1, 57*k**57))


PI = 16*atan_inv(5)-4*atan_inv(239)
SQ = isqrt(3*Q**2)
B = I(SQ//2, SQ//2+1)
assert 4*B.l**2 < 3*Q**2 < 4*B.h**2
A = iv("1.06091", "1.061")


def expneg(x):
    assert 0 <= x.l <= x.h <= 70*Q
    # exp(x/128) by positive Taylor terms with a geometric tail.
    t, v = iv(1), iv(1)
    for n in range(1, 24):
        t = t*x/(128*n)
        v = v+t
    tail = 2*t*x/(128*24)
    v = 1/I(v.l, v.h+tail.h)
    for _ in range(7):
        v = v*v
    return v


def ghost():
    def bound(r):
        u = A/r**6
        return (u-1)**2-1+iv(".445")-36*(r-1)**2/r**8
    for j in range(8550, 13100):
        x = iv(F(j, 10000), F(j+1, 10000))
        assert bound(x).h < 0
        if 10500 <= j < 10550:
            assert bound(x).h <= -down(".572"), (x, bound(x))
    s = F(".855")
    c = F(".572")**2/(2*F("4.095"))
    assert 5*(s+2*F("1.055")) < 18*s
    m = F(".44356")+5*c/(3*s)
    assert m > F(".521433")
    assert (4*PI*B*m*m).l > up(F("1.72015")**2)
    print("kernel sign, contact, packing, inradius and perimeter bounds PASS")


def row_derivative(y, z, second=False):
    # Keep [-6,6]. Bound the absolute tails using |m+z| >= |m|-1/2.
    result = iv(0)
    for m in range(-6, 7):
        s = y**2+(m+z)**2
        f = 1/s**4-A/s**7
        if second:
            f += y**2*(14*A/s**8-8/s**5)
        else:
            f *= y
        result += 12*A*f
    err = F(180, 7)/F("5.5")**7
    return result+iv(-err, err)


def cover(start, end, predicate, variable):
    n = 0
    stack = [(iv(start, end), iv(0, ".5") if variable else iv(".5"))]
    while stack:
        y, z = stack.pop()
        if predicate(y, z):
            n += 1
            continue
        assert n < 50000 and y.h-y.l > 1, (y, z)
        if 3*(y.h-y.l) >= z.h-z.l:
            m = (y.l+y.h)//2
            stack.extend([(I(y.l, m), z), (I(m, y.h), z)])
        else:
            m = (z.l+z.h)//2
            stack.extend([(y, I(z.l, m)), (y, I(m, z.h))])
    return n


def series_upper(j):
    return sum(F(1, k**j) for k in range(2, 41))+F(1, (j-1)*40**(j-1))


def derivatives():
    counts = [cover(".69", ".82", lambda y, z: row_derivative(y, z).h < -8*Q, True),
              cover(".82", ".85", lambda y, z: row_derivative(y, z).h < -3*Q, True),
              cover(".88", "1.011", lambda y, z: row_derivative(y, z).l > 0, False),
              cover(".85", ".88", lambda y, z: row_derivative(y, z, True).l > 95*Q, False)]
    for d, bound in ((F(".69"), 8), (F(".82"), 3)):
        assert 13*(series_upper(6)/d**7+series_upper(5)/d**6) < bound
    d = F(".85")
    assert 90*(series_upper(6)/d**8+series_upper(5)/d**7) < 17
    assert (1+F(10, 17)) < (8-14*F("1.061")/F("1.7")**6)*(F(85, 100)-F(10, 17))
    assert 1 < F("1.011")**6/F("1.061")
    assert F(".855")**2-F(1, 4) > F(".69")**2
    print("row derivative interval counts", counts)


def polynomials():
    p = [None, [iv(1)]]
    for j in range(1, 7):
        a = p[j]+[iv(0)]
        p.append([((2*j-1-i)*a[i]+(a[i-1] if i else 0))/(2*j)
                  for i in range(j+1)])
    return p


COEF = polynomials()


def poly(j, t):
    s = COEF[j][-1]
    for a in COEF[j][-2::-1]:
        s = s*t+a
    return s


def fourier(y, m, plus):
    u = 2*PI*y
    d = A**2*poly(6, m*u)/y**11
    e = 2*A*poly(3, m*u)/y**5
    return 2*PI*expneg(u)**m*(d+e if plus else d-e)


def phases():
    assert expneg(iv(5)).h < down(".007") and expneg(iv(10)).h < down(".000046")
    assert (F(4, 3)**7)*F(".007") < F(1, 10)
    for j in range(8500, 10110):
        y = iv(F(j, 10000), F(j+1, 10000))
        lower = fourier(y, 1, False)-4*fourier(y, 2, True)-10*fourier(y, 3, True)
        assert lower.l > up(".04"), (y, lower)
    v = fourier(iv("1.7"), 1, True)
    majorant = 4*(2*PI)**2*v/(1-F(9, 4)*F(".007"))/(1-128*F(".000046"))
    assert majorant.h < down(".09")
    print("angular comparison PASS", majorant)


def period():
    assert row_derivative(iv(".876"), iv(".5")).l > 0
    assert up(".876")-B.l < down(".01")
    a, r = F("1.06091"), F("1.01")
    assert 12*a/r**10*(14*a/r**6-8) > 69
    assert 12*F("1.061")*F(".061") < F(".78")
    assert 69*F(".96")**2-F(".78")*16 > 51
    assert F(".01")/F(".866") < F(".012")
    assert F(".012")/F(".988") < F(".013")
    c = 90*F(".376")/6
    assert c*49/48 < F("2.4")**2
    assert c/3*8 < F("3.88")**2 and c*4/3*16 < 121
    assert (F("2.4")+F("3.88")+F(".013")*11)**2 < 46*F(".988")**8
    print("all-period strain constants PASS")


if __name__ == "__main__":
    period()
    ghost()
    derivatives()
    phases()
