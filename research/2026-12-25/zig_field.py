"""Lower bounds for the perfect substrate potential as a function of height."""
from fractions import Fraction as F
from surface import Q, PI, B, iv, poly, expneg, fourier, down, up
from layer_switch import alpha
from layers import rows

# Heights in thousandths below, and energy bounds in units 1/E.
E = 10**8
H = 1738


def fields(limit=H):
    assert H <= limit <= 1800
    a = alpha()
    assert a.inside("1.06091164", "1.06091165")
    # The upper bound needs no remainder: omitted interactions are negative.
    trial = iv(0)
    for j in range(25):
        z3, z6 = rows(j*B+F(".87067"), (j+1) % 2, (3, 6))
        trial += a**2*z6-2*a*z3
    assert trial.h < -up("2.35060")
    assert (F(4, 3)**7*expneg(2*PI*iv(".693"))).h < down(".1")
    for i in range(693, 1011):
        y = iv(F(i, 1000), F(i+1, 1000))
        assert (fourier(y, 1, False)-4*fourier(y, 2, True)-10*fourier(y, 3, True)).l > 0
    # Interpolation bounds for the top row. The two nearest terms
    # at phase 1/2 are followed by the integral over [1/2,infinity)
    # or, more sharply, the term at 1.5 and the integral from 1.5.
    tail = sum(2*m*(1/F("1.5")**k+1/((k-1)*F("1.5")**(k-1)))
               for m, k in ((180, 14), (13, 8)))
    assert 156*F("1.061")**2 < 180 and 12*F("1.061") < 13
    for y, curvature in ((".693", 4000), (".8", 1000)):
        x = F(y)**2+F(".25")
        assert 360/x**7+26/x**4+tail+20 < curvature
    assert F("1.011")**6 > F("1.061") and 90*(1+1)+20 < 1000
    assert sum(90*(1/F("1.55")**k+1/(F(".86")*(k-1)*F("1.55")**(k-1)))
               for k in (7, 8)) < 20
    # Bounds for the nonconstant modes at heights >= 1.011, and >= 2.42.
    assert (F(3, 2)**5*expneg(2*PI*iv("1.011"))).h < down(".5")
    assert (2*fourier(iv("2.42"), 1, True)).h < down(".000003")
    assert (2**5*expneg(2*PI*iv("2.42"))).h < down(".5")
    assert expneg(2*PI*B).h < down(".01")
    assert (2*a*(F("1.2")+1/(24*B))/B**5).h < 12*Q
    assert F(3, 24**4) < F(".000010")

    def constant(y):
        return PI*(a**2*poly(6, iv(0))/y**11-2*a*poly(3, iv(0))/y**5)

    def lower(y):
        return constant(y)-fourier(y, 1, False).mag()-2*fourier(y, 2, True)

    def top(y):
        # Distances 0.5, 1.5, ..., 31.5 in both directions.
        z = iv(0)
        for m in range(32):
            p = a/(y**2+F((2*m+1)**2, 4))**3
            z += 2*((p-1)**2-1)
        return z-F(5, 5*31**5)

    values = []
    for i in range(693, limit+1):
        y = iv(F(i, 1000))
        value = (top(y) if i < 1011 else lower(y))+lower(y+B)
        value += sum(constant(y+j*B) for j in range(2, 25))
        value += F("2.35060")-F(".000004")-F(".000010")
        # Give each endpoint the larger of the interpolation errors.
        value -= F(4000 if i <= 800 else 1000, 8*1000**2)
        values.append(value.l*E//Q)
    assert len(values) == limit-692
    # At a low endpoint above .938 we can instead use the grid site .870.
    assert min(values[938-693:1241-693]) > values[870-693]+17*E//100
    return values


def minima(v):
    # For any two heights at distance >= k/1000 the sum is at least m[k].
    n = len(v)
    m = [min(v[i]+v[i+k] for i in range(n-k)) for k in range(n)]
    a, b = v.copy(), v.copy()
    for i in range(n-2, -1, -1):
        m[i] = min(m[i], m[i+1])
        b[i] = min(b[i], b[i+1])
    for i in range(1, n):
        a[i] = min(a[i], a[i-1])
    # A vertex on an edge of height difference >= k/1000.
    c = [min(a[n-1-k], b[k]) for k in range(n)]
    return m, c, b


if __name__ == "__main__":
    values = fields()
    print("field grid PASS", len(values), "minimum", min(values))
    print("height-difference samples", minima(values)[0][::100])
