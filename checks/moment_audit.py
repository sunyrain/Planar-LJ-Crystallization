"""Rational checks for the shared moment recurrence in A.1 and H.4
and the one-point divided difference estimate of H.2."""
from collections import Counter
from fractions import Fraction as Q
from math import factorial

GRID = 10**50


def down(x):
    return Q((x * GRID) // 1, GRID)


def up(x):
    return -down(-x)


def atan_sum(q, d):
    return sum(Q((-1)**j, (2*j + 1)*q**(2*j + 1)) for j in range((d + 1)//2))


def exponential(t, upper):
    rnd = up if upper else down
    x = -t / 2**15
    error = Q(1, 10**41)
    assert abs(x) < 1 and 2*abs(x)**16 / factorial(16) < error
    value = rnd(sum(x**i / factorial(i) for i in range(16)) + (error if upper else -error))
    for _ in range(15):
        value = rnd(value**2)
    return value


def moment(t, p, upper):
    """Bound A_p(t) using the two recurrences of A.4 and A.5."""
    assert t > 0
    rnd = up if upper else down
    if p <= -2:
        value = rnd(1 / t)
        for i in range(-3, p - 1, -1):
            value = rnd((1 - (i + 2)*value) / t)
        return value
    assert p >= 0
    ratio = int(upper)
    for m in range(112, 0, -1):
        denominator = t + p + 2 + 2*m - (p + 2 + m)*ratio
        assert denominator > 0
        ratio = rnd(m / denominator)
    denominator = t + p + 2 - (p + 2)*ratio
    assert denominator > 0
    return rnd(1 / denominator)


def lattice():
    lower = 16*atan_sum(5, 63) - 4*atan_sum(239, 65)
    upper = 16*atan_sum(5, 65) - 4*atan_sum(239, 63)
    a = Q("3.62759872846843570118815651528431146")
    b = a + Q(1, 10**35)
    assert 0 < lower < upper and 3*a*a < 4*lower*lower < 4*upper*upper < 3*b*b
    assert sum(Q("3.6")**i / factorial(i) for i in range(16)) > 36
    tail = Q(1, 10**55)
    assert Q(6*36, 36**37*35) < tail
    counts = Counter(i*i + i*j + j*j for i in range(-8, 9) for j in range(-8, 9))

    def zeta(q, high):
        # Both moments decrease with their argument. The prefactor increases.
        rnd, base, prefactor = (up, a, b) if high else (down, b, a)
        total = rnd(Q(1, q - 1) - Q(1, q))
        for n in range(1, 37):
            if counts[n]:
                t = base*n
                pair = moment(t, -q - 1, high) + moment(t, q - 2, high)
                total += counts[n] * rnd(exponential(t, high) * pair)
        return rnd(prefactor**q * (total + (tail if high else 0)) / factorial(q - 1))

    l6, h6, l12, h12 = (zeta(q, high) for q in (3, 6) for high in (False, True))
    assert 0 < l12 < h12 < l6 < h6 < Q("6.4")
    lo, hi = l6 / h12, h6 / l12
    assert Q("1.060911640402089195039944766321") < lo < hi < Q("1.060911640402089195039944766322")
    assert Q("0.990193636287355187")**6 < 1 / hi < 1 / lo < Q("0.990193636287355188")**6
    assert Q("3.382123478611066301") < l6*lo/2 < h6*hi/2 < Q("3.382123478611066302")
    print("PASS A.1 and H.4 lattice spacing, energy and 30-place alpha interval")


def edge():
    d, c = Q(89, 200), Q("0.44356")

    def value(x):
        return (d - c*x)*x**8 + 36*(x - 1)**2

    u, v = Q("1.00667"), Q("1.31")
    slope = (8*d - 9*c*u)*u**7 + 72*(u - 1)
    # P''' = 168 x^5 (2D - 3cx) is negative throughout [1,v].
    assert d > c and 2*d < 3*c and 1 < u < v
    assert (value(v) - value(u) - slope*(v - u)) / (v - u)**2 > 24
    assert value(u) > Q("1.08e-7") and abs(slope) < Q("0.0003")
    assert value(u) - slope**2/96 > Q("1e-7")
    print("PASS H.2 edge bound by second divided differences")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    lattice()
    edge()
