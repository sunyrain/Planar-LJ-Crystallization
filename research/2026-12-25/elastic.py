"""Exact local certificates for the four-period band, Part XXIX.

Run with python -B elastic.py.  All stored multipliers are proposals.
The checks of their identities and inequalities use integers and fractions.
"""
from math import isqrt
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("assertions must be enabled")

S = 10**6


@lru_cache(None)
def price(r):
    """Lower endpoint price in millionths. Extend the left branch at 1.31."""
    k = 32 if 100*r < 93*S else 36
    return k*(r-S)**2*S**7 // r**8


def floor_price(a, b):
    if a <= S <= b:
        return 0
    p = price(b if b < S else a)
    if a < 930000 <= b:
        p = min(p, 32*70000**2*S**7 // 930000**8)
    return p


def cos_bounds(t):
    """Enclose cos(pi/3 + t/S) in units of 1/S."""
    assert abs(t) <= 700000
    # sixth Taylor polynomial with remainder at most |t/S|^7 / 5040
    c = 720*S**6 - 360*t**2*S**4 + 30*t**4*S**2 - t**6
    s = 720*t*S**5 - 120*t**3*S**3 + 6*t**5*S
    assert 8660254**2 < 75*10**12 < 8660255**2
    mid = (5000000*c - 8660254*s)*7*S
    err = abs(s)*7*S + 10**7*abs(t)**7
    den = 5040*S**6*10**7
    return (mid-err)//den, -(-(mid+err)//den)


def fan(upper, k, slack, low, high, special=False):
    """Prove signed deviation <= (k/100) times price + slack/S."""
    side = (low, high)
    stack = [(side, side, (1240000, 1240000) if special else side)]
    count = 0
    while stack:
        box = stack.pop()
        (a, A), (b, B), (c, C) = box
        w = floor_price(a, A) + floor_price(b, B)
        if not special:
            w += 2*floor_price(c, C)
        t = min(700000, slack + k*w//200)
        if upper:
            ok = S*(2*a*b-C*C) >= 2*a*b*cos_bounds(t)[1]
        else:
            m = cos_bounds(-t)[0]
            ok = all(S*(x*x+y*y-c*c) <= 2*x*y*m
                     for x, y in product((a, A), (b, B)))
        if ok:
            count += 1
            continue
        j = max(range(3), key=lambda i: box[i][1]-box[i][0])
        x, y = box[j]
        z = (x+y)//2
        assert x < z < y, (box, t)
        for I in ((x, z), (z, y)):
            stack.append(box[:j]+(I,)+box[j+1:])
    return count


def fans():
    assert price(890000) > 980000 and price(910000) > 550000
    assert price(1240000) > 370900 and price(1130000) > 180000
    for args in [(True, 95, 23000, 890000, 1310000),
                 (False, 85, 30000, 890000, 1310000),
                 (False, 80, 23400, 910000, 1130000),
                 (False, 80, -262000, 910000, 1130000, True)]:
        print("fan", args[:3], fan(*args))


def quadratic_box(box):
    # Opposite a and incident b,c. d = 2a-b-c.
    (a, A), (b, B), (c, C) = box
    left, right = 2*a-B-C, 2*A-b-c
    # Enclose x=d/sqrt(3). The integral coefficient of x^2 differs
    # from 1/4 by at most |x|/6, with sign opposite to x.
    lo, hi = min(0, left)*F(578, 1000), max(0, right)*F(578, 1000)
    cosine = (B*B+C*C-a*a)/(2*B*C)
    sin_sq = 1-cosine**2
    # Lower sine at pi/3+x and hence along the interval between angles.
    floor = min(F(866, 1000)+z/2-z*z/2 for z in (lo, hi))
    assert floor > 0
    # Take a lower bound on the sine at the actual angle, rounded down.
    s = min(floor, F(isqrt(10**8*sin_sq.numerator//sin_sq.denominator), 10000))
    # Check +/- the matrix at all corners of its parameter box.
    g = 3*s/2
    for r, h, u in product((1/(2*b*c), 1/(2*B*C)),
                           ((left-3)/2, (right-3)/2),
                           ((F(1, 4)-hi/6)/3, (F(1, 4)-lo/6)/3)):
        # On (0,1,-1) the eigenvalue is -rh.
        if abs(r*h) >= g:
            return False
        # Span of (1,0,0) and (0,1,1)/sqrt(2).
        for sign in (-1, 1):
            p = g + sign*(-r+4*u)
            q = g + sign*(r*h+2*u)
            if p <= 0 or p*q <= 2*(r-2*u)**2:
                return False
    return True


def taylor():
    assert 124**2 < 2*91**2 and 3*578**2 > 1000**2
    stack = [((F(91, 100), F(124, 100)),)*3]
    count = 0
    while stack:
        box = stack.pop()
        if quadratic_box(box):
            count += 1
            continue
        i = max(range(3), key=lambda j: box[j][1]-box[j][0])
        a, b = box[i]
        assert b-a > F(1, 10000), box
        for part in ((a, (a+b)/2), ((a+b)/2, b)):
            stack.append(box[:i]+(part,)+box[i+1:])
    print("Taylor", count)


def vector(i, j):
    # Coordinates are in units 1/2 and sqrt(3)/2, rows descend.
    x = 2*(j % 4 - i % 4) + (j//4) % 2 - (i//4) % 2
    return (x+4) % 8 - 4, i//4 - j//4


def mesh(rows):
    edges = []
    for i, j in combinations(range(4*rows), 2):
        h, k = vector(i, j)
        if h*h+3*k*k == 4:
            edges.append((i, j))
    return edges


def triples(edges):
    for i, j, k in combinations(range(12), 3):
        t = [(j, k), (i, k), (i, j)]
        if all(p in edges for p in t):
            a, b = vector(i, j)
            c, d = vector(i, k)
            assert abs(a*d-b*c) == 2
            yield t if a*d > b*c else t[::-1]


N = 10000
DATA = (
    ((0, 1), 1, 5536, (2500, 0, 0), (
        0, -3344, 4156, 2500, 0, -685, 0, -971, 3185, 0, 2500, 0,
        0, 3344, 0, -81, 2500, 0, 81, -2419, 0, 685, -1896, 0,
        0, -2054, 1290, 0, 971, -1290, 1290, 0, 0, 0, 365, -2054,
        -2054, 0, 0, -365, 1896, 0, 365, 0, 0, 0, 0, 2261,
    )),
    ((4, 5), 1, 3717, (0, 2500, 0), (
        -681, 0, 0, 0, 0, -294, 0, -387, 294, 3069, 0, 0,
        0, -681, 3069, 956, 0, 0, -956, 2113, 0, 0, 956, -294,
        0, -681, 3069, 2113, 0, -956, 3069, 0, 0, 294, 0, -387,
        -681, 0, 0, 0, 956, -294, -294, 0, 0, 0, 0, 956,
    )),
    ((0, 4), 1, 3438, (2500, 0, 0), (
        2060, 0, -2500, 2500, 0, -680, 0, -2260, 3180, 0, 694, -1806,
        -1806, 254, 0, 0, 2386, -114, 0, -694, 114, 680, -1706, 0,
        -1115, 0, 254, 0, 2260, -1369, 1369, 0, 0, -1115, 808, 0,
        1115, 0, 0, -1923, 1706, 0, 1923, 0, 0, 0, 0, 3629,
    )),
    ((0, 4), -1, 3716, (1709, 0, 791), (
        4429, 0, -1709, 1709, 0, -755, 0, -1398, 2464, 2719, 0, -1709,
        -4428, 1, 0, 36, 0, -1709, -1745, 974, 0, 0, 36, -755,
        1028, -1, 0, -1398, 0, 421, -1028, 791, 0, 238, -974, 0,
        -238, 791, 0, 421, -791, 0, -421, 791, 0, 791, 0, -421,
    )),
)


def identity(edges, faces, edge, z, c, sign, scale):
    lhs = {(i, j): (z[i//4] if i//4 == j//4 else 0) for i, j in edges}
    slope = dict.fromkeys(edges, 0)
    width = dict.fromkeys(edges, 0)
    for j, t in enumerate(faces):
        a = c[3*j:3*j+3]
        for i, e in enumerate(t):
            lhs[t[(i+1) % 3]] += a[i]
            lhs[t[i-1]] -= a[i]
            slope[e] += sign*(3*a[i]-sum(a))
            width[e] += max(a)-min(a)
    assert all(lhs[e] == scale*(e == edge) for e in edges)
    return slope, width


def transport():
    edges = mesh(3)
    faces = list(triples(edges))
    assert len(edges) == 28 and len(faces) == 16
    assert 3*577350**2 < S**2 < 3*577351**2
    cells = [(x, x+100, floor_price(S+x, S+x+100))
             for x in range(-90000, 240000, 100)]
    assert [(d[0], d[1]) for d in DATA] == [
        ((0, 1), 1), ((4, 5), 1), ((0, 4), 1), ((0, 4), -1)]
    for edge, sign, lam, z, c in DATA:
        assert lam >= 0 and min(z) >= 0 and 4*sum(z) == N and len(c) == 48
        slope, width = identity(edges, faces, edge, z, c, sign, N)
        total = 2*lam*550000*S
        for e in edges:
            def upper(x, y, w):
                t = max(slope[e]*x, slope[e]*y)
                lin = t*(577351 if t >= 0 else 577350)
                return 2*lin+3*width[e]*max(x*x, y*y)-2*lam*w*S
            total += max(upper(*cell) for cell in cells)
        bound = -(-total//(2*N*S))
        print("transport", edge, sign, bound)
        assert bound <= (338000 if edge == (0, 1) else 239000)


def patch(top, weighted):
    # Scale by 2400. Delete both coordinates of vertex zero.
    d = 960 if weighted else 508
    matrix = [[0]*40 for _ in range(40)]
    for i, j in mesh(5):
        h, k = vector(i, j)
        count = 1 if not k and (i >= 16 or (i < 4 and not top)) else 2
        p = (220 if top and j < 4 else 160) if weighted else 100
        for s, t in product(range(2), repeat=2):
            value = 3*d*(h, k)[s]*(h, k)[t]
            if s == t:
                value -= (12, 4)[s]*p
            for u, v in product((i, j), repeat=2):
                matrix[2*u+s][2*v+t] += (1 if u == v else -1)*count*value
    a = [row[2:] for row in matrix[2:]]
    assert a == list(map(list, zip(*a)))
    prev = 1
    for i in range(38):
        pivot = a[i][i]
        assert pivot > 0
        for j in range(i+1, 38):
            for k in range(i+1, 38):
                x = pivot*a[j][k]-a[j][i]*a[i][k]
                assert x % prev == 0
                a[j][k] = x//prev
        prev = pivot


def korn():
    for top, weighted in product((False, True), repeat=2):
        patch(top, weighted)
    print("Korn", 4, "x", 38, "positive pivots")


def root(x):
    """Lower square root to twelve places."""
    return F(isqrt(10**24*x.numerator//x.denominator), 10**12)


def bounds():
    a, u, e = F("1.00466"), F("1.24"), F(".00466")
    alpha, high = F("1.06091"), F("1.061")
    assert F(".95")*F(".98")+5*F(".023") < F("1.047")
    assert F(".85")*F(".98")+7*F(".03") < F("1.047")
    assert F(".262")-5*F(".0234") > F(".8")*F(".18")
    assert F(".93")**8/32 < F(1, 36)
    assert u**8*F(".55")/36 < (2*F(".147"))**2
    t = F(".415")
    for x in (t, F("1.571")):
        assert x-F(".147")*x-x**3/6 > F(".338")
    assert F(".239")+F(".147")*t+t**3/6 < F(".315")
    assert F("2.26")**2 > F("5.08")

    # Short steps. A lower bound for the radial second derivative
    # at the high end of the interpolation segment.
    v = lambda r: (1-alpha/r**6)**2-1
    dv = lambda r: 12*alpha/r**7*(1-alpha/r**6)
    dd = lambda r: 156*alpha**2/r**14-84*alpha/r**8
    assert 12*high*(high-1) < F(".78") and 312*alpha > 84*u**6
    assert F("1.229")**6 < 13*alpha/4 < u**6
    assert dd(a) > 78 and dd(u)+F("7.34") < F(".04")
    # At the minimum r^6=13 alpha/4 the curvature is -36 alpha/r^8.
    assert 36*alpha < F("7.34")*F("1.229")**8
    assert 2*(v(u)-v(a)-dv(a)*(u-a))/(u-a)**2-F(".04") > F("21.2")
    K = F("22.72")
    assert F("22.5")*a*a < K < F("21.2")+F("1.6")
    assert u < 78/(78-K)
    for h, beta in [(t, F("2.2")), (F(".315"), F("1.6"))]:
        assert F(".78")+K*78/(78-K)*(h+e)**2/4 < beta

    # Chords across a shared side. The second root is rounded up.
    assert 1/(1-u**2/(4*F(".91")**2)) < F("1.4")**2
    for j in range(1000, 1240):
        c, C = F(j, 1000), F(j+1, 1000)
        w = 36*(c-1)**2/c**8
        bound = 2*root(1-C*C/4)-F("1.4")*(root(2*(F(".55")-w))+F("1e-12"))/6
        assert bound > F(".82")*F("1.732051")
    assert F("1.732051")**2 > 3 and 3*F(".578")**2 > 1
    assert (1-t*t/2)*(1-F(".525")/6) > F(".833") and 2*F(".525")**2 > F(".55")
    h = F(".315")
    assert F(".91")*(1-h*h/2-F(".578")*h) > F(".69")
    assert F(".91")*(1-t*t/2) > F(".69")

    # Losses from the three groups of shells.
    assert F(".82")**2*3 > F("1.31")**2 and F(".69")**2*7 > F("1.31")**2
    assert 4*F("1.31")**6 > 13*high
    for m, upper in [(F(".82"), 139), (F(".833"), 144), (F(".69"), 283)]:
        b = lambda j: (m**(-j)-1+j*(m-1))/(1-m)**2
        extra = 2*alpha**2*b(12)/(27 if upper == 139 else 64)
        assert 4*high*b(6)-(extra if upper != 283 else 0) < upper
    assert F(".00548")**2 < 3*F(".0032")**2
    part = F(139, 9)+144*F(3, 64)+283*(F(".188")-F(1, 9)-F(3, 64))
    loss = part*(1+F(".0032")*F("2.26"))**2/3
    gain = F("22.5")*(1-e*F("2.26"))**2-F("9.6")
    assert loss < F("10.38") and gain > F("12.42")
    assert 6*F("2.26")/F(".91")**4 < F("19.8")
    assert 8*36*e*F(".00548") < F(".086")**2
    assert F("1.02")*((F(".36")-F(".086"))/F("19.8"))**2 > F(".00019")
    assert 4*(F("5.155502")-4*F(".445")-F(".55"))*F("3.3808") < F("6.182")**2
    print("twice the excess > 2.04 B for positive B")


def uniform():
    """Seven percent, with no assumption on the total or local price."""
    edges = mesh(3)
    faces = list(triples(edges))
    tests = [
        ((0, 1), (2, 0, 0),
         [3, 0, 6, 3, 1, 0, 0, 0, 3, 3, 2, 0,
          0, 3, 3, 1, 2, 0, 0, 1, 1, 1, 0, 0], 9, F("12.375")),
        ((4, 5), (0, 2, 0),
         [-1, 0, 0, 0, 0, -1, 0, 0, 1, 1, 0, 0,
          1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 1, -1,
          -2, -4, 0, 2, 0, 0, 0, -2, -2, 0, 0, -2,
          0, 2, 2], 8, F("12.375")),
        ((0, 4), (2, 0, 0),
         [2, 0, -2, 0, -2, -4, 0, 0, 4, 2, 2, 0,
          0, 2, 2, 0, 2, 0, 0, 0, 0, 2, 0, 0], 8, F("11.25"))]
    l, u, d = F(".93"), F("1.07"), F(".07")
    x, y = F(22, 49), F("0.628")
    assert x-x**3/6+x**5/120 < l/(2*u) and y-y**3/6 > u/(2*l)
    assert 2*l*l > u*u
    for e, z, c, a, b in tests:
        assert sum(z) == 2 and min(z) >= 0
        v, g = identity(edges, faces, e, z, c+[0]*(48-len(c)), 1, 8)
        assert sum(map(abs, v.values())) == 8*a
        assert 3*sum(g.values()) == 16*b
        value = a*F(".577351")*d+b*d**2
        assert value < (F(".425") if e == (0, 1) else F(".384"))
    h, t = F(".477"), F(".437")
    for x in (h, F("1.571")):
        assert x-d*x-x**3/6 > F(".425")
    assert F(".384")+d*h+h**3/6 < t
    assert F("30.7")*F("1.00466")**2 < 31
    alpha = F("1.06091")
    a = F("1.00466")
    v = lambda r: (1-alpha/r**6)**2-1
    dv = lambda r: 12*alpha/r**7*(1-alpha/r**6)
    assert 2*(v(u)-v(a)-dv(a)*(u-a))/(u-a)**2 > 31
    for x, beta in [(h, F("3.8")), (t, F("3.3"))]:
        assert F(".78")+31*F(78, 47)*(x+F(".00466"))**2/4 < beta
    assert F(5, 6)*F("9.6")+F(59, 30)*F("5.08") < 18
    assert F("30.7")*(1-F(".00466")*F("2.26"))**2-18 > F("12.05")
    assert 4*l*l-u*u > 3*F(".878")**2
    assert l*(1-h*h/2) > F(".824") and l*(1-t*t/2-F(".578")*t) > F(".605")
    assert 7*F(".605")**2 > F("1.31")**2
    for m, r6, coeff in [(F(".878"), 27, 116), (F(".824"), 64, 148),
                         (F(".605"), 0, 464)]:
        J = lambda k: (m**(-k)-1+k*(m-1))/(1-m)**2
        assert 4*F("1.061")*J(6)-(2*alpha**2*J(12)/r6 if r6 else 0) < coeff
    part = F(116, 9)+148*F(3, 64)+464*(F(".188")-F(1, 9)-F(3, 64))
    assert part*(1+F(".0032")*F("2.26"))**2/3 < F("11.42")
    print("seven percent", "twice the excess >= 0.63 B")


if __name__ == "__main__":
    fans()
    taylor()
    transport()
    korn()
    bounds()
    uniform()
