"""Local concentration and strain, Part XXX of Triangular Grids.

All bounds are checked with integers and rational numbers. Floating point
only suggests the centres of angle intervals, checked by the cosine rule.
"""
from fractions import Fraction as F
from functools import lru_cache
from heapq import heappop, heappush
from itertools import product
from math import acos, pi
from elastic import mesh, triples, vector, cos_bounds, price, S

if not __debug__:
    raise RuntimeError("assertions must be enabled")

N = 100000
# Target, sign (zero for a length test), price coefficient, row weights,
# bound or tested length, then the three angle and three length coefficients.
TABLE = (
    ((0, 1), 1, 28993, (25000, 0, 0), 318000, (
        (0, -68671, 6329, 0, 37132, -29210),
        (4111, -20889, 0, -10465, 9267, 0),
        (0, -2218, 4111, -37132, -9267, -2547),
        (19286, 0, -25000, 0, 16786, 27023),
        (-44286, 24385, 0, 31903, -16786, 29210),
        (4778, 0, -25000, 0, -2947, 25383),
        (-19286, 0, 10492, 23994, 2947, -27023),
        (-4778, 0, 16111, 10513, 10465, -25383),
        (15, -24385, 0, -31903, 13456, -192),
        (-15, 2203, 0, 0, -1270, 2547),
        (-15, 0, 0, 0, -13456, 1270),
        (13908, 0, -10492, -23994, 7286, 12910),
        (-24400, 0, 0, 0, -7286, 192),
        (0, 2203, -13908, -10513, -411, 7114),
        (-13908, 0, 0, 0, 411, -12910),
        (0, 0, 2203, 0, -7114, 0),
    )),
    ((4, 5), 1, 34448, (750, 23500, 750), 270000, (
        (-24645, 750, 0, 0, 190, 8638),
        (750, 0, -7339, 2023, -12053, 0),
        (0, -16556, 8089, -190, 12053, -14359),
        (12105, 0, -750, 0, -13464, 3330),
        (0, -25395, 12855, 0, 13464, -8638),
        (4411, 0, -750, 0, 6603, -2620),
        (-5161, 6944, 0, 14359, -6603, -3330),
        (0, 4411, -7339, 0, -2023, 2620),
        (0, -25395, 12855, 0, 13464, -8638),
        (6944, 0, -5161, -6603, -3330, 14359),
        (12105, 0, -750, 0, -13464, 3330),
        (8089, 0, -16556, -14359, -190, 12053),
        (-24645, 750, 0, 0, 190, 8638),
        (0, 4411, -7339, 0, -2023, 2620),
        (-7339, 750, 0, 0, 2023, -12053),
        (0, -750, 4411, 6603, -2620, 0),
    )),
    ((0, 4), 1, 27260, (0, 0, 25000), 229000, (
        (28908, 0, 0, 0, 11004, 5339),
        (0, 0, -20848, -4915, -39710, 0),
        (0, -50244, 20848, -11004, 39710, -39396),
        (6114, 0, 0, 0, 16759, -5161),
        (-6114, 22794, 0, 7152, -16759, -5339),
        (-9663, 0, 0, 0, 3127, -11667),
        (0, 6114, -9663, -5578, -3127, 5161),
        (9663, 0, -11185, -21259, 4915, 11667),
        (0, -6623, 16171, -7152, 18376, -23677),
        (-8829, 41415, 0, 10071, -38544, 39396),
        (0, 8829, -16171, 0, -18376, 38544),
        (-2600, 0, 15777, 5578, 12528, -23521),
        (0, 6623, -18377, 0, -12528, 23677),
        (-16415, 0, 11185, 21259, 4593, -30925),
        (2600, 0, -25000, 0, -4593, 23521),
        (0, -25000, 16415, -10071, 30925, 0),
    )),
    ((0, 4), -1, 22940, (25000, 0, 0), 229000, (
        (-36118, 0, 25000, 0, 6676, -38104),
        (-25000, 0, 12669, 18638, 8723, 0),
        (0, 1213, -37669, -6676, -8723, 13853),
        (-10940, 0, 25000, 0, -3854, -23374),
        (35940, -178, 0, -29354, 3854, 38104),
        (0, -13161, 11839, 0, 8532, -7609),
        (10940, 0, -899, -12109, -8532, 23374),
        (-12669, 492, 0, 1314, -18638, 7609),
        (-11290, 178, 0, 29354, -7620, -7716),
        (1213, 0, -10077, -6059, -5550, -13853),
        (11290, 0, 0, 0, 7620, 5550),
        (-10569, 0, 899, 12109, -5654, -6131),
        (11468, 0, 0, 0, 5654, 7716),
        (-10077, 0, 492, -1314, -5108, -5286),
        (10569, 0, 0, 0, 5108, 6131),
        (0, 0, 10077, 6059, 5286, 0),
    )),
    ((0, 4), 0, 100000, (0, 0, 0), 1290000, (
        (57662, 0, 0, 0, -113614, -3850),
        (0, 0, -50553, -1837, 35995, 0),
        (-50553, 57662, 0, 113614, -35995, -31103),
        (14271, 0, 0, 0, 36686, -3267),
        (-14271, 43391, 0, 4235, -36686, 3850),
        (-7941, 0, 0, 0, 8218, -28807),
        (0, 14271, -7941, 681, -8218, 3267),
        (7941, 0, -42612, -2011, 1837, 28807),
        (-14271, 0, 43391, -4235, -10750, -36686),
        (57662, -50553, 0, -36050, 32098, 31103),
        (57662, 0, 0, 0, 10750, -32098),
        (0, -7941, 14271, -681, 3267, -8218),
        (14271, 0, 0, 0, -3267, 36686),
        (7941, -42612, 0, 2011, 28807, -1258),
        (-7941, 0, 0, 0, -28807, 8218),
        (0, 0, -50553, 36050, 1258, 0),
    )),
    ((4, 5), 0, 100000, (0, 0, 0), 1220000, (
        (106961, 0, 0, 0, 28070, 77806),
        (0, 0, 41193, 27654, 60136, 0),
        (0, 65768, -41193, -28070, -60136, 2089),
        (106961, 0, 0, 0, 77806, 28070),
        (-106961, 0, 0, -161894, -77806, -77806),
        (41193, 0, 0, 0, 65918, 27654),
        (-41193, 65768, 0, 2089, -65918, -28070),
        (-41193, 0, 0, -1007, -27654, -27654),
        (-106961, 0, 0, 161894, -77806, -77806),
        (65768, 0, -41193, -66074, -28070, -2089),
        (106961, 0, 0, 0, 77806, 28070),
        (-41193, 0, 65768, -2089, -28070, -66074),
        (106961, 0, 0, 0, 28070, 77806),
        (-41193, 0, 0, 1007, -27498, -19067),
        (41193, 0, 0, 0, 27498, 66074),
        (0, 0, 41193, 66074, 19067, 0),
    )),
)


@lru_cache(None)
def angle(a, b, c):
    num = b*b+c*c-a*a
    den = 2*b*c
    d = round((acos(num/den)-pi/3)*S)
    assert den*cos_bounds(d+30)[1] <= num*S <= den*cos_bounds(d-30)[0]
    return d


@lru_cache(None)
def curvature(a):
    # Upper bound for positive second derivative of w on either smooth branch.
    p = 36*max(0, 42*a*a-112*a*S+72*S*S)*S**8
    return -(-p//a**10)


@lru_cache(None)
def points(a, b, c):
    return (angle(a, min(b, c), max(b, c)), angle(b, min(a, c), max(a, c)),
            angle(c, min(a, b), max(a, b)))


def face_bound(row, prices, low, tol):
    # Work in units of 1/(2*N*S). Each side interval stays on one branch.
    x, y, z, p, q, r = row
    norm = abs(x)+abs(y)+abs(z)
    if not any(row):
        return 0, 0
    u, v, w = prices
    cache = {}

    def corner(a, b, c):
        key = a, b, c
        if key not in cache:
            A, B, C = points(a, b, c)
            value = x*A+y*B+z*C+30*norm+p*(a-S)+q*(b-S)+r*(c-S)
            cache[key] = 2*value-u*endpoint(a)-v*endpoint(b)-w*endpoint(c)
        return cache[key]

    heap = []
    best = -10**18

    def add(box):
        nonlocal best
        val = max(corner(*t) for t in product(*box))
        best = max(best, val)
        errs = [(16*norm+pr*curvature(a))*(b-a)**2
                for pr, (a, b) in zip(prices, box)]
        upper = val + (sum(errs)+8*S-1)//(8*S)
        heappush(heap, (-upper, box, errs.index(max(errs))))

    intervals = [((a, 930000), (930000, 1310000)) if a < 930000
                 else ((a, 1310000),) for a in low]
    for box in product(*intervals):
        add(box)
    splits = 0
    while -heap[0][0] > best+tol*2*N:
        _, box, j = heappop(heap)
        a, b = box[j]
        m = (a+b)//2
        assert a < m < b
        for part in ((a, m), (m, b)):
            add(box[:j]+(part,)+box[j+1:])
        splits += 1
    return -heap[0][0], splits


@lru_cache(None)
def endpoint(r):
    # Either side of the jump may be used at 0.93.
    return price(r) if r != 930000 else 32*70000**2*S**7//r**8


def certificates():
    edges = mesh(3)
    faces = list(triples(edges))
    assert len(edges) == 28 and len(faces) == 16
    assert [(e, s, m) for e, s, l, z, m, c in TABLE] == [
        ((0, 1), 1, 318000), ((4, 5), 1, 270000),
        ((0, 4), 1, 229000), ((0, 4), -1, 229000),
        ((0, 4), 0, 1290000), ((4, 5), 0, 1220000)]
    for e, sign, lam, z, cap, rows in TABLE:
        assert len(rows) == 16 and 4*sum(z) == abs(sign)*N
        assert lam > 0 and min(z) >= 0
        lhs = {(i, j): (sign*z[i//4] if i//4 == j//4 else 0) for i, j in edges}
        lin = dict.fromkeys(edges, 0)
        count = {q: sum(q in t for t in faces) for q in edges}
        assert set(count.values()) == {1, 2}
        total = 2*lam*700000
        splits = 0
        for t, row in zip(faces, rows):
            for i in range(3):
                lhs[t[(i+1) % 3]] += row[i]
                lhs[t[i-1]] -= row[i]
                lin[t[i]] += row[i+3]
            low = [cap if not sign and f == e else 900000 for f in t]
            prices = [2*lam//count[f] for f in t]
            value, n = face_bound(row, prices, low, 40 if sign else 180)
            total += value
            splits += n
        assert all(lhs[f] == sign*N*(f == e) and lin[f] == 0 for f in edges)
        bound = -(-total//(2*N))
        print("dual", e, sign, bound, splits, flush=True)
        assert bound <= cap if sign else bound < 0


def metric():
    # Sigma_min(F) >= .79 by concavity of the least metric eigenvalue
    # in the three squared side lengths. Units here are ten-thousandths.
    stack = [((9000, 13100),)*3]
    good = excluded = 0
    while stack:
        box = stack.pop()
        if sum(min(endpoint(100*a), endpoint(100*b),
                   endpoint(930000) if a <= 9300 <= b else S,
                   0 if a <= 10000 <= b else S) for a, b in box) > 700000:
            excluded += 1
            continue
        for a, b, c in product(*box):
            x, y, z = a*a, b*b, c*c
            r = x+y+z-3*7900**2
            if min(r, r*r-2*((x-y)**2+(y-z)**2+(x-z)**2)) < 0:
                break
        else:
            good += 1
            continue
        j = max(range(3), key=lambda i: box[i][1]-box[i][0])
        a, b = box[j]
        m = (a+b)//2
        assert a < m < b
        for part in ((a, m), (m, b)):
            stack.append(box[:j]+(part,)+box[j+1:])
    print("metric", good, excluded)


def length_angles():
    assert price(900000) > 700000
    # sin(phi) > .63 by the upper cosine at incident endpoints and
    # the lower cosine 1-c^2/(2ab).
    low, high = F(".90"), F("1.31")
    m = max(abs((a*a+b*b-c*c)/(2*a*b))
            for a, b, c in product((low, high), repeat=3))
    assert 1-m*m > F(".63")**2
    assert 1-high**2/(2*low**2) > -F(".06")
    assert (high**2-low**2)/low**4 < F("1.4")
    assert 1/low**2 < F("1.4")
    assert F("1.4")/F(".63")+1/(F(".63")**3*low**2) < 8
    # Weighted row sine sum.
    for r in range(900000, 1310000, 100):
        val = 0 if r <= S <= r+100 else min(endpoint(r), endpoint(r+100))
        assert max(abs(r-1015000), abs(r+100-1015000))*100 <= 68*val+2500000
    assert (F(".68")*F(".7")/4+F(".025"))/F("1.015") < F(".142")
    for x in [F(".382"), F("1.571")]:
        assert x-F(".142")*x-x**3/6 > F(".318")
    assert F(".142")*F(".382")+F(".382")**3/6 < F(".064")


def chord():
    for h, d, l, u, s in [(".382", ".293", ".90", "1.31", ".79"),
                          (".477", ".437", ".93", "1.07", ".878")]:
        h, d, l, u, s = map(F, (h, d, l, u, s))
        assert s-u*(h*h+2*d*d)/6 > F(".72")
        assert l*(1-h*h/2) > F(".824")
    assert 3*F(".79")**2 > F("1.31")**2
    assert 7*F(".72")**2 > F("1.31")**2
    for m, r6, k in [(F(".79"), 27, 154), (F(".824"), 64, 148),
                     (F(".72"), 0, 244)]:
        J = lambda a: (m**(-a)-1+a*(m-1))/(1-m)**2
        assert 4*F("1.061")*J(6)-(2*F("1.06091")**2*J(12)/r6 if r6 else 0) < k
    loss = F(154, 9)+148*F(3, 64)+244*(F(".188")-F(1, 9)-F(3, 64))
    assert loss*(1+F(".0032")*F("2.26"))**2/3 < F("10.61")


def short():
    lo, hi = F("1.06091"), F("1.061")
    v = lambda r: (1-hi/r**6)**2-1
    dv = lambda r: 12*lo/r**7*(1-lo/r**6)
    dd = lambda r: 156*lo**2/r**14-84*lo/r**8
    assert F(".866025")**2 < F(".75") < F(".866026")**2
    assert (F(".866025")+F(".00465"))**2+F(".25") > F("1.004")**2
    assert (F(".866026")+F(".00466"))**2+F(".25") < F("1.00405")**2
    assert F(".00548")-F(".00465") == F(".00083")
    assert dd(F("1.00466")) > 78
    assert 12*hi*(hi-1) < F(".78")
    assert 12*hi/F("1.004")**7*(hi/F("1.004")**6-1) < F(".45")
    # A, final ceiling, radial coefficient, rotation, negative slope bound,
    # longitudinal gain and vector cost in the primitive unit direction.
    for data in [
        ("1", "1.31", "17.8", ".382", ".78", "19.6", "1.8"),
        ("1", "1.22", "24", ".334", ".78", "25", "1.85"),
        ("1.00405", "1.29", "17.5", ".296", ".45", "18.5", "1"),
        ("1.00083", "1.29", "18.8", ".296", ".78", "20.1", "1.375"),
        ("1.00466", "1.07", "31", ".44", ".78", "30.7", "3.3"),
        ("1", "1.07", "31", ".477", ".78", "30.7", "3.8")]:
        a, u, c, h, m, k, beta = map(F, data)
        assert a**6 < lo and u**6 > hi
        assert 2*(v(u)-v(a)-dv(a)*(u-a)) > c*(u-a)**2
        assert k <= c+beta and u <= 78/(78-k)
        assert m+k*78/(78-k)*h*h/4 < beta
    for x, y, a, b in [("18.5", "1", "18.4", "1.05"),
                        ("20.1", "1.375", "19.8", "1.4"),
                        ("30.7", "3.3", "30.3", "3.35")]:
        assert F(a)*F("1.005") <= F(x)
        assert F(b) >= F(y)+201*F(a)*F(".00233")**2


def patch(top, states):
    # states[i] refers to the triple centred at local row i, i=0,...,4.
    # At the top the dummy first state duplicates the second.
    mat = [[0]*40 for _ in range(40)]
    for i, j in mesh(5):
        h, k = vector(i, j)
        t = i//4
        count = 1 if not k and (t == 4 or (t == 0 and not top)) else 2
        if not k:
            if t == 0 and top:
                gain, cost = (3070, 380) if states[1] else (1960, 180)
            else:
                gain, cost = (3070, 330) if states[t] else (2500, 185)
        elif states[t] or states[t+1]:
            gain, cost = 3030, 335
        elif t == 0 and top:
            gain, cost = 1840, 105
        else:
            gain, cost = 1980, 140
        for a, b in product((0, 1), repeat=2):
            x = 3*(gain-1155)*(h, k)[a]*(h, k)[b]
            if a == b:
                x -= (12, 4)[a]*cost
            for u, v in product((i, j), repeat=2):
                mat[2*u+a][2*v+b] += (1 if u == v else -1)*count*x
    p = [row[2:] for row in mat[2:]]
    assert p == list(map(list, zip(*p)))
    prev = 1
    for i in range(38):
        pivot = p[i][i]
        assert pivot > 0, (top, states, i)
        for j in range(i+1, 38):
            for k in range(i+1, 38):
                x = pivot*p[j][k]-p[j][i]*p[i][k]
                assert x % prev == 0
                p[j][k] = x//prev
        prev = pivot


def rigidity():
    for word in product((0, 1), repeat=5):
        patch(False, word)
        if word[0] == word[1]:
            patch(True, word)
    print("rigidity", 48, "x", 38, "positive pivots")
    assert F("11.55")-F("10.61") == 2*F(".47")
    assert 4*(F("5.155502")-4*F(".445")-F(".7"))*F("3.3808") < F("6.016")**2


if __name__ == "__main__":
    certificates()
    length_angles()
    metric()
    chord()
    short()
    rigidity()
    print("coupled comparison passed")
