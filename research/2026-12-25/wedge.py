"""Part LII. Chords of a forward boundary with two percent unit tolerance.
Integer and rational inequalities only. Run with assertions enabled.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from cones import (U, J, L, R, pi3, change, downroot, directions,
                   report, cosine, tail, b, mu, ceilq, slope, inventory)
from corners import cosdeg

if not __debug__:
    raise RuntimeError("Enable Python assertions.")

eps, rho = F(5, 3)*F(".0404"), F(".380")
lo, hi = F(".9657"), F("1.0332")
bl, bu = F(".866025403784"), F(".866025403785")
assert bl**2 < F(3, 4) < bu**2
assert lo*lo < 1-eps and hi*hi > 1+eps
assert 2*eps < (1-eps)*rho*rho
assert (F("1.02")**2-F(".98")**2)/(2*F(".98")) < F(".041")
assert F(".98")**2-F(".551")**2 > F(".810")**2
assert F("1.02")**2-F(".449")**2 < F(".917")**2
assert F(".082")**2+F(".107")**2 < F(".135")**2
assert 160*hi < 180*lo


def sub(a, b):
    return a[0]-b[0], a[1]-b[1]


def times(v, k):
    return v[0]*k, v[1]*k


def sq(v):
    return v[0]**2+F(3, 4)*v[1]**2


def upper(v):
    # Squared Lipschitz bound in the indicated lattice direction.
    x, y = v
    n = sq(v)
    weights = [(k*k-n)/3 for k in (2*x, x+F(3, 2)*y, -x+F(3, 2)*y)]
    assert sum(weights) == n
    return n*F("1.0004")+F(".04")*sum(map(abs, weights))


@lru_cache(None)
def cosup(hundredths):
    return cosdeg(F(hundredths, 100))[1]


def cap(a, b, q):
    # a,b lower lengths, q upper squared distance between tips.
    # Minimize the squared opposite length over both infinite rays.
    a, b = max(a, b), min(a, b)
    def ok(i):
        c = cosup(i)
        y = max(b, c*a)
        return q < a*a+y*y-2*c*a*y
    x, y = 0, 16000
    assert ok(y)
    while y-x > 1:
        z = (x+y)//2
        if ok(z):
            y = z
        else:
            x = z
    return y


p = F(".34")
g = F(".21")
rates = [(".34", "1.7322", ".44", ".014", ".929"),
         (".21", ".57736", "1.09", ".013", ".951")]
T = F("1.08")
H = F(".947")


def rates_check():
    assert 2*bu < F("1.7322") and 3*F(".57736")**2 > 1
    for k, row in enumerate(rates):
        v, s, r, f0, c = map(F, row)
        cost = change(eps, rho, lo, hi, s, v, 1/v, (T, r), f0)
        assert 1-eps-cost**2*v/(1-v)**2 > c*c
        assert cost < F(289257 if k else 297443, 10**6)
        if not k:
            z = F(".155")
            assert cost < 2*lo*(z-z**3/6)
        print("bar, change up, radius down in millionths",
              k, (cost*10**6).__ceil__(),
              int(10**6*downroot(1-eps-cost**2*v/(1-v)**2)))


def side():
    # Coordinates here and in fan() represent (x, sqrt(3)y/2).
    y = F(".1325")
    x = F(3, 2)*y
    E = (x, y)
    start = (1-2*x, F(0))
    end = times(E, p-1)
    path = [start, (F(".449"), F(".2714")), (F(".0237"), F(".2714")),
            (F("-.084"), F(".0854")), (F("-.141"), F("-.03464")), end]
    back = [start, (F(0), F("-.09")), end]
    def clearances(x, y):
        return y, x-y/2, 1-x-y/2
    for a, b in path+back:
        for s, t in zip(clearances(*E), clearances(x+a, y+b)):
            assert 3*s*t > rho*rho*sq((a, b))
    # All return bars and steps stay away from the opposite support.
    # In a disk about the left corner of radius .23, its clearance
    # is at least b-.23. Reflect for the other corner.
    assert 2*bu*y < F(".23")
    assert p**2*(T*T+F(".44")**2) < 1
    assert 4*(bl-F(".23"))**2 > rho*rho*F(".46")**2
    def sweep(pts, sign):
        slots = []
        for v, w in zip(pts, pts[1:]):
            assert sign*(v[0]*w[1]-v[1]*w[0]) > 0
            slots.append(cap(lo*downroot(sq(v)), lo*downroot(sq(w)), upper(sub(v, w))))
        print("hinge upper hundredths", slots, sum(slots))
        return sum(slots)
    assert sweep(path, 1) == 22852
    assert sweep(back, -1) == 18554
    # Initial turn at most 48.60 degrees and each later change <= .310.
    value = lo*(1-2*x)
    c = F(0)
    for m in range(12):
        t = cosine(pi3*F("48.60")/60+F(".310")*m)
        c += (1-p)*p**m*t*(lo if t >= 0 else hi)
    c -= hi*p**12
    assert c > 0
    value += 4*bl*y*c
    print("side lower millionths", int(value*10**6))
    assert value > F(".81230")


def shields():
    # Sector about each spoke is checked in rates_check().
    # Here test the outer support of the cone from the endpoint.
    for idx, coef, a, b in ((0, H*bu, F(1), F(0)), (1, H, bu, F(".5")),
                             (1, H*bu, F(".5"), bu), (1, H, F(0), F(1))):
        r = F(rates[idx][2])
        v = F(rates[idx][0])
        points = [(F(1), F(0)), (v, F(0)), (v*v, F(0)), (v*T, v*r), (v*T, -v*r)]
        def clearance(z):
            d = bl/coef-a*z[0]-b*abs(z[1])
            assert d > 0
            return d
        for z, w in combinations(points, 2):
            d2 = (z[0]-w[0])**2+(z[1]-w[1])**2
            assert 4*clearance(z)*clearance(w) > rho**2*d2, (idx, coef, z, w)
    # At 150 degrees use the union of the two endpoint cones.
    assert g**2*(T**2+F("1.09")**2) < 1
    assert (1+rho)*H < 2*F(".82")**2


def fan():
    # In the coordinates of side(), remove the factor lambda^i
    # from each point, i=0,0,0,0,1,2,3,4,4,4,4.
    z = (F(1), F(0))
    u, v = F(3, 4), F(1, 2)
    points = [z]+[times(pair, H) for pair in
                  [(u, v), (v, 1), (0, 1), (-v, 1), (-u, v),
                   (-1, 0), (-u, -v), (-v, -1), (0, -1)]]+[(v, F(-1))]
    A = F(".812")
    c = [A, F(".929")]+[F(".951")]*7+[F(".929"), A]
    assert A-F("1.02")*F(".82")**4 > F(".34")
    # Consecutive even spokes. Scale the larger nominal one to one.
    assert max(hi-A, hi-H*F(".951"), hi-F(".951")*F(".82")**2) < F(".40")
    assert F(".54")**2*F(".75") > F(".40")**2+hi**2*F(".20")**2

    def part(j, a, b):
        x, y = points[j], points[j+1]
        first = c[j]*downroot(sq(x))
        last = a*c[j+1]*downroot(sq(y))
        q = max(upper(sub(x, times(y, k))) for k in (a, b))
        return cap(first, last, q)
    fixed = [part(j, F(1), F(1)) for j in (0, 1, 2, 7, 8, 9)]
    print("six fixed angles in upper hundredths", fixed)
    best, largest = F(1), 0
    for i in range(8200, 10000):
        a, b = F(i, 10000), F(i+1, 10000)
        steps = fixed[:3]+[part(j, a, b) for j in range(3, 7)]+fixed[3:]
        assert max(steps) < 6000
        total = sum(steps)
        largest = max(largest, total)
        delta = 36000-total
        assert 0 < delta < 5000
        def sn(a):
            return cosdeg(90-F(a, 100))[0]
        x, y = a**4, b**4
        n = max(1-t+t*t for t in (x, y))
        diff = max(0, A-F("1.02")*y)
        d2 = max((A*sn(delta))**2,
                 diff*diff+4*A*A*x*sn(F(delta, 2))**2)
        best = min(best, d2/n)
    print("maximum sweep in hundredths, chord in lower millionths",
          largest, int(downroot(best)*10**6))
    assert largest == 34010 and best > F(".34552")**2


def four():
    # Section 625. Keep the varying length in the angle test.
    # The quadratic upper forms all dominate its second derivative.
    assert 1-F(5, 3)*F(".0404") > F(".951")**2
    A = F(".812")
    h, u = F(1, 2), F(3, 4)
    p = [(F(1), F(0))]+[times(v, H) for v in
         [(u, h), (h, 1), (0, 1), (-h, 1), (-u, h), (-1, 0),
          (-u, -h), (-h, -1), (0, -1)]]+[(h, -1)]
    c = [A, F(".929")]+[F(".951")]*7+[F(".929"), A]


    def test(i, t, degrees100):
        v, w = p[i], times(p[i+1], t)
        q = upper(sub(v, w))
        a, b = sorted((c[i]*downroot(sq(v)), c[i+1]*downroot(sq(w))), reverse=True)
        z = cosdeg(F(degrees100, 100))[1]
        assert 0 < z < 1
        b = max(b, a*z)
        assert q < a*a+b*b-2*a*b*z


    for i, deg in zip((0, 1, 2, 7, 8, 9), (3797, 3244, 3241, 3241, 3244, 3797)):
        test(i, F(1), deg)
    for j, (a, d, f, g, target) in enumerate([
            (820, 890, 3265, 3458, 3458), (890, 940, 3251, 3336, 3430),
            (940, 975, 3245, 3279, 3440), (975, 1000, 3242, 3254, 3419)]):
        a, d = F(a, 1000), F(d, 1000)
        for i in range(3, 7):
            for t in (a, d):
                test(i, t, f if i%2 else g)
        gap = 360-2*F(3797+3244+3241+f+g, 100)
        assert 0 < gap < 50
        X, Z = a**4, d**4
        lo, hi = cosdeg(gap)
        z = F("1.02")*Z
        if j == 0:
            assert z < A*lo
            q = A*A+z*z-2*A*z*hi
        elif j <= 2:
            q = A*A*(1-hi*hi)
        else:
            q = 2*A*A*(1-hi)
        n = max(1-x+x*x for x in (X, Z)) if j < 3 else 1/X-1+X
        assert q/n > F(target, 10000)**2 > F(".34")**2
        print('four intervals, endpoints, gap and lower millionths',
              a, d, gap, int(downroot(q/n)*10**6))


def straight():
    # Cartesian coordinates in an isosceles right triangle.
    E = F(".24"), F(".10")
    start = (F(".52"), F(0))
    end = times(E, F("-.56"))
    path = [start, (F(".135"), F(".190")), (F("-.035"), F(".098")),
            (F("-.106"), F(".025")), end]
    back = [start, (F(0), F("-.08")), end]
    def n(t):
        return t[0]**2+t[1]**2
    def heights(x, y):
        return 2*y, x-y, 1-x-y
    for a, b in path+back:
        for j, (s, t) in enumerate(zip(heights(*E), heights(E[0]+a, E[1]+b))):
            assert (2 if j else 1)*s*t > rho*rho*n((a, b)), (a, b, j)
    v = F(".44")
    assert n(E) == F(".26")**2 and 2*F(".707")**2 < 1
    assert F("2.44") > max(F(24, 10), F(34, 14))
    assert v**2*(F("1.04")**2+F(".31")**2) < 1
    assert 4*(F(".707")-F(".26"))**2 > rho*rho*F(".52")**2
    cost = change(eps, rho, lo, hi, F("2.44"), v, 1/v,
                  ("1.04", ".31"), F(".016"))
    assert cost < F(".289412")
    z = F(".151")
    assert cost < 2*lo*(z-z**3/6)
    def sweep(rays, sign):
        slots = []
        for u, w in zip(rays, rays[1:]):
            assert sign*(u[0]*w[1]-u[1]*w[0]) > 0
            slots.append(cap(lo*downroot(n(u)), lo*downroot(n(w)),
                             (1+eps)*n(sub(u, w))))
        print("right triangle upper hundredths", slots, sum(slots))
        return sum(slots)
    k = sweep(path, 1)
    assert k == 22518 and sweep(back, -1) == 19314
    c = F(0)
    for m in range(12):
        t = cosine(pi3*F(k-18000, 6000)+F(".302")*m)
        c += (1-v)*v**m*t*(lo if t >= 0 else hi)
    c -= hi*v**12
    value = lo*F(".52")+F(".52")*c
    print("straight lower millionths", int(value*10**6))
    assert value > F(".75252")
    v = F(".54")
    assert F("3.733") > 2+2*bu
    cost = change(eps, rho, lo, hi, F("3.733"), v, 1/v,
                  ("1", ".20"), F(".016"))
    assert cost < F(".302663")
    assert 1-eps-cost**2*v/(1-v)**2 > F(".835")**2


def variance(data):
    inner = F(".75")
    # The leading contribution of the shared direction cancels.
    a, c0 = F(".919"), F("5.94")
    A, B = F("2.31"), F(".023")
    assert B > F(".014")*F("1.64") and A*A > F(16, 3)
    assert A*(A+B)/a < F("5.87") and B*(A+B)/a < F(".060")
    c = F("5.87")*F(2, 3)+F(".060")
    cm = F("5.87")*F(3, 4)+F(".060")
    d = F(".00406")
    h0, h2 = 4*F(".0243")*d, 2*d*d
    V = M = F(0)
    for w, _, s, z, _ in data:
        y = max((inner/(1+mu))**2, a-F(".0092")*z)
        if s < 144:
            assert s*(1-F(5, 3)*F(".0404")-F(".0092")*z) > F("1.59")**2
        v = ceilq(2*z*slope(y)/s**3)
        V += v*c
        M += v*cm*h0*w
    assert V < F("21.423801") and M < F(".031742")
    report("variance through radius 60", V, M)
    y = (inner/(1+mu))**2
    f = 2*c0*F(".32")*F("4.85")*slope(y)
    V += 2*f*tail(R, 4)
    M += 2*f*h2*(J*tail(R, 3)+tail(R, 4))
    assert V < F("22.517264") and M < F(".036611")
    report("variance total", V, M)
    return V, M


scale = 10**10
width, depth = 14, 20


def turns():
    delta = F(".02")
    l, u, v = 1-delta, 1+delta, delta*F("2.4")
    assert (1-v*v/2+v**4/24)/2-b*(v-v**3/6) < 1-u*u/(2*l**2)
    assert (1-v*v/2)/2+b*(v-v**3/6) > 1-l*l/(2*u**2)

    @lru_cache(None)
    def lower(deg, half):
        c = cosine(deg*pi3/60+v*half/2)
        return (scale*c*(l if c >= 0 else u)).__floor__()

    def project(j, k, t):
        # Clock increments of 2 and 3 at straight joins and turns.
        path = [60]*(k+t)+[0]*(j-t)+[-60]*t
        a = [0]
        for x, y in zip(path, path[1:]):
            a.append(a[-1]+2+(x != y))
        points = list(zip(path, [abs(2*i-a[-1])+1 for i in a]))
        best = max(sum(lower(abs(deg-x), m) for x, m in points)
                   for deg in range(0, 61, 5))
        return F(best, scale)
    return project


def blocked():
    delta, general = F(".02"), F(".34")
    project = turns()
    assert 4*L-2*U*U/27 > 4
    assert F(".008")+F("25.48")*F(".0202")*F(5, 3) < F(".866")
    def price(j, k, n, t):
        lower = general*downroot(F(n))
        if n < 625:
            lower = max(lower, project(j, k, t))
        assert lower > F("1.59"), (j, k, t, lower)
        weight = F(2, 3) if n == 3 else F("1.066") if not j else F(5, 3)
        B = F(".008")+F("25.48")*(delta+delta**2/2)*weight
        if (j, k) == (2, 0):
            B = F(0)
        q = B/n**3+4*U*max(0, lower**(-6)-F(1, n**3))
        return (scale*q/(1 if k else 2)).__ceil__()

    W, K = width, depth
    V = [[[0]*(m+1) for k in range(K+1)] for m in range(W)]
    B = [[0]*(K+1) for m in range(W)]
    axial = rest = 0
    for j, k, n in directions(R):
        if j < 0:
            continue
        if j == 0:
            axial += price(0, k, n, 0)
            continue
        envelope = []
        q = 0
        for m in range(j):
            if n < 625 or not m:
                q = max(q, price(j, k, n, m))
            envelope.append(q)
            if m >= W or k > K:
                rest += q
                continue
            for t, v in enumerate(envelope):
                V[m][k][t] += v
            if j == m+1:
                B[m][k] = (scale*F("3.134")/((1 if k else 2)*n**3)).__floor__()

    @lru_cache(None)
    def row(m, z, r):
        drop = m-r
        return sum(-B[m][k] if k < z-drop else V[m][k][min(m, max(0, z-k))]
                   for k in range(K+1))

    @lru_cache(None)
    def value(m, z, r):
        if m == W:
            return 0
        high = K+W
        return max(row(m, x, i)+value(m+1, x, i)
                   for x in range(max(1, z), high+1)
                   for i in [m if x > z else r])

    inside = value(0, 0, 0)
    remote = 4*U*general**(-6)*(J+F(2, R))*tail(R, 5)
    total = F(inside+axial+rest, scale)+remote
    print("states incl. terminal, record, axial, rest at scale", value.cache_info().currsize,
          inside, axial, rest)
    assert (value.cache_info().currsize, inside, axial, rest) == (
        3480, 3292936965, 206838742, 299715582)
    assert remote < F(".020887") and total < F(".400836")
    report("outside radius, blocked M", remote, total)
    return total


if __name__ == "__main__":
    rates_check()
    side()
    shields()
    fan()
    four()
    straight()
    V, M = variance(inventory(R))
    w = blocked()
    assert 2*F(".247")*F(".03")+F(".866")/64 > F(".020")
    assert V < F("22.518") and M < F(".037") and w < F(".401")
    assert F(".996")-F(".348")-F(".127")-F(".016")-M-w > F(".066")
    assert 70-F("23.928")-F("12.624")-V > F("10.8")
