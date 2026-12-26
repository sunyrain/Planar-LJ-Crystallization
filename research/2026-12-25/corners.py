"""Uniform estimates for periodic surfaces and contact graphs.
Run with assertions enabled. All checks use rational and integer operations.
"""
from fractions import Fraction as F
from functools import lru_cache
from roofs import (one, U, J, mu, R, L, b, bu, pair, pi3, cosine, ceilq,
                   downroot, inventory, directions, report, tail, slope)

if not __debug__:
    raise RuntimeError("Enable Python assertions.")

def cone(flat):
    # Two cones of slope 1/sqrt(3), shifted down by .578.
    lo, hi = F(".57735"), F(".57736")
    eps, rho = F(5, 3)*F(".0404"), F(".381")
    H, L0, p = F(".743"), F(".315"), F(".212")
    lower, upper = F(".9657"), F("1.0332")
    assert 3*lo*lo < 1 < 3*hi*hi
    assert bu-lo/2 < F(".578") and 2*upper*F(".578") < F("1.20")
    bars = (("1", ".73", ".1061", ".106", ".230"),
            ("1.08", "1.07", ".1410", ".1307", ".290"))
    target = F(".57")
    if flat:
        lo = hi = F(0)
        H, L0, p = F(".48"), F(".088"), F(".19")
        bars = (("1", "1.34", ".142", ".142", ".302"),)*2
        target = F(".78")
        assert 8*bu*upper < F("7.20")
    assert lower**2 < 1-eps and upper**2 > 1+eps
    assert 2*eps < (1-eps)*rho**2
    D = H-L0
    if flat:
        assert 4*L0*H > rho**2*(1+D**2) and 4*L0 > 2*rho**2*D
    else:
        assert 4*L0*L0 > rho**2*(1+hi**2)*(1+D)**2
    # Central sector. At a fixed t interval round the left side
    # down and the right side up. q^2+t^2=1.
    bound = 0 if flat else 501
    assert F(bound, 1000)**2*(1+hi**2) >= hi**2
    delta = 0 if flat else max(abs(1/(2*lo)-rho), abs(1/(2*hi)-rho))
    slack = one
    for i in range(bound):
        t, t1 = F(i, 1000), F(i+1, 1000)
        q = downroot(1-t1*t1)
        for c, d in ((H, 0), ((H+L0)/2, D)):
            v = (hi*(1-t*t)-t*t/hi+rho*(1+d*d))/2+delta*d*t1
            slack = min(slack, c*q-v)
    assert slack > F(".002")
    # Each pair of successive vertical chords and its common bar.
    costs = []
    for g, bar in zip((H/L0, 1/p), bars):
        T, r, a, c, cost = map(F, bar)
        k = rho**2*(1+hi**2)/4
        assert T*T > (hi**2+4*k)*r*r
        for z in (g, 1, p):
            assert z*(T-hi*r) > k*((z-T)**2+r*r)
        for x, y in ((g, 1), (1, p), (g, p)):
            assert x*y > k*(x-y)**2
        for x, y, u in ((g, 1, a), (1, p, c)):
            assert eps*((x-T)**2+(y-T)**2+2*r*r) < 2*r*(x-y)*(1-eps)*u
        assert (1-eps)*(g-p)**2 > (1+eps)*((g-1)**2+(1-p)**2)
        f = F(".014")
        assert max(a, c)**2+(1-f)**2 < 1
        assert (upper-lower)**2+upper**2*((a+c)**2+f*f) < cost*cost
        costs.append(cost)
    base = (1+eps-2*eps*(1+D*D)*H/D)/upper
    ratio = base-2*L0*(costs[0]+costs[1]*p/(1-p))
    assert ratio > target
    print("half plane" if flat else "sloping cone", "lower millionths, clearance and chord",
          (slack*10**6).__floor__(), (ratio*10**6).__floor__())


@lru_cache(None)
def projection(angle):
    c = cosine(angle)
    return c*(F(".98") if c >= 0 else F("1.02"))


@lru_cache(None)
def path(j, k, t):
    letters = [1]*(k+t)+[0]*(j-t)+[-1]*t
    z = len(letters)*F(".98")**2
    for m, x in enumerate(letters):
        for i in range(m):
            z += pair(True, m-i, abs(letters[i]-x))
    if not k:
        n = j-t
        u = F(n-1, 2)
        a = sum(projection(F(".144")*abs(i-u)) for i in range(n))
        a += 2*sum(projection(pi3+F(".192")+F(".144")*(i+u)) for i in range(t))
        z = max(z, max(0, a)**2)
    return z


@lru_cache(None)
def charge(j, k, t, flat):
    s = j*j+j*k+k*k
    assert s > 1
    if t == -1:
        # Net cost at a missing endpoint, including its credit.
        assert 4*L-2*U*U/27 > 4
        return -(4-F(".866"))/s**3
    assert t == 0 or 0 < t < j
    r = downroot(F(s))
    v = F(".78")*r-F("7.2") if flat else F(".57")*r-F("1.2")
    value = max(0, v)**2
    if s < 625:
        value = max(value, path(j, k, t))
    assert value > F("1.59")**2
    cap = F(".352") if s == 3 else F(".866")
    if j == 0:
        assert F(".008")+F("25.48")*F(".0202")*F("1.066") < F(".557")
        cap = F(".557")
    if (j, k) == (2, 0):
        cap = 0
    return (cap+4*U*max(0, (s/value)**3-1))/s**3


width, depth = 8, 9
unit = 10**10


@lru_cache(None)
def local(word):
    j = len(word)-1
    height = max(word)
    v = 0
    for k in range(max(0, 2-j), depth+1):
        for a in range(word[0], height):
            t = -1
            if a+k >= word[-1]:
                t = next(u for u in range(j) if max(word[:j+1-u]) <= a+k+u)
            assert t < 0 or t <= max(0, min(j-1, 4-k))
            v += (charge(j, k, t, True)*unit/(1 if k else 2)).__ceil__()
    return v


def words(n, prefix=()):
    if not n:
        yield prefix
        return
    for h in range(max(0, prefix[-1]-1) if prefix else 0, 5):
        yield from words(n-1, prefix+(h,))


def windows():
    # Costs at scale 10^10. Every edge must pass, even for a period
    # shorter than the window. A certificate is obtained by relaxation.
    axial = sum((charge(0, k, 0, True)*unit).__ceil__() for k in range(2, depth+1))
    rate = 305*unit//1000
    edges = []
    for w in words(width+1):
        price = sum(local(w[:j+1]) for j in range(1, width+1))
        price += (axial-rate)*max(0, w[1]-w[0])
        edges.append((w[:-1], w[1:], price))
    values = {v: 0 for v in words(width)}
    assert len(edges) == 81927
    for it in range(20):
        changed = False
        for a, b1, p in edges:
            if values[a]+p > values[b1]:
                values[b1] = values[a]+p
                changed = True
        if not changed:
            break
    assert all(values[a]+p <= values[b1] for a, b1, p in edges)
    print("states, transitions, passes", len(values), len(edges), it+1)
    return F(rate, unit)


def blocked(flat):
    total = 0
    for j, k, s in directions(R):
        if j < 0:
            continue
        if flat and j <= width and k <= depth:
            continue
        count = max(1, j) if k else j-1
        worst = 0
        t = 0
        while count:
            worst = max(worst, charge(j, k, t, flat))
            nxt = max(0, j-1-k-3*t)
            if flat:
                m = k+t+1
                nxt = max(0, j-t-1)*min(one, F(max(0, 5-m), m))
            assert 0 <= nxt <= count and (not t or nxt < count)
            total += ceilq(F(count-nxt, 1 if k else 2)*worst)
            count = nxt
            t += 1
    cutoff = F(".66") if flat else F(".55")
    assert F(".57")-F("1.2")/R >= F(".55")
    assert F(".78")-F("7.2")/R >= F(".66")
    total += 4*U*cutoff**(-6)*(J+F(2, R))*tail(R, 5)
    if flat:
        total += windows()
    report("blocked M", total)
    assert total < F(".40")
    phi = 2*L/64-U**2/4096
    assert 2*phi > F(".020")
    return total


def variance(flat, data):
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
        ratio = max(0, F(".57")-F("1.2")/downroot(F(s)))
        if flat:
            ratio = max(0, F(".78")-F("7.2")/downroot(F(s)))
        y = max((ratio/(1+mu))**2, a-F(".0092")*z)
        if s < 144:
            assert s*(1-F(5, 3)*F(".0404")-F(".0092")*z) > F("1.59")**2
        v = ceilq(2*z*slope(y)/s**3)
        V += v*c
        M += v*cm*h0*w
    report("variance through radius 60", V, M)
    y = ((F(".66") if flat else F(".55"))/(1+mu))**2
    f = 2*c0*F(".32")*F("4.85")*slope(y)
    V += 2*f*tail(R, 4)
    M += 2*f*h2*(J*tail(R, 3)+tail(R, 4))
    report("variance total", V, M)
    return V, M


def stress(weight=F(".70")):
    h, delta, H = F("1.02"), F(".02"), F(".247")
    C, K, b0 = F("1.62"), F("1.95"), F(".871")
    # The two primitives on the circle
    bound = 0
    for i in range(-1000, 1000):
        x = F(i, 1000)
        y = x+F(".001")
        m, l = max(abs(x), abs(y)), max(0, x, -y)
        val = max(abs((1-weight)*t+weight*(2*sq-1))
                  for t in (x, y) for sq in (m*m, l*l))
        w = max(abs(1-weight+weight*t) for t in (x, y))
        bound = max(bound, F(".078")*val+bu*w*(downroot(1-l*l)+F(1, 10**12)))
    assert (F(".5")+b0*F(".195"))**2+(2*b0)**2 < (2*F(".935"))**2
    assert F(".5")**2+b0**2 < (2*F(".503"))**2
    assert F(".04")*K <= F(".078") and 3*C*F(".04") < F(".195")
    assert F(".75")+F(".078")**2 < F(".87")**2 and bound < F(".506")
    d = F(".00406")
    carry = 2*4*F(".0243")*d

    def parts(f, G):
        rate = F(".503")*(1-f)+F(".935")*f
        cost = 9*C**2*rate+F(".51")*4*C**2+(1+f)*(3*C*K+F("1.011")*2*C)
        return H*cost, H*(G+F(".00932")+cost*carry+F("1.5")*delta)

    A, B = parts(F(0), F(".87"))
    C1, C2 = parts(weight, bound)
    J0 = H*(h+delta/2)
    loss = (1+3*weight)*delta
    Bcost = 2*(C1+loss*A+F(".52")*H)
    Mcost = 2*(C2+loss*(B+J0))
    report("projection, stress B and M", bound, Bcost, Mcost)
    return Bcost, Mcost


def cosdeg(a):
    # Bounds on cos(a degrees) including rounding of pi.
    from math import factorial
    a = F(a)
    x = a*F("3.14159265")/180
    y = a*F("3.14159266")/180
    assert 0 < x <= y < 3
    return (sum((-1)**j*y**(2*j)/factorial(2*j) for j in range(10)),
            sum((-1)**j*x**(2*j)/factorial(2*j) for j in range(11)))


def fan():
    l, u, d, h = map(F, (".98", "1.02", "1.72", ".847"))
    assert 1-u*u/(2*l*l) > cosdeg("62.72")[1]
    assert 1-l*l/(2*u*u) < cosdeg("57.42")[0]
    hyp = F("1.01")
    for x, y, deg in ((u, u, "114.94"), (u, hyp, "115.74"), (hyp, hyp, "116.54")):
        assert (x*x+y*y-d*d)/(2*x*y) < cosdeg(deg)[0]
    assert (l*l+hyp*hyp-u*u)/(2*l*hyp) > cosdeg("61.92")[1]
    assert -cosdeg("130.32")[0] < F(".648")
    assert (d*d-u*u)/(2*u) > F(".94")
    assert u*(F(".5")+F(".648")) < F("1.172")
    assert l*l*(1-F(".648")**2) > F(".746")**2
    assert u*u-F(".43")**2 < F(".926")**2
    assert F(".978")**2 < h*h+(l/2)**2 < h*h+(u/2)**2 < F(".989")**2
    assert F("1.172")**2+F(".101")**2 < F("1.177")**2
    assert u/2/F(".978") < cosdeg("58")[0]
    assert l/2/F(".989") > cosdeg("61")[1]
    for deg, upper in (("124", "1.78"), ("136", "1.87")):
        p = F(".989")
        assert p*p+u*u-2*p*u*cosdeg(deg)[0] < F(upper)**2
    assert u+F(".989") < F("2.02")
    # Possible noncontacts of the two neighbours of the proposed site.
    count = 0
    for i in range(900):
        a, b1 = F(i, 1000), F(i+1, 1000)
        v0 = downroot(d*d-max(u/2-a, b1-l/2)**2)
        v1 = h+downroot(F(".81")-a*a)+F(1, 10**12)
        if v0 > v1:
            continue
        count += 1
        assert v0 > F(".926")
        assert (F(".94")-b1)**2+(v0-F(".926"))**2 > u*u
        assert (F("1.172")-a)**2+(v1-F(".746"))**2 < d*d
    def fee(a, b1):
        return min(2*L/x**6-U*U/x**12 for x in map(F, (a, b1)))
    assert 2*F(".90")**6 > U
    gain = 2*fee(".978", ".989")+2*fee(".94", "1.177")
    gain += fee("1.2", "1.78")+2*fee("1.2", "1.87")+2*fee("1.2", "2.02")
    print("blocker intervals, nine attractions in lower millionths", count, int(gain*10**6))
    assert gain > F("3.4125")
    turns = max(6506*q+816*(n-q-m)-5456*m-80*max(0, 2*q-2*m)
                for n in range(7, 11) for q in range(1+n//2) for m in range(n-q+1))
    print("maximum turn in hundredths", turns)
    assert turns == 35810


def complete(data):
    a, c0 = F(".919"), F("5.94")
    c = F("5.87")*F(2, 3)+F(".060")
    y0 = (F(".78")/(1+mu))**2
    V = 2*c0*F(".32")*F("4.85")*slope(y0)*tail(R, 4)
    for _, _, s, z, _ in data:
        v = max(y0, a-F(".0092")*z)
        V += ceilq(2*c*z*slope(v)/s**3)
    report("variance on a full mesh", V)
    assert V < F("21.667") and 70-11-F("11.060")-V > 26


if __name__ == "__main__":
    sb, sm = stress()
    assert sb < F("23.928") and sm < F(".348")
    fan()
    data = inventory(R)
    complete(data)
    for flat in (False, True):
        cone(flat)
        w = blocked(flat)
        q, u = variance(flat, data)
        if flat:
            assert w < F(".388") and q < F("31.533") and u < F(".096")
        else:
            assert w < F(".392") and q < F("30.720") and u < F(".087")
        assert 70-sb-F("12.624")-q >= F("1.90" if flat else "2.72")
        assert F(".996")-sm-F(".127")-F(".016")-u-w >= F(".020" if flat else ".026")
