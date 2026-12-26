"""Parts XLI--XLIII. Downward closed surfaces at arbitrary periods.
Run with assertions enabled. Integer and rational checks only.
See periods.py and holes.py for shared bounds and rounding conventions.
"""
from fractions import Fraction as F
from functools import lru_cache
from periods import (one, U, J, mu, R, h0, h2, ceilq, downroot,
                     cosine, inventory, directions, report, tail, slope)
from holes import extent

if not __debug__:
    raise RuntimeError("This certificate requires Python assertions.")

L = F("1.06091")
pi3 = F("1.047198")
b = F(".866")
bu = F(".8661")
assert b*b < F(3, 4) < bu*bu


def check_cones(wide):
    # Lower and upper bounds for the roof slope. Major axis factor
    # sqrt(1+rho^2), heights H and L0, and geometric progression p.
    if wide:
        lo = hi = F(".35")
        eps, rho = F(5, 3)*F(".0404"), F(".381")
        H, L0, p = F(".61"), F(".275"), F(".2")
        lower, upper = F(".9657"), F("1.0332")
        bars = (("1", ".7", ".105", ".105", ".229"),
                ("1", "1.18", ".144", ".132", ".297"))
        target = F(".6")
        assert bu < hi*F("2.5") and bu-hi/2 < F(".696")
        assert 2*upper*F(".696") < F("1.45")
    else:
        lo, hi = 2*b, 2*bu
        eps, rho = F(".0335"), F(".264")
        H, L0, p = F("1.5"), F(".7"), F(".25")
        lower, upper = F(".9831"), F("1.0167")
        bars = (("1.06", ".465", ".053", ".055", ".116"),
                ("1.2", ".50", ".097", ".067", ".173"))
        target = F(".57")
    assert lower**2 < 1-eps and upper**2 > 1+eps
    assert 2*eps < (1-eps)*rho**2
    D = H-L0
    assert 4*L0*L0 > rho**2*(1+hi**2)*(1+D)**2
    # Central sector. At a fixed t interval round the left side
    # down and the right side up. q^2+t^2=1.
    bound = 331 if wide else 867
    assert F(bound, 1000)**2*(1+hi**2) >= hi**2
    delta = max(abs(1/(2*lo)-rho), abs(1/(2*hi)-rho))
    slack = one
    for i in range(bound):
        t, t1 = F(i, 1000), F(i+1, 1000)
        q = downroot(1-t1*t1)
        for c, d in ((H, 0), ((H+L0)/2, D)):
            v = (hi*(1-t*t)-t*t/hi+rho*(1+d*d))/2+delta*d*t1
            slack = min(slack, c*q-v)
    assert slack > F(".015")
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
        f = F(".011") if wide else F(".005")
        assert max(a, c)**2+(1-f)**2 < 1
        assert (upper-lower)**2+upper**2*((a+c)**2+f*f) < cost*cost
        costs.append(cost)
    base = (1+eps-2*eps*(1+D*D)*H/D)/upper
    ratio = base-2*L0*(costs[0]+costs[1]*p/(1-p))
    assert ratio > target
    print("wide" if wide else "narrow", "lower millionths, clearance and chord",
          (slack*10**6).__floor__(), (ratio*10**6).__floor__())


def variance(wide, data):
    # Actual squared physical length divided by squared reference length.
    jump = F("5.94") if wide else F("5.72")
    a = F(".919") if wide else F(".953")
    unit = F(".0092") if wide else F(".00221")
    change = h0 if wide else 4*F(".0142")*F(".00477")
    ep = F(5, 3)*F(".0404") if wide else F(".0335")
    assert (1+mu)**2*a < 1-ep
    delta = F(".02") if wide else F(".01")
    assert F(4, 3)*(4*delta)**2 < (1-ep)*unit
    assert cosine(delta*F("2.4")) > 0
    # Unit angle error, via sin and cos about pi/3.
    lo, hi, v = 1-delta, 1+delta, delta*F("2.4")
    assert (1-v*v/2+v**4/24)/2-b*(v-v**3/6) < 1-hi**2/(2*lo**2)
    assert (1-v*v/2)/2+b*(v-v**3/6) > 1-lo**2/(2*hi**2)

    def sec(y):
        if wide:
            return slope(y)
        return 4*U*(1/(a*y**3)+1/(a*a*y*y)+1/(a**3*y))

    def ratio(r):
        return max(0, F(".6")-F("1.45")/r) if wide else F(".57")

    z0 = (ratio(F(R))/(1+mu))**2
    h = 2*jump*F(".32")*F("4.85")*sec(z0)
    V = 2*h*tail(R, 4)
    M = 2*h*h2*(J*tail(R, 3)+tail(R, 4))
    for w, _, s, z, _ in data:
        y = max((ratio(downroot(F(s)))/(1+mu))**2, a-unit*z)
        if s < 25:
            assert s*(1-ep-unit*z) > F("1.5" if wide else "1.64")**2
        v = ceilq(2*jump*z*sec(y)/s**3)
        V += v
        M += v*change*w
    report("variance B, M", V, M)
    assert V < (F("41.241") if wide else F("29.238"))
    assert M < (F(".111") if wide else F(".046"))


def transfer():
    h = F(0)
    for j, k, s in directions(R):
        ls = [F(abs(t*t-s), 3*s) for t in (2*j+k, j+2*k, k-j)]
        base = sum(w*abs(j-a)/2 for w, a in zip(ls, (1, 0, -1)))
        extra = F(".045")*k+F(".136") if k >= 2 else F(0)
        h += (base+2*extent(j, k)*extra)/s**3
    v = F(".045")*J+F(".136")/R
    h += (J+F(1, R))*(F(5, 6)*tail(R, 5)+2*v*tail(R, 4))
    h *= F("25.48")*F(".0202")
    report("horizontal transfer", h)
    assert h < F(".127")


@lru_cache(None)
def pair(wide, gap, changes):
    d = F(".02") if wide else F(".01")
    angle = changes*pi3+F("2.4")*d*(3*gap+changes)
    c = cosine(angle)
    return 2*c*(1-d if c >= 0 else 1+d)**2


def path(wide, j, k):
    if wide:
        t = max(0, 1+(j-2-2*k)//5)
        assert j < 2+2*k+5*t
    else:
        t = max(0, j-1)
    assert t == 0 or 0 < t < j
    letters = [1]*(k+t)+[0]*(j-t)+[-1]*t
    lo = F(".98") if wide else F(".99")
    v = len(letters)*lo*lo
    for m, x in enumerate(letters):
        for i in range(m):
            v += pair(wide, m-i, abs(letters[i]-x))
    return v


def blocked(wide):
    # The two side sectors have equal weight after reflection.
    p0 = F(".866") if wide else F(".435")
    u = F(".0202") if wide else F(".01005")
    assert F(".008")+F("25.48")*F(5, 3)*u < p0
    assert F(".008")+F("25.48")*F(2, 3)*u < F(".352")
    W = F(0)
    for j, k, s in directions(R):
        if -k < j < 0:
            continue
        if wide and k == 0 and j == 2:
            continue
        m = max(j, -j-k)
        r = downroot(F(s))
        base = max(0, F(".60")*r-F("1.45")) if wide else F(".57")*r
        q = base*base
        if s < 625:
            q = max(q, path(wide, m, k))
        assert q > F("1.5" if wide else "1.64")**2
        cap = F(".352") if wide and s == 3 else p0
        charge = cap+4*U*max(0, (s/q)**3-1)
        count = F(max(1, m), 2) if k else F(j-1-int(wide), 2)
        W += ceilq(count*charge/s**3)
    tailprice = 4*U*F(".57")**(-6)
    assert F(".6")-F("1.45")/R > F(".57")
    W += tailprice*(J+F(2, R))*tail(R, 5)
    report("blocked M", W)
    return W


def pore():
    # All angles in thousandths of a degree. Each sharp sector has
    # two incident sides, of which at most 2*m border a two-triangle fan.
    best = 0
    for n in range(7, 18):
        for m in range(n+1):
            for q in range(n-m+1):
                if 3*q > n+m or 2*q > n:
                    continue
                correction = 480*max(0, 2*q-2*m)
                turns = 63260*q+4026*(n-m-q)-57316*m-correction
                best = max(best, turns)
    assert best == 359812 < 360000
    print("isolated pore, upper thousandths of a degree", best)


def balance():
    def phi(n):
        return 2*L/n**6-U*U/n**12
    p2 = 2*phi(2)-F("25.48")*F(".0202")/(4*2**6)
    p3 = 2*phi(3)-F(".866")/(3**6)
    print("two and three step credits", int(p2*10**6), int(p3*10**6))
    assert p2 > F(".0637") and p3 > F(".0046")
    assert 70-F("19.031")-F("9.216")-F("29.238") > 12
    assert 70-F("15.367")-F("12.624")-F("41.241") > F(".76")
    assert 4*F(".02")*F(".247")*(2*F("1.02")) > F(".020")
    assert 2*(phi(2)-F(".435")/64) > F(".020")
    for wide, cost, credit in [
            (False, ".499 .076 .019 .046", 0),
            (True, ".508 .127 .016 .111", F(".0683"))]:
        loss = blocked(wide)
        assert loss < F(".290" if wide else ".314")
        left = F(".996")-sum(map(F, cost.split()))+credit-loss
        assert left > F(".012" if wide else ".040")
        print("remaining M, lower millionths", int(left*10**6))


if __name__ == "__main__":
    check_cones(False)
    check_cones(True)
    data = inventory(R)
    variance(False, data)
    variance(True, data)
    transfer()
    pore()
    balance()
