"""Part LI. Surface comparisons at arbitrary periods and heights.
Only integers and rationals. Run with assertions enabled.
"""
from fractions import Fraction as F
from functools import lru_cache
from corners import (one, U, J, mu, R, L, b, bu, pi3, cosine, ceilq,
                     downroot, inventory, directions, report, tail, slope)

if not __debug__:
    raise RuntimeError("Enable Python assertions.")


def bounds(case):
    if case == "CZ":
        return tuple(map(F, (".02", ".45", ".54", "0")))
    assert case in ("CX", "CY")
    if case == "CY":
        return tuple(map(F, (".02", ".47", ".66", "1.80")))
    return tuple(map(F, (".015", ".31", ".65", "0")))


def cones(case, good):
    d0, general, inner, shift = bounds(case)
    eps = F(5, 3)*(2*d0+d0**2)
    if case == "CY":
        lo, hi, rho = b, bu, F(".380")
        lower, upper = F(".9657"), F("1.0332")
        assert bu < F(".867") and 2*upper*F(".867") < shift
        H, L0, p = map(F, (".61", ".21", ".24") if good else (".99", ".41", ".24"))
        bars = (("1.02", ".79") if good else ("1", ".73"), ("1.14", ".85"))
    else:
        lo, hi, rho = 2*b, 2*bu, F(".326")
        lower, upper = F(".9744"), F("1.0249")
        H, L0, p = map(F, (".70", ".30", ".30") if good else ("1.507", ".747", ".30"))
        bars = (("1.06", ".45"), ("1.10", ".46"))
    assert lower**2 < 1-eps and upper**2 > 1+eps
    assert 2*eps < (1-eps)*rho**2
    D = H-L0
    assert 4*L0*(H if good else L0) > rho**2*(1+hi**2)*(1+D)**2
    if not good:
        bound = 655 if case == "CY" else 867
        assert F(bound, 1000)**2*(1+hi**2) >= hi**2
        delta = max(abs(1/(2*lo)-rho), abs(1/(2*hi)-rho))
        slack = one
        for i in range(bound):
            t, t1 = F(i, 1000), F(i+1, 1000)
            q = downroot(1-t1*t1)
            for c, d in ((H, 0), ((H+L0)/2, D)):
                v = (hi*(1-t*t)-t*t/hi+rho*(1+d*d))/2+delta*d*t1
                slack = min(slack, c*q-v)
        print("peak slack in lower millionths", int(slack*10**6))
        assert slack > 0
    costs = [change(eps, rho, lower, upper, hi, p, g, bar, F(".012"))
             for g, bar in zip((H/L0, 1/p), bars)]
    base = (1+eps-2*eps*(1+D*D)*H/D)/upper
    ratio = base-2*L0*(costs[0]+costs[1]*p/(1-p))
    print("good" if good else "all", "changes up, ratio down in millionths",
          *((v*10**6).__ceil__() for v in costs), int(ratio*10**6))
    assert ratio > (inner if good else general)


def change(eps, rho, lower, upper, hi, p, g, bar, f):
    T, r = map(F, bar)
    k = rho**2*(1+hi**2)/4
    assert T*T > (hi**2+4*k)*r*r
    for z in (g, 1, p):
        assert z*(T-hi*r) > k*((z-T)**2+r*r)
    for x, y in ((g, 1), (1, p), (g, p)):
        assert x*y > k*(x-y)**2
    a, c = (eps*((x-T)**2+(y-T)**2+2*r*r)/(2*r*(x-y)*(1-eps))
            for x, y in ((g, 1), (1, p)))
    assert (1-eps)*(g-p)**2 > (1+eps)*((g-1)**2+(1-p)**2)
    assert max(a, c)**2+(1-f)**2 < 1
    value = (upper-lower)**2+upper**2*((a+c)**2+f*f)
    cost = downroot(value)+F(1, 10**12)
    assert cost*cost > value
    return cost


def intact():
    # Asymmetric extrapolation on a segment contained in the solid.
    eps, rho, p0 = F(5, 3)*F(".0404"), F(".380"), F(".34")
    upper = F("1.0332")
    def rate(g, bar):
        return change(eps, rho, F(".9657"), upper, 2*bu, p0, g, bar, F(".014"))
    bar = ("1.08", ".44")
    later = rate(1/p0, bar)
    for steep in (False, True):
        A, a, B, c = map(F, (".70", ".38", ".42", ".15") if steep
                          else (".55", ".24", ".55", ".24"))
        ja = rate(A/a, ("1.02", ".43") if steep else bar)
        jb = rate(B/c, bar)
        loss = a*ja+c*jb+(a+c)*p0*later/(1-p0)
        result = one
        for i in (range(750, 1000) if steep else range(750)):
            t, u = F(i, 1000), F(i+1, 1000)
            def sq(x, y):
                return 1+(y-x)**2+2*(u if y >= x else t)*(y-x)
            for x, y in ((A, B), (a, B), (A, c)):
                d = rho*rho*sq(x, y)
                if steep:
                    assert x*y > d
                else:
                    q = downroot(1-u*u)
                    assert 4*q*q*x*y > d
                    assert x*(y+2*b*q+t) > d
                    assert (x+2*b*q-u)*y > d
            w = (1+eps)*(1+u*(B-A))-eps*(A*sq(a, B)/(A-a)+B*sq(A, c)/(B-c))
            assert w > 0
            r = downroot(sq(A, B))+F(1, 10**12)
            result = min(result, w/(upper*r)-loss)
        print("asymmetric changes and ratio", *((x*10**6).__ceil__()
              for x in (ja, jb, later)), int(result*10**6))
        assert result > F(".54")


def variance(case, data):
    _, _, inner, shift = bounds(case)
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
        ratio = max(0, inner-shift/downroot(F(s)))
        y = max((ratio/(1+mu))**2, a-F(".0092")*z)
        if s < 144:
            assert s*(1-F(5, 3)*F(".0404")-F(".0092")*z) > F("1.59")**2
        if 16 <= s < 25:
            assert 1-F(5, 3)*F(".0404")-F(".0092")*z > F(".45")**2
        v = ceilq(2*z*slope(y)/s**3)
        V += v*c
        M += v*cm*h0*w
    report("variance through radius 60", V, M)
    y = ((inner-shift/R)/(1+mu))**2
    f = 2*c0*F(".32")*F("4.85")*slope(y)
    V += 2*f*tail(R, 4)
    M += 2*f*h2*(J*tail(R, 3)+tail(R, 4))
    report("variance total", V, M)
    return V, M


scale = 10**10
width, depth = 14, 20


def turns(case):
    delta, *_ = bounds(case)
    l, u, v = 1-delta, 1+delta, delta*F("2.4")
    assert (1-v*v/2+v**4/24)/2-b*(v-v**3/6) < 1-u*u/(2*l**2)
    assert (1-v*v/2)/2+b*(v-v**3/6) > 1-l*l/(2*u**2)

    @lru_cache(None)
    def lower(deg, half):
        c = cosine(deg*pi3/60+v*half/2)
        return (scale*c*(l if c >= 0 else u)).__floor__()

    def project(j, k, t):
        # Clock increments of 3 and 4 at straight joins and turns.
        path = [60]*(k+t)+[0]*(j-t)+[-60]*t
        a = [0]
        for x, y in zip(path, path[1:]):
            a.append(a[-1]+3+(x != y))
        points = list(zip(path, [abs(2*i-a[-1]) for i in a]))
        best = max(sum(lower(abs(deg-x), m) for x, m in points)
                   for deg in range(0, 61, 5))
        return F(best, scale)
    return project


def blocked(case):
    delta, general, _, shift = bounds(case)
    project = turns(case)
    assert 4*L-2*U*U/27 > 4
    assert F(".008")+F("25.48")*F(".0202")*F(5, 3) < F(".866")
    def price(j, k, n, t):
        lower = general*downroot(F(n))-shift
        if case == "CZ" and n < 25:
            lower = 0
        if n < 625:
            lower = max(lower, project(j, k, t))
        if case == "CZ" and 16 <= n < 25:
            assert lower*lower >= n*F(".45")**2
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
                if case != "CY" or not m or 1+m+(k+m-1)//2+(m-1)//2 <= j:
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
        drop = (2*(m-r)+2)//3 if case == "CY" else m-r
        return sum(-B[m][k] if k < z-drop else V[m][k][min(m, max(0, z-k))]
                   for k in range(K+1))

    @lru_cache(None)
    def value(m, z, r):
        if m == W:
            return 0
        high = min(K+W, z+2) if case == "CY" else K+W
        return max(row(m, x, i)+value(m+1, x, i)
                   for x in range(max(1, z), high+1)
                   for i in [m if x > z else r])

    inside = value(0, 0, 0)
    remote = 4*U*(general-shift/R)**(-6)*(J+F(2, R))*tail(R, 5)
    total = F(inside+axial+rest, scale)+remote
    print("states incl. terminal, record, axial, rest at scale", value.cache_info().currsize,
          inside, axial, rest)
    report("outside radius, blocked M", remote, total)
    return total


def audit(wide):
    # Direct check on small periods, independent of the universal recurrence.
    from itertools import product
    events = counts = paths = walks = 0
    for period in range(1,7):
        for word in product(range(-1,3 if wide else 4),repeat=period):
            step=sum(word)
            if step <= -period or step % 2:
                continue
            delta = word*20
            if wide and any(delta[i:i+3]==(-1,)*3 for i in range(period)):
                continue
            h = [0]
            for x in delta:
                h.append(h[-1]+x)
            walks+=1
            for j in range(1,8):
                for k in range(int(j==1),6):
                    assigned=set()
                    for i in range(period):
                        for a in range(h[i],max(h[i:i+j+1])):
                            b=next(z for z in range(i+1,i+j+1) if h[z]>a)
                            v=(b%period,a-step*(b//period),i+j-b)
                            assert v not in assigned
                            assigned.add(v)
                            events+=1
                            m=i+j-b
                            y=h[i+j]-a
                            z=max(h[b:i+j+1])-a
                            age=m-h[b:i+j+1].index(z+a)
                            assert y>=z-((2*age+2)//3 if wide else age)
                            if y<=k:
                                t=next(t for t in range(j) if all(x<=a+k+t for x in h[i:i+j+1-t]))
                                assert t<=min(m,max(0,z-k))
                                if wide and t:
                                    assert j>=1+t+(k+t-1)//2+(t-1)//2
                                paths+=1
                    for i in range(period):
                        for a in range(h[i],h[i+1]):
                            assert ((i+1)%period,a-step*((i+1)//period),j-1) in assigned
                            counts+=1
    summary = walks, events, paths, counts
    print("audit, double step rule", wide, summary)
    assert summary == ((2549, 1558246, 929321, 458872) if wide else
                       (9762, 10119738, 4571142, 2762826))


if __name__ == "__main__":
    import sys
    if "--audit" in sys.argv:
        for double in (True, False):
            audit(double)
    data = inventory(R)
    for case in ("CX", "CY", "CZ"):
        print(case)
        if case == "CZ":
            intact()
        else:
            for good in (False, True):
                cones(case, good)
        V, M = variance(case, data)
        w = blocked(case)
        if case == "CX":
            assert V < F("24.585") and M < F(".049") and w < F(".432")
        elif case == "CY":
            assert V < F("26.220") and M < F(".059") and w < F(".429")
        else:
            assert V < F("30.402") and M < F(".084") and w < F(".384")
        # Stress saved on missing starts and horizontal flux at length two.
        # A step with direction cosine >= .84 toward the far endpoint.
        for t in map(F, (".855", "1.30")):
            assert t*t+F("1.02")**2-2*t*F(".98")*F(".84") < F(".855")**2
        assert (2*F(".98")*F(".84")-F(".90"))*F("1.30") > F("1.02")**2-F(".45")**2
        assert cosine((pi3+F(".048"))/2) > F(".84")
        assert 2*F(".247")*F(".03")+F(".866")/64 > F(".020")
        assert F(".127")*F(".0151125") < F(".096")*F(".0202")
        transfer = F(".096") if case == "CX" else F(".127")
        debits = F(".348")+F(".016")+transfer+M+w
        extra = F(".004") if case == "CZ" else F(0)
        assert F(".996")-debits-extra > {"CX": F(".054"), "CY": F(".016"),
                                          "CZ": F(".032")}[case]
        assert 70-F("23.928")-F("12.624")-V-F(".002") > {
            "CX": F("8.8"), "CY": F("7.2"), "CZ": F("3.0")}[case]
