"""Two-step comparison up to height 1.80, with free upper displacements.

Run with assertions enabled. Lowercase length variables in run() are
lower endpoints, uppercase variables are upper endpoints. Length units
are 10^-6 and energy units are 10^-8, except on the height mesh (10^-3).
"""
from functools import lru_cache
from fractions import Fraction as F
from cap import substrate
from zig_field import E, fields, minima
from zigzag import N, S2, radial, low, projected, long_minimum

if not __debug__:
    raise RuntimeError("This certificate requires assertions enabled.")

HEIGHT = 1800
SPAN = (HEIGHT-693)*1000
FLOOR = 651000
ORD = 100000
ELIG = 5019
NARROW = 275000
MARGIN = 400000
VMIN = 1737292
assert N == 10**6 and E == 10**8 and S2 == 854900**2
PRICES = {40000: 56100000, 75000: 46000000, 100000: 39400000,
          150000: 37000000, 200000: 25500000, 240000: 26000000,
          275000: 19100000}


@lru_cache(200000)
def guard(d):
    return max(-E, min(low(d), E+2*low((848000+d)//2)))


def horizontal(L, x):
    # Odd horizontal projections starting at the fifth chord.
    return (-212200000*N**6//(2*L+x)**6-212200000*N**6//(3*L+x)**6
            -76000*N**6//L**6)


def tent(x):
    a = x-500000
    value = min(abs(a), max(0, 326000-abs(a)))
    return -value if a < 0 else value


@lru_cache(150000)
def psi(x, X):
    # Exact maximum on the interval. The only interior positive peak
    # is at .663. The reflected peak at .337 is a minimum.
    if x <= 663000 <= X:
        return 163000
    return max(tent(x), tent(X))


def transfer(rate, z):
    # Upper bound on rate times positive excess height in energy units.
    # The negative case uses a grid point above every free height.
    origin = VMIN if rate >= 0 else 1738000
    return -((-rate*max(0, z-origin))//10000)


def make_join(values):
    # Minimize over the common height. For the other two endpoints the
    # extrema of the correction are separated from the field minima.
    @lru_cache(150000)
    def join(high, t, T, u, U, p, q):
        best = 10**20
        last = len(values)-1
        if high:
            for j in range(max(t, u), last+1):
                a = min(values[max(0, j-T):j-t+1])
                b = min(values[max(0, j-U):j-u+1])
                cost = (a+b+2*values[j])//2
                best = min(best, cost-transfer(p+q, (693+j)*1000))
        else:
            for j in range(last-max(t, u)+1):
                a = min(values[j+t:j+T+1])
                b = min(values[j+u:j+U+1])
                cost = (a+b+2*values[j])//2
                z1 = min(last, j+(T if p >= 0 else t))
                z2 = min(last, j+(U if q >= 0 else u))
                cost -= transfer(p, (693+z1)*1000)+transfer(q, (693+z2)*1000)
                best = min(best, cost)
        assert best < 10**20
        return best
    return join


def boxes():
    res = []
    limits = (0, *PRICES, 1400000)
    for x, X in zip(limits, limits[1:]):
        for t, T, c, q in ((0, ORD, 10000, 0), (ORD, 230000, 9927, 1200),
                            (230000, 560000, 8930, 4500), (560000, SPAN, 8648, ELIG)):
            if X <= NARROW:
                c, q = (9539, 3000) if x >= 150000 else (10000, 0)
            if X*X+T*T >= S2:
                assert c*c+q*q <= 10000**2
                res.append((x, X, t, T, c, q))
    return res


def run(tables, join, left, right, turn, high=False):
    m, c, suffix = tables
    x, X, t, T, a, b = left
    y, Y, u, U, g, h = right
    if X <= NARROW and Y <= NARROW:
        return 0
    ord1, ord2 = T == ORD, U == ORD
    if ord1 and ord2:
        return 0
    both = b == ELIG and h == ELIG
    mixed = (b == ELIG) != (h == ELIG)
    narrow = X <= NARROW
    penalty = 4500000 if ord1 or ord2 else 0
    if both or mixed:
        penalty += 8400000
    if mixed:
        penalty += 4800000
    if narrow:
        penalty += PRICES[X]*(1 if high else -1)
    stack = [(x, X, y, Y, t, T, u, U)]
    count = 0
    while stack:
        x, X, y, Y, t, T, u, U = stack.pop()
        if x > Y or X*X+T*T < S2 or Y*Y+U*U < S2:
            continue
        X = min(X, Y)
        y = max(y, x)
        if turn == 1:
            d0 = max(0, t-U, u-T)
            d1 = max(T-u, U-t)
            j, k = t, u
        else:
            d0 = t+u
            if d0 > SPAN:
                continue
            T = min(T, SPAN-u)
            U = min(U, SPAN-t)
            d1 = min(T+U, SPAN)
            j, k = -T, -U
        L = max(x+y, FLOOR)
        if (X+Y)**2+d1**2 < S2 or X+Y < FLOOR:
            continue
        window = both and L >= 940000 and X+Y <= 1060000
        medium = (window and x >= 300000 and Y <= 700000 and min(t, u) >= 690000
                  and max(T, U) <= 980000)
        if (medium and x >= 420000 and Y <= 580000 and L >= 970000
                and X+Y <= 1030000 and min(t, u) >= 800000 and max(T, U) <= 930000):
            continue
        f, r = t//1000, u//1000
        basic = m[f]+m[r]
        floor = basic
        if turn == 1:
            floor = max(floor, max(m[f], m[r])+c[max(f, r)]+c[d0//1000])
        else:
            floor = max(floor, m[d0//1000]+2*c[max(f, r)])
        if narrow and high:
            floor = max(floor, m[f]+suffix[f]+suffix[max(0, t-U)//1000])
        v = radial(x*x+t*t, X*X+T*T)+radial(y*y+u*u, Y*Y+U*U)
        z = 2*radial(L*L+d0*d0, (X+Y)**2+d1*d1)
        d = (g*(L+x)+h*(2*j-U))//10000-(400 if h == ELIG else 0)
        e = (a*(L+y)+b*(2*k-T))//10000-(400 if b == ELIG else 0)
        w = (guard(d) if ord2 else low(d))+(guard(e) if ord1 else low(e))
        if medium:
            z += -73605*100*N**6//L**6+112000000*N**12//(2*(X+Y))**12
            w += projected(L, x, t, U)+projected(L, y, u, T)
        elif both:
            z += -74000*100*N**6//L**6
            w += long_minimum(L, x, t, U)+long_minimum(L, y, u, T)
        else:
            z += -73605*100*N**6//L**6
            w += horizontal(L, x)+horizontal(L, y)
        raw = (206400000 if medium else 206310000)+v+z+w
        target = 60*max(0, N-L) if window else penalty
        if mixed and ((b == ELIG and x >= 790000) or (h == ELIG and y >= 790000)):
            target -= 8400000
        count += 1
        # Rates when the shared vertex is low and high respectively.
        p = 16*psi(x, X) if b == ELIG else 0
        q = 16*psi(y, Y) if h == ELIG else 0
        P = 16*psi(N-X, N-x) if b == ELIG else 0
        Q = 16*psi(N-Y, N-y) if h == ELIG else 0
        if turn == 1:
            costL = transfer(max(p, 0), HEIGHT*1000)+transfer(max(q, 0), HEIGHT*1000)
            costH = transfer(max(P+Q, 0), HEIGHT*1000)
            cost = (costH if high else costL) if narrow else max(costL, costH)
        else:
            # Like signs permit at most one eligible step.
            cost = transfer(max(p, q, P, Q), HEIGHT*1000)
        ok = raw+floor//2-target-cost >= MARGIN
        if not ok and turn == 1 and max(T-t, U-u) <= 20000 and (both or narrow):
            band = (f, (T+999)//1000, r, (U+999)//1000)
            ok = True
            for upper in ((high,) if narrow else (True, False)):
                price = costH if upper else costL
                if raw+floor//2-target-price >= MARGIN:
                    continue
                rates = (P, Q) if upper else (p, q)
                if raw+join(upper, *band, *rates)-target < MARGIN:
                    ok = False
                    break
        # Crossing the phase cut in the positive direction: use basic,
        # not a joint height minimum, for the two low-end improvements.
        if ok and window and X+Y > N:
            ok = raw+basic//2+30000000-cost-8400000 >= MARGIN
        if ok:
            continue
        lengths = (X-x, Y-y, T-t, U-u)
        assert count < 20000000 and max(lengths) >= 5, (
            turn, high, (x, X, y, Y, t, T, u, U), raw, target, cost, basic//2, floor//2)
        i = lengths.index(max(lengths))*2
        row = [x, X, y, Y, t, T, u, U]
        mid = (row[i]+row[i+1])//2
        hi = row[i+1]
        row[i+1] = mid
        stack.append(tuple(row))
        row[i] = mid
        row[i+1] = hi
        stack.append(tuple(row))
    return count


def compare():
    substrate(clip=F(".04"))
    v = fields(HEIGHT)
    join = make_join(v)
    tab, steps = minima(v), boxes()
    assert len(v) == 1108 and len(steps) == 11
    assert [tent(j) for j in (174000, 337000, 500000, 663000, 826000)] == [
        0, -163000, 0, 163000, 0]
    assert all(tent(j) == -tent(N-j) for j in range(0, 1400001, 1000))
    total = 0
    for sign in (-1, 1):
        for i, left in enumerate(steps):
            row = []
            for right in steps:
                count = run(tab, join, left, right, sign)
                if left[1] <= NARROW:
                    count += run(tab, join, left, right, sign, True)
                row.append(count)
            total += sum(row)
            print(sign, i, row, flush=True)
    assert total == 472607  # Regression count, including parents.
    print("outer comparison PASS", total)


if __name__ == "__main__":
    compare()
