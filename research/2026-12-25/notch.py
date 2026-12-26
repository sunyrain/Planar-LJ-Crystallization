"""Three incomplete levels and all walks through P+4, Part L.
Run python -B notch.py with the other certificates in this directory.
Only integer and rational arithmetic is used. No solver is needed.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import isqrt
from functools import lru_cache
import corners as ck
from tips import (
    S,
    b,
    L,
    U,
    cut,
    gap,
    cl,
    minor,
    steps,
    rev,
    routes,
    legs,
    walk,
    sites,
    paths,
    chord,
    widths,
    project,
    ceil,
    phi,
    deriv,
    exterior,
    price,
    upper_x,
)

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def band():
    # In CK the depth shift per point decreases from four levels to three.
    assert F(".78") - F("5.4") / ck.R >= F(".69")
    h0 = 4 * F(".0243") * F(".00406")
    h2 = 2 * F(".00406") ** 2
    cm = F("5.87") * F(3, 4) + F(".060")
    cb = F("5.87") * F(2, 3) + F(".060")
    vtotal = mtotal = F(0)
    for w, _, s, z, _ in ck.inventory(ck.R):
        r = ck.downroot(F(s))
        ratio = max(0, F(".78") - F("5.4") / r)
        y = max((ratio / (1 + ck.mu)) ** 2, F(".919") - F(".0092") * z)
        v = ck.ceilq(2 * z * ck.slope(y) / s**3)
        vtotal += v * cb
        mtotal += v * cm * h0 * w
    f = 2 * F("5.94") * F(".32") * F("4.85") * ck.slope((F(".69") / (1 + ck.mu)) ** 2)
    vtotal += 2 * f * ck.tail(ck.R, 4)
    mtotal += 2 * f * h2 * (ck.J * ck.tail(ck.R, 3) + ck.tail(ck.R, 4))
    tail = 4 * ck.U * F(".69") ** (-6) * (ck.J + F(2, ck.R)) * ck.tail(ck.R, 5)
    for j, k, s in ck.directions(ck.R):
        if j < 0 or (j <= ck.width and k <= ck.depth):
            continue
        n = max(1, j) if k else j - 1
        t = 0
        q = F(0)
        while n:
            sq = max(0, F(".78") * ck.downroot(F(s)) - F("5.4")) ** 2
            if s < 625:
                sq = max(sq, ck.path(j, k, t))
            assert sq > F("1.59") ** 2
            cap = F(".557") if j == 0 else F(".866")
            q = max(q, (cap + 4 * ck.U * max(0, (s / sq) ** 3 - 1)) / s**3)
            m = k + t + 1
            nxt = max(0, j - t - 1) * min(1, F(max(0, 4 - m), m))
            assert 0 <= nxt <= n and (not t or nxt < n)
            tail += ck.ceilq(F(n - nxt, 1 if k else 2) * q)
            n = nxt
            t += 1
    print("variance B, M and outside windows", *[ceil(S * x) for x in (vtotal, mtotal, tail)])
    assert vtotal < F("26.627") and mtotal < F(".063") and tail < F(".029")
    assert 70000 - 23928 - 12624 - 26627 >= 6800
    assert 996 - 127 - 348 - 16 - 63 - 29 == 413


axial = sum(ceil(ck.unit * ck.charge(0, k, 0, True)) for k in range(2, ck.depth + 1))


@lru_cache(None)
def localprice(w):
    return sum(ck.local(w[: j + 1]) for j in range(1, ck.width + 1)) + axial * max(
        0, w[1] - w[0]
    )


def column_cost(c):
    p = len(c)
    ext = c * (2 + ck.width // p)
    return sum(localprice(ext[i : i + ck.width + 1]) for i in range(p))


def columns(z):
    # Depth just after the preceding column change, before any 1's.
    assert z[-1] == 0
    y = low = 0
    right = []
    left = []
    for x in z:
        if x != 1:
            right.append(low)
        if x != 5:
            left.append(y)
        y += (x == 1) - (x == 5)
        if x != 1:
            low = y
    assert y == 0
    return tuple(right), tuple(reversed(left))


def profile(z, pinned, bound):
    # Pin the gaps after the first 'pinned' headings at zero.
    h = len(z)
    high = None
    n = 0
    for g in product(range(9), repeat=h - pinned):
        w = ()
        for i, (d, r) in enumerate(zip(z, (0,) * pinned + g)):
            if d == 1 and z[(i + 1) % h] == 5 and not r:
                break
            w += (d,) + (0,) * r
        else:
            if len(w) - h // 2 < 3:
                continue
            u, v = columns(w)
            assert len(u) == len(v) == len(w) - h // 2
            assert sum(max(0, x - t[i - 1]) for t in (u, v) for i, x in enumerate(t)) == h
            total = column_cost(u) + column_cost(v)
            high = max(total, high) if high is not None else total
            n += 1
    print("windows", z, pinned, n, ceil(F(high * S, h * ck.unit)))
    assert high * 1000 <= bound * h * ck.unit


def profiles():
    profile((5, 5, 1, 1), 0, 234)
    profile((5, 5, 1, 1), 1, 191)
    profile((5, 5, 5, 1, 1, 1), 1, 228)
    profile((5, 5, 1, 5, 1, 1), 1, 228)
    profile((5, 5, 1, 1, 5, 1), 1, 228)
    profile((5, 5, 5, 1, 1, 1), 2, 139)
    assert [
        q * (413 - v) for q, v in [(1, 305), (2, 305), (2, 234), (2, 191), (3, 228), (3, 139)]
    ] == [108, 216, 358, 444, 555, 822]


def turns():
    # Cyclic start at the first backward heading. Zero runs truncated at two.
    def generate(cost, w=()):
        if cost == 0:
            yield w
        for x in (1, 2, 3, 4, 5):
            c = 2 - steps[x][0]
            if c <= cost:
                yield from generate(cost - c, w + (x,))

    cases = Counter()
    for raw in generate(8):
        if sum(steps[x][1] for x in raw) or not 2 <= raw[0] <= 4:
            continue
        for g in product(range(3), repeat=len(raw)):
            u = sum(((x,) + (0,) * n for x, n in zip(raw, g)), ())
            if len(u) < 7 and 2 not in g:
                continue
            t = [(x - u[i - 1] + 3) % 6 - 3 for i, x in enumerate(u)]
            if sum(t) or min(t) < -1 or max(t) > 2:
                continue
            if any(x == t[i - 1] == 2 for i, x in enumerate(t)):
                continue
            if raw[0] == 3:
                raise AssertionError(u)
            if raw[0] == 2:
                continue  # reversed and reflected order starts at 4
            assert u[-1] == 5
            if 2 in raw:
                assert raw == (4, 2, 1, 5) and g[0] >= 2 and g[1] == 0 and g[2] >= 1
                cases["opposed"] += 1
            else:
                assert sorted(raw) == [1, 1, 1, 4, 5, 5]
                if u[1] == 0:
                    cases["one"] += 1
                else:
                    assert u[1] == 5 and u[2] in (0, 1) and u[-2] == 0
                    cases["pair" if u[2] == 0 else "cap"] += 1
    print("cyclic words", dict(cases))
    assert len(cases) == 4


root3 = F(1732051, S)
err = F(".0014")


def angular_grid():
    # Check the remainder about the linear angle at equilateral sides.
    assert (root3 - F(1, S)) ** 2 < 3 < root3**2
    for x, y, z in product([F(k, 200) for k in range(196, 205)], repeat=3):
        c = (x * x + y * y - z * z) / (2 * x * y)
        v = (2 * z - x - y) / root3
        for s in (-1, 1):
            w = v + s * F(".00128")
            assert abs(w) < F(".05")
            value = (1 - w * w / 2 - root3 * (w - w**3 / 6)) / 2
            assert s * (c - value) > F(1, S)
    assert F(".00128") + 3 * 5 * F(".005") ** 2 / 8 < err
    assert F(".05") ** 4 / 24 + F(".05") / S < F(1, S)
    # Bounds for the first and second partials of the cosine and angle.
    assert F(1, 2) / F(".98") + F(".08") / (2 * F(".98") ** 3) < F("1.1")
    assert F("1.02") / F(".98") ** 2 < F("1.1")
    assert F(1) / F(".98") ** 2 < F("1.1") and F(".08") / F(".98") ** 4 < F("1.1")
    assert F("1.1") / F(".80") + F("1.1") ** 2 / F(".80") ** 3 < 5


chain = [(-5, 0), (-4, 1), (-3, 2), (-2, 3), (0, 3), (1, 2), (0, 1), (1, 0)]
stars = [(-4, 3), (-3, 4), (-1, 4), (1, 4), (2, 3)]


def angle(C, p, t, m):
    for i, j in zip(t, t[1:]):
        C[tuple(sorted((i, j)))] += 2 * m
        C[tuple(sorted((i, p)))] -= m
        C[tuple(sorted((j, p)))] -= m
    return (len(t) - 1) * abs(m)


def fan(C, j, w):
    p = chain[j]
    u = next(i for i in range(6) if walk(p, [i]) == chain[j - 1])
    v = next(i for i in range(6) if walk(p, [i]) == chain[j + 1])
    t = [walk(p, [(u - i) % 6]) for i in range((u - v) % 6 + 1)]
    assert len(t) - 1 == (3, 3, 4, 4, 4, 2)[j - 1]
    return angle(C, p, t, w)


def length_bound(i, j):
    x, y = chain[i]
    dx, dy = chain[j][0] - x, chain[j][1] - y
    r2 = (dx * dx + 3 * dy * dy) // 4
    assert r2 * 4 == dx * dx + 3 * dy * dy
    r = F(isqrt(r2 * S * S), S)
    C = Counter()
    w = cost = 0
    pairs = []
    for k in range(i, j):
        u, v = chain[k]
        tx, ty = chain[k + 1][0] - u, chain[k + 1][1] - v
        dot = dx * tx + 3 * dy * ty
        det = dx * ty - dy * tx
        pairs.append((dot, det))
        C[tuple(sorted((chain[k], chain[k + 1])))] += dot
        w -= det
        if k + 1 < j:
            cost += fan(C, k + 1, w)
    assert w == 0
    if i < 2:
        for p in stars:
            cost += angle(C, p, [walk(p, [a % 6]) for a in range(7)], -dx)
    linear = F(sum(map(abs, C.values())), 50) + err * root3 * cost
    fees = []
    for ref in range(i, j):
        fee = 0
        for k, (dot, det) in enumerate(pairs, i):
            D = Counter()
            n = sum(fan(D, idx, 1) for idx in range(min(ref, k) + 1, max(ref, k) + 1))
            t = min(
                F(".048") * n, F(sum(map(abs, D.values())), 50) / (root3 - F(1, S)) + err * n
            )
            fee += (
                F(4, 50) * (r + F(1, S)) * t
                + max(0, dot) * t * t / 2
                + root3 * abs(det) * t**3 / 6
            )
        fees.append(fee)
    return int(S * (r - (linear + min(fees)) / (4 * r)))


table = [
    {(-4, 1): 1350000, (-5, 0): 1840000, (-2, 3): 1680000},
    {(-3, 2): 1990000, (-4, 1): 1730000, (-5, 0): 1850000},
]


def chords():
    angular_grid()
    for t, row in enumerate(table):
        for p, need in row.items():
            x = length_bound(chain.index(p), 6 + t)
            print("chord", p, t, x)
            assert x >= need


def field(origins, row, T):
    # all paths via common descendants with at most one horizontal jump
    out = set()
    for start, p in origins:
        for k in range(max(start[1], T[1]), max(row, start[1], T[1]) + 1):
            for A, e in legs(start, k):
                for B, f in legs(T, k):
                    if abs(A[0] - B[0]) <= 2:
                        for m in routes(A, B):
                            path = p + e + m + rev(f)
                            if all((u - v) % 6 != 3 for u, v in zip(path, path[1:])):
                                out.add(path)
    return out


def earcalc(m):
    origins = [((1, 1), (1,)), ((2, 0), (0,))]
    starts = [(A, p + z) for start, p in origins for A, z in legs(start, m)]
    Q = {}
    for T, f in sites(m, 0 if m == 2 else 1, m * b, m - 3):
        x, y = T
        if T in [(1, 1), (2, 0)]:
            continue
        if y < 2 and -2 - (2 - y) < x < 2 - y:
            continue
        if m == 3 and y < 2 and y - 6 < x < 2 - y:
            continue
        w = []
        for u in paths(T, m, starts):
            if chord(u) >= cut:
                break
            w.append(u)
        else:
            w += list(field(origins, m, T))
            if m == 3 and T in [(-4, 2), (-5, 1), (-6, 0)]:
                w.append((1, 2, 2, 3) + (4,) * (3 - y))
            if m == 3 and T == (-2, 2):
                w.append((1, 2, 3))
            if T == (5, -1):
                w.append((0, 0, 5))
            if T == (5, 1):
                w.append((0, 1, 0))
            if T == (6, 0):
                w.append((0, 1, 0, 5))
            if T == (6, 2):
                w.append((0, 1, 1, 0))
            if T == (4, 2):
                w.append((0, 1, 1))
            if T == (2, 2):
                w.append((1, 1))
            for u in w:
                assert walk((0, 0), u) == T
            if T == (-4, 0):
                f = max(f, 1350000)
            if T == (-5, -1):
                f = max(f, 1840000)
            if T == (-2, 2):
                f = max(f, 1680000)
            if T == (3, -1):
                assert max(map(chord, w)) >= 1590000
            if T == (3, 1):
                f = max(f, 1673000)
            assert w
            d = max([f] + [chord(u) for u in w])
            if d < cut:
                Q[T] = d, price(d, cut, F(0))
    return sum(v for d, v in Q.values())


def single_view(t, sub):
    # Coordinates relative to X (t=0) or Y (t=1).
    row = 2 + t
    starts = []
    if not t:
        origins = [((1, 1), (1,)), ((2, 0), (0,)), ((3, -1), (5, 0))]
        special = {(3, -1): (5, 0)}
    else:
        origins = [((0, 2), (2, 1)), ((1, 1), (1,)), ((2, 0), (0,))]
        special = {(0, 2): (2, 1), (2, 2): (1, 1)}
    special.update({(3, 1): (0, 1), (4, 0): (0, 0), (5, 1): (0, 1, 0), (6, 0): (0, 1, 0, 5)})
    if sub:
        origins.pop()
    for start, p in origins:
        assert walk((0, 0), p) == start
        starts.extend((A, p + z) for A, z in legs(start, row))
    out = {}
    for T, f in sites(row, -t, (2 + t) * b, t - 1 + sub):
        x, y = T
        j = row - y
        if j > 0 and -2 - t - j < x < j - t:
            continue
        if T == (1, 1) or T == (2, 0) and not (t and sub):
            continue
        paths_here = []
        for o in paths(T, row, starts):
            if chord(o) >= cut:
                break
            paths_here.append(o)
        else:
            paths_here += list(field(origins, row, T))
            if not paths_here:
                raise ValueError(T)
            if T in special and not (sub and t and special[T][0] == 0):
                paths_here.append(special[T])
            assert all(walk((0, 0), u) == T for u in paths_here)
            d = max([f] + [chord(u) for u in paths_here])
            if T == (3, 1) and not (t and sub) or T == ((3, -1) if not t else (0, 2)):
                d = max(d, 1673000)
            if T == (3, 1) and t and sub:
                assert d >= 1590000
            if (x + t, y + 1 - t) in table[t]:
                d = max(d, table[t][(x + t, y + 1 - t)])
            if d < cut:
                out[x + t, y + 1 - t] = d
    return sum(price(d, cut, 0) for d in out.values())


def two():
    for m in (2, 3):
        r = earcalc(m)
        print("one", m, r)
        assert 2 + F(r, S) + phi(F(3)) + exterior(0) < F("3.87")
    for sub in (0, 1):
        q = [single_view(t, sub) for t in (0, 1)]
        cross = 2 * phi(F("1.98" if sub else "2.98"))
        d = 5 - sub + F(sum(q), S) + cross + 2 * exterior(0)
        print("pair", sub, q, ceil(S * d))
        assert d < F("6.40" if sub else "7.54")


def opposed():
    # Two ears with the force direction of Section 577 in each frame.
    for j in range(1, 10):
        w = (1, 2) + (3,) * j + (4, 5)
        assert upper_x(w, 72) <= 0
        if j >= 4:
            assert chord(w) >= 2250000
        if j >= 7:
            assert chord(w) >= cut
        v = (1, 2) + (0,) * j + (4, 5)
        if j >= 5:
            assert chord(v) >= 3240000
        if j >= 6:
            assert chord(v) >= cut
        if j >= 2:
            assert chord((0,) * j) >= 1949000
    assert F(".78") * 10 - 4 * F("1.02") > F("3.5")
    lam = F(".34")

    def both(r):
        return phi(F(r)) + 2 * lam * deriv(F(r))

    cross = phi(F("1.22")) + phi(F("2.25")) + both("1.949") + both("3.24")
    single = (
        F("2.303654") + F(".736121") + exterior(lam) + phi(F(3)) + lam * F(".30") / F(".98")
    )
    print("opposed", ceil(S * single), ceil(S * cross), ceil(S * (2 * single + cross)))
    assert 2 * single + cross < F("7.14")


@lru_cache(None)
def detours(z):
    t = widths(z)
    return [
        (w, h, sum(project(240 * k - h, abs(u - w)) for k, u in zip(z, t)))
        for w in t
        for h in range(0, 1440, 20)
    ]


def leafcalc(h, q):
    origins = [((0, 0), ())]
    A, B = 1072, 1388
    Q = {i: {} for i in range(A, B, 4)}
    for Y, d in sites(h, 1 if h == 1 else 0, b * (h + 1), h - q):
        if Y == (0, 0):
            continue
        x, y = Y
        # if h=0: k>=3 from horizontal edges; upper neighbors cannot occur
        if h == 0 and y < 0 and abs(x) <= -y:
            continue
        adj = [i for i, (u, v) in enumerate(steps) if v >= y and abs(u - x) <= v - y]
        zlist = set()
        for z in paths(Y, h, [(A, t) for A, t in legs((0, 0), h)]):
            if chord(z) - b >= cut:
                break
            zlist.add(z)
        else:
            zlist.update(field(origins, h, Y))
            assert zlist
            lower = max(d, gap, max(chord(z) for z in zlist) - b)
            if lower >= cut:
                continue
            for t in Q:
                if h == 0 and t >= 1176:
                    continue
                if any(
                    minor(t + 2 - i * 240) + 2 + {0: 11, 1: 0, 2: 11, 3: 22, 4: 33, 5: 22}[i]
                    <= 292
                    for i in adj
                ):
                    continue
                mn = lower
                for z in zlist:
                    e = {0: 11, 1: 0, 2: 11, 3: 22, 4: 33, 5: 22}[z[0]]
                    ang = t + 2 + 720
                    add = e + 2
                    val = max(v + project(ang - j, add + w) for w, j, v in detours(z))
                    mn = max(mn, val)
                    if mn >= cut:
                        break
                if mn < cut:
                    Q[t][Y] = (mn, price(mn, cut, 0), zlist)
    return Q


def proj(t, axis, W):
    def po(w):
        e = {0: 11, 1: 0, 2: 11, 3: 22, 4: 33, 5: 22}[w[0]]
        return -sum(project(240 * k - axis + 720, v + e) for k, v in zip(w, widths(w)))

    return min(map(po, W)) - project(t + 2 - axis, 2)


@lru_cache(None)
def bands(d):
    out = []
    for i in range(d, cut, 5000):
        t, u = F(i, S), F(i + 5000, S)
        low = 12 * L / u**8 - 12 * U**2 / u**14
        assert low > 0
        out.append((ceil(S * phi(t)), int(S * low)))
    return out


def weighted(t, q):
    axis = 210 * 4
    lam = F(".34")
    assert minor(t + 2 - axis) >= 362
    ct = -F(cl[min(720, minor(t + 2 - axis) + 2)], S)
    total = ceil(
        S
        * (1 + exterior(lam) + phi(F(3)) + lam * (F(".30") / F(".98") + deriv(F("1.02")) * ct))
    )
    for d, _, w in q.values():
        x = proj(t, axis, w)
        if x >= 0:
            total += price(d, x, lam)
        else:
            total += max([0] + [p - ((-34 * x) * v // (100 * S)) for p, v in bands(d)])
    return total


def leaves():
    t = F(".00007")
    assert F(".00001") / t + 6 * (156 * F("1.20") ** 2 + 84 * F("1.20")) * t < F(".30")
    for h, q, goal in [
        (0, 0, 2070000),
        (1, 1, 3430000),
        (0, 2, 3360000),
        (1, 2, 3700000),
        (2, 2, 3700000),
    ]:
        Q = leafcalc(h, q)

        def plain(t):
            return 1053886 + sum(p for _, p, _ in Q[t].values())

        worst = max(weighted(t, Q[t]) if q == 2 and h and t >= 4 * 318 else plain(t) for t in Q)
        print("attachment", h, q, worst)
        assert worst < goal
        if (h, q) == (1, 1):
            small = max(plain(t) for t in Q if t < 4 * 305)
            print("near bisector", small)
            assert small < 2320000
    assert 2 * phi(F("1.98")) < F(".071")
    assert phi(F("1.22")) < F(".54")
    # A second point on a two-edge chain sees the flat boundary.
    points = 3 * phi(F("1.22"))
    for j in range(3, 9):
        d = max(chord((0,) * j), int(F(".78") * j * S))
        assert d >= 2 * gap
        points += phi(F(d, 2 * S))
    assert 9 * F(".78") > 7
    print("straight row", ceil(S * points))
    assert points < F("2.00")


if __name__ == "__main__":
    turns()
    chords()
    two()
    opposed()
    leaves()
    profiles()
    band()
    print("notch PASS")
