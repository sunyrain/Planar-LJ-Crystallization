"""Outer boxes in the proof of the first unrestricted crossing.

Run with assertions enabled. The two neighboring steps have horizontal
components x,y and absolute height changes t,u. An uppercase endpoint is
an upper bound. All length bounds use units of 1/N, energies 1/E.
"""
from functools import lru_cache
from fractions import Fraction as F
from cap import substrate
from zig_field import E, H, fields, minima

N = 10**6
SPAN = (H-693)*1000
S2 = 854900**2
FLOOR = 675000
P1, P2 = 106091164*N**6, 106091165*N**6
assert E == 10**8 and H == 1738


def radial(lo, hi):
    # The squared length lies in [lo, hi] in units of N^{-2}.
    if P1 > E*hi**3:
        z = P1//hi**3-E
    elif P2 < E*lo**3:
        z = E-(P2//lo**3+1)
    else:
        return -E
    return z*z//E-E


@lru_cache(200000)
def low(d):
    if d < 1130000:
        return -75950000+267*(d-1130000)
    return radial(d*d, d*d)


@lru_cache(100000)
def other(d):
    return -66371*100*N**6//d**6


@lru_cache(100000)
def even(d):
    return -82414*100*N**6//d**6


def long_minimum(L, x, t, U):
    # Each projected length is compared with the horizontal one.
    a = L*2+x
    b = L*3+x
    u = min(a, (944*a+329*(3*t-2*U)-3000000)//1000)
    v = min(b, (970*b+241*(4*t-3*U)-3000000)//1000)
    assert min(u, v) >= 1130000
    return -212200000*N**6//u**6-212200000*N**6//v**6-2600*100*N**6//L**6


def projected(L, x, t, U):
    z = 0
    for i, a, q in [(2, 944, 329), (3, 970, 241), (4, 981, 190), (5, 987, 156)]:
        d = (a*(L*i+x)+q*((i+1)*t-i*U)-3000000)//1000
        assert d >= 1130000
        z -= 212200000*N**6//d**6
    return z-22500*N**6//L**6


def boxes():
    res = []
    for x, X in ((0, 50000), (50000, 100000), (100000, 200000), (200000, 1400000)):
        for t, T, c, q in ((0, 100000, 10000, 0), (100000, 230000, 9871, 1600),
                            (230000, 560000, 9474, 3200), (560000, SPAN, 8648, 5019)):
            if X <= 200000:
                c, q = 10000, 0
            if X*X+T*T >= S2:
                assert c*c+q*q <= 10000**2
                res.append((x, X, t, T, c, q))
    return res


def run(tables, left, right, turn, high=False):
    m, c, suffix = tables
    x, X, t, T, a, b = left
    y, Y, u, U, g, h = right
    if X <= 200000 and Y <= 200000:
        return 0
    if T == U == 100000:  # ordinary steps, handled analytically
        return 0
    both = b == 5019 and h == 5019
    mixed = (b == 5019) != (h == 5019)
    penalty = 8400000 if T == 100000 or U == 100000 or both else 0
    if mixed:
        penalty += 8400000+4800000  # eligible step plus boundary cost
    vertical = X <= 200000
    if vertical:
        price = {50000: 48000000, 100000: 44000000, 200000: 15000000}
        penalty += price[X]*(1 if high else -1)
    stack = [(x, X, y, Y, t, T, u, U)]
    count = 0
    while stack:
        x, X, y, Y, t, T, u, U = stack.pop()
        if x > Y or X*X+T*T < S2 or Y*Y+U*U < S2:
            continue
        X = min(X, Y)
        y = max(y, x)
        if turn == 1:  # opposite height increments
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
        medium = (both and x >= 300000 and Y <= 700000 and L >= 940000
                  and X+Y <= 1060000 and min(t, u) >= 690000 and max(T, U) <= 980000)
        if (medium and x >= 420000 and Y <= 580000 and L >= 970000
                and X+Y <= 1030000 and min(t, u) >= 800000 and max(T, U) <= 930000):
            continue  # analytic core
        f, r = t//1000, u//1000
        floor = m[f]+m[r]
        if not medium:
            if turn == 1:
                floor = max(floor, max(m[f], m[r])+c[max(f, r)]+c[d0//1000])
            else:
                floor = max(floor, m[d0//1000]+2*c[max(f, r)])
        if vertical and high:
            floor = max(floor, m[f]+suffix[f]+suffix[max(0, t-U)//1000])
        v = radial(x*x+t*t, X*X+T*T)+radial(y*y+u*u, Y*Y+U*U)
        z = 2*radial(L*L+d0*d0, (X+Y)**2+d1*d1)
        d = (g*(L+x)+h*(2*j-U))//10000-(400 if h == 5019 else 0)
        e = (a*(L+y)+b*(2*k-T))//10000-(400 if b == 5019 else 0)
        w = low(d)+low(e)
        if medium:
            z += -73605*100*N**6//L**6+112000000*N**12//(2*(X+Y))**12
            w += projected(L, x, t, U)+projected(L, y, u, T)
        elif both:
            z += -74000*100*N**6//L**6
            w += long_minimum(L, x, t, U)+long_minimum(L, y, u, T)
        else:
            z += even(L)
            w += other(L+x)+other(L+y)
        target = 60*max(0, N-L) if medium else penalty
        bound = (206410000 if medium else 206300000)+floor//2+v+z+w-target
        count += 1
        if bound >= 400000:  # reserve .004 per nonordinary pair outside the core
            continue
        lengths = (X-x, Y-y, T-t, U-u)
        assert count < 15000000 and max(lengths) >= 5, (turn, (x, X, y, Y, t, T, u, U), bound)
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


if __name__ == "__main__":
    substrate(clip=F(".07"))
    tables = minima(fields())
    R = boxes()
    assert len(R) == 7
    total = 0
    for sign in (-1, 1):
        for i, v in enumerate(R):
            rows = []
            for w in R:
                n = run(tables, v, w, sign)
                if v[1] <= 200000:
                    n += run(tables, v, w, sign, True)
                rows.append(n)
            total += sum(rows)
            print(sign, i, rows, flush=True)
    print("outer boxes PASS, bounds evaluated", total)
