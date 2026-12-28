"""Integer and rational checks for No Terminal Contacts.
Run under Python 3.10 or later, with assertions enabled. Standard library only.
"""
from fractions import Fraction as F
from functools import lru_cache
from bisect import bisect_right
from itertools import product
from math import factorial

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

S = 10**10
a, b = 880, 1220                   # radii in thousandths
lo, hi = F('1.060911'), F('1.060912')
w, h = F(1, 5), F(2, 125)
cuts = [880, 1000, 1035, 1070, 1105, 1147]
bands = [(1220, 1900), (1750, 2500), (2350, 3100),
         (2950, 3700), (3550, 4300)]


def down(x):
    return x*S//1


def up(x):
    return -down(-x)


def coslow(i):
    # Lower bound for cos(i*pi/360), i=0,...,360.
    if i == 360:
        return -S
    if not i:
        return S
    t = F(3141592654*i, 360*10**9)
    return down(sum((-1)**j*t**(2*j)/factorial(2*j) for j in range(14)))


def atan_n(x, n):
    return sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(n+1))


pimin = 16*atan_n(F(1, 5), 11)-4*atan_n(F(1, 239), 4)
pimax = 16*atan_n(F(1, 5), 12)-4*atan_n(F(1, 239), 5)
assert F('3.141592653') < pimin < pimax < F('3.141592654')
assert 359*F('3.141592654') < 360*pimin
cosines = [coslow(i) for i in range(361)]
neg = [-x for x in cosines]
assert all(i < j for i, j in zip(neg, neg[1:]))


def gap(x, y):
    # Maximum integer k for which angle <= k half-degrees is impossible.
    z = max(F(i*i+j*j-a*a, 2*i*j) for i in x for j in y)
    k = bisect_right(neg, -up(z))-1
    return max(0, k)


def angle(i):
    return abs((i-180+360) % 720-360)


outside = [max(angle(i), angle(i+1)) for i in range(720)]
sines = []
for i in range(720):
    # Max of |cos| over the interval, hence lower bound for sin^2.
    k = min(min(angle(j), 360-angle(j)) for j in (i, i+1))
    u = -cosines[360-k]
    assert 0 <= u <= S
    sines.append((S*S-u*u)//S)


def smallest_abs(x, y):
    return min(abs(x), abs(y)) if x*y > 0 else 0


def nearest(j, k):
    best = 0
    for i in range(10*j, 10*k):
        x, y = F(i, 10000)**2, F(i+1, 10000)**2
        q1, q2 = lo/y**3, hi/x**3
        att = 1-smallest_abs(1-q2, 1-q1)**2
        q1 = lo/(y+h*h)**3
        u = 3-12*smallest_abs(F(1, 2)-q2, F(1, 2)-q1)**2
        best = max(best, up(att+w*u/(x if u >= 0 else y+h*h)))
    return best


def second(x, alpha):
    q = alpha/x**3
    return 6*q*(7*q-4)/(x*x)


@lru_cache(None)
def price(i):
    r, R = F(i, 1000), F(i+5, 1000)
    x, y = r*r, R*R
    q, z = hi/x**3, hi/(r-h)**6
    assert z < F(4, 7) and q < F(1, 2)
    # Upper bounds on A'', A''' and A'''' for the three Taylor estimates.
    c2 = max(second(t, al) for t, al in product((x, y), (lo, hi)))
    c3 = 24*q*max(0, 5-14*lo/(y+h*h)**3)/x**3
    c4 = 24*z*max(0, 126*z-30)/(r-h)**8
    c = c2+h*h*(c3+y*c4/3)
    assert c < 0
    return up(q*(2-q)+w*12*q*(1-q)/x), down(-4*w*x*c)


def scaled(n):
    return f'{n//S}.{n%S:010d}'


@lru_cache(None)
def ring(n, first):
    left, right = bands[n]
    rad = [(i, i+5) for i in range(left, right, 5)]
    if n >= 2:
        assert first is None
    data, prev = [], []
    for x in rad:
        u, d = price(x[0])
        t = min(150, (x[1]-left) if n else 150,
                (right-x[0]) if n < 4 else 150)
        assert 0 < t <= 150
        data.append((u, d, t, gap(x, first) if first else 0))
        links = [(gap(x, y), j) for j, y in enumerate(rad)]
        assert min(k for k, _ in links) >= 1
        prev.append(links)
    dp = [[0]*len(rad)]
    for step, (sn, enemy) in enumerate(zip(sines, outside), 1):
        row = dp[-1][:]
        for i, (u, d, t, banned) in enumerate(data):
            if enemy <= banned:
                continue
            gain = ((u-d*sn//S)*t+149)//150
            if gain <= 0:
                continue
            high = max((dp[step-k][j] for k, j in prev[i] if k < step), default=0)
            row[i] = max(row[i], high+gain)
        dp.append(row)
    return max(dp[-1])


def main():
    a0, radius = F(88, 100), F('4.3')
    assert a0-h > F('.855') and F('1.22')**2 < 2*a0*a0
    cost = 2*F(1, 100000)*w/(h*h)
    images = 2*hi/64*(1+F(1, 64)+F(1, 5*32))
    tail = 4*hi*(1+6*w/radius**2)/a0**2/(radius-a0/2)**4
    fixed = up(cost)+up(images)+up(tail)
    print('scale', S, 'motion, images, tail', up(cost), up(images), up(tail))
    print('nearest ends, nearest cost, five annular bounds, total')
    for left, right in zip(cuts, cuts[1:]):
        ct = nearest(left, right)
        rows = [ring(i, (left, right) if i < 2 else None) for i in range(5)]
        total = fixed+ct+sum(rows)
        print(left, right, ct, *rows, scaled(total), flush=True)
        assert total < down(F('3.38'))
    print('All totals below 3.38.')


if __name__ == '__main__':
    main()
