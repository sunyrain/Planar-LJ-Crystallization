"""Local observation, a first regular row, and film errors. Parts XXXIII-XXXV.

All numeric tests use rational or integer arithmetic with assertions enabled.
"""
from fractions import Fraction as F
from math import isqrt
from elastic import mesh, vector

if not __debug__:
    raise RuntimeError("assertions must be enabled")

lo, hi = F("1.06091"), F("1.061")
pi_l, pi_u = F("3.14159"), F("3.14160")
b, B = F(".866"), F(".867")
assert 4*b*b < 3 < 4*B*B


def w(r):
    return 36*(1-r)**2/r**8


def mat(n):
    return [[0]*(8*n-2) for _ in range(8*n-2)]


def edge(a, i, j, x, z, y):
    # Full coordinates (u_x, sqrt(3)*u_y), with site 0 removed.
    p, q = 2*i-2, 2*j-2
    for u, v, sign in [(p, p, 1), (p, q, -1), (q, p, -1), (q, q, 1)]:
        if min(u, v) < 0:
            continue
        a[u][v] += sign*x
        a[u+1][v+1] += sign*y
        a[u][v+1] += sign*z
        a[u+1][v] += sign*z


def form(n, c, d=0, half=False):
    # c times the longitudinal sum minus d times the full sum.
    a = mat(n)
    for i, j in mesh(n):
        h, k = vector(i, j)
        scale = 8 if half and not k and i//4 in (0, n-1) else 4
        assert c % scale == 0 and d % 3 == 0
        edge(a, i, j, c//scale*h*h-d, c//scale*h*k, c//scale*k*k-d//3)
    return a


def subtract_seam(a, s, l, c):
    # v_i = u_i - mean over eight central sites. Subtract c*S_l(s).
    # |u_i-u_avg|^2 = mean_j |u_i-u_j|^2 - variance of the eight.
    assert c % (8*3) == 0
    group = range(4*s, 4*s+8)
    for row in (s-l, s+1+l):
        for i in range(4*row, 4*row+4):
            for j in group:
                edge(a, i, j, -c//8, 0, -c//24)
    for i in group:
        for j in group:
            if i < j:
                edge(a, i, j, c//8, 0, c//24)


def pivots(a):
    # Exact positive definiteness by symmetric Schur complements.
    m = len(a)
    assert a == list(map(list, zip(*a)))
    last = 1
    for i in range(m):
        p = a[i][i]
        assert p > 0, (i, p)
        for j in range(i+1, m):
            for k in range(j, m):
                v = p*a[j][k]-a[i][j]*a[i][k]
                a[j][k], r = divmod(v, last)
                assert not r
        last = p
    return m


def three_rows():
    # Check A <= 6.18 B, each |Du|^2 <= 1.91 B, and two row variances.
    scale = 2400
    assert pivots(form(3, 618*24, scale)) == 22
    for i, j in mesh(3):
        a = form(3, 191*24)
        edge(a, i, j, -scale, 0, -scale//3)
        assert pivots(a) == 22
    for c, x, y in [(84, 600, 200), (126, 300, 300)]:
        a = form(3, c*24)
        for i in range(4, 8):
            for j in range(i+1, 8):
                edge(a, i, j, -x, 0, -y)
        assert pivots(a) == 22
    print("31 three-row forms with 22 positive pivots each")


def observation():
    r, l, u = F(".03163"), F(".968"), F("1.032")
    assert (1-l)**2 == (u-1)**2 > r*r > F(".001")
    assert F(".001")*36/l**8 < F(".047")
    assert 7*F("1.31") < 14
    for h in range(4, 8):
        assert (h*u)**2-16 < 4*F('3.1')**2
    assert (4+2*r)**2-16 < 4*F(".54")**2
    assert l**2-(u/2)**2 > F(".77")**2
    assert 10+3*F("1.31") < 14
    assert (6*u)**2-16 < 4*F("2.4")**2
    assert F("2.4")+2*u < 5
    assert 4*u*u-F("1.31")**2 < 4
    angle = 2*pi_l/3-F("1.92")
    assert angle > 0 and angle**2 > 4*(F(".28")**2+F(".24")**2)*F(".047")
    assert 5*F("1.92") > 3*pi_u
    assert r**2 < F(".13")/(36/l**8)
    # All incident triangles in the annulus are nearly equilateral.
    assert 2*l*l > u*u and 21*b*l*l/2 > 8*u
    assert 1-(u+1)*r > F(".96")**2
    assert F("1.09")*F(".96")*F("1.96") > u+1
    assert F("1.09")*r < F(".035")
    assert F(".036")-F(".036")**3/6 > F(".035")
    assert F("1.10")*(1-(F("1.10")*r)**2/6) > F("1.09")
    assert F("2.2")**2*F(".001")*40 == F(".44")**2
    assert F(".44")+2*F(".036") == F(".512")
    assert (4*F(".965")*(1-F(".256")**2/2))**2 > 13
    assert (4*F("1.035"))**2 < 19
    assert F("1.035")*F(".512") < F(".53")
    assert (F(".53")+B)/2 < F(".70")
    assert (F(".70")+B) < F(".965")*F("1.649")
    assert F("8.351")+F("1.649") == 10 and F("8.349")-F("1.649") > 5
    assert F("8.349")-F(".70")/F(".965") > F("7.62")
    # Three-row bootstrap and the two new diagonal directions.
    assert F(".032")**2+u*F(".477")**2 < F(".49")**2
    assert F("6.18") < F("2.49")**2 and F("1.91") < F("1.383")**2
    assert r/(1-F("2.49")*F(".49")/2) < F(".082")
    assert F("2.49")*F("1.383")/2 < F("1.73")
    for t in (F(".034"), F(".082")):
        assert r+F("1.73")*t*t < t
    t = F(".034")
    assert F("1.383")*t < F(".048")
    assert F(".84")*t*t < F(".032")**2
    assert F("1.26") < F("1.123")**2
    assert F("1.68") < F("1.30")**2
    assert 36*(t*(F("1.123")+F("1.30")*F(".032")/2))**2/l**8 < F(".073")
    assert 2*b-2*F(".032")-F(".048") > F("1.31")
    assert F("1.732")-F(".032") > F("1.31")
    assert F("1.032")**2 < 2*F(".88")**2
    # Transfer the deletions. The deleted atoms are at most 1, 2, 3
    # graph steps above a surviving complete row, respectively.
    for j, k, saving in [(1, 3, ".015"), (2, 5, ".037"), (3, 6, ".055")]:
        D = F("7.62")-j*F("1.083")-F(".288")
        loss = 2*hi*3/(32*F(".44")**2*(D-F(".44"))**4)
        assert k*loss+F(".00001") < F(saving)
        print("deficit", 4+j, "transfer cost in millionths", -(-k*loss*10**6//1))
    assert 8*F(".00466")*F(".00548") < F(".0143")**2
    assert F(".00001") < F(".00317")**2 and F(".0000508") < F(".00713")**2
    assert F(".00466")+F(".00713")/2 < F(".0083")
    assert (F(".0143")+F(".00317")+F(".0083")*F(".00713"))**2 < F(".00031")
    assert 4*F("14.88") < 98*pi_l*F(".44")**2


def row_sums():
    # Upper bounds on the first eight G_l in millionths.
    bounds = (49000, 23000, 1500, 220, 51, 16, 6, 3)
    tail = 2/(7*b**8*40**7)+5*pi_u/(96*b**7*40**6)
    terms = []
    for k in range(1, 41):
        terms.append(sum(F(4, x*x+3*k*k)**4 for x in range(-40, 41)
                         if (x-k) % 2 == 0 and x*x+3*k*k > 4)
                     + 2*(F(1, 20**8)+F(1, 7*20**7)))
    for l, u in enumerate(bounds):
        assert (sum(terms[l:])+tail)*10**6 < u
    return bounds


def band_forms():
    # Nine possible cuts through a strip of 24 rows.
    assert pivots(form(24, 1524, 300)) == 190
    g = row_sums()
    scale = 24*10**6
    a = form(24, 280*scale)
    for s in range(7, 16):
        for l in range(8):
            c = 24*(150*g[l]+(112*10**6 if l == 0 else 0))
            subtract_seam(a, s, l, c)
    assert pivots(a) == 190
    # A comparison over eight row gaps with shared horizontals.
    a = form(9, 264*24, half=True)
    for s in range(8):
        subtract_seam(a, s, 0, 2400)
    assert pivots(a) == 70
    print("band forms, positive pivots 190, 190, 70")


def unit(t, cap):
    # Scalar remainder above, all lengths in [1-t,1+t].
    v = lambda x: (1-hi/x**6)**2-1
    assert 1-t > F(".93")
    assert v(1-t)-v(1)+12*hi*(1-hi)*t < cap*t*t
    assert 12*hi*(hi-1) < F(".78")
    # Convexity for the double displacement.
    assert 156*lo**2 > 84*hi*(1+2*t)**6


def band():
    assert (7*F("1.31"))**2 < 16+4*5**2
    assert F(".13")*F("1.083")**8/36 < F(".083")**2
    assert F("1.083")**8*F(".013")/36 < F(".001")
    assert 1+F("2.083")*F(".083") < F("1.084")**2
    height = F("24.75")-2*F("1.31")
    assert 10*F("2.2") < height
    assert (height-F(".53")-24*B)**2 > 4*F("1.042")**2*F(".083")**2*B*height
    assert F("5.08") < F("2.26")**2
    z = F("1.083")**8/(36*(1-F("2.26")*F(".075"))**2)
    assert z < F(".077") and 280*z/9 < F("2.4")
    assert z*F(".13")*F("5.08") < F(".051")
    t = F(".053")
    assert F("2.4")*F(".13") < 112*t*t
    unit(t, 64)
    assert 64*(F("1.225")+F(".708")*t)**2+F("1.56") < 112
    assert F("1.225")**2 > F("1.5") and F(".708")**2 > F(".5")
    # Nonunit separations k = 1, 2, and k >= 3.
    M = F(".051")
    assert M/2 < F(".16")**2
    assert t+F(".16") < F(".14")*F("1.732")
    assert 4*(F(".25")+F(3, 8))*M < F(".14")**2*F(".75")*9
    assert F(".86")*F("1.732") > F("1.31") and 84*hi/F(".86")**8 < 300
    assert (F(5, 16)+F("7.5")/8)*M < F(".253")**2
    assert 8*b-t-F(".253") > F("6.62")
    q = F(".44")
    far = 16*2*hi/(pi_l*q*q)**2*pi_u/(32*(F("6.62")-2*q)**3)
    assert far+F(".00001") < F(".05")
    assert 1-2*t > F(".855")
    assert (1+2*t)**2 < 2*F(".855")**2
    print("far contribution in millionths", -(-far*10**6//1))
    # Start with the lowest slab, then traverse 19 more backwards.
    value = F(".113")
    for j in range(19):
        value += min(F(".13"), (value-F(".05"))/F("2.4"))
        if j < 6:
            print("slabs", j+1, "millionths rounded down", value*10**6//1)
    assert value > F("2.223") and F(".445") > 2*F(".13")
    assert 5+20*F("24.75") == 500


# q, maximum length u, length error norm R, vector bound d,
# B/T, A/T, v bound t, nonunit ratio, scalar cap, c, g, C, L.
DATA = tuple(tuple(F(str(x)) for x in row) for row in (
    (".113", "1.075", ".07483", ".127", ".068", ".35", ".053", ".86", 64, 112, 150, 27, 10),
    (".01", "1.018", ".01790", ".027", ".035", ".18", ".032", ".96", 55, 90, 65, 10, 7),
    (".001", "1.0054", ".00539", ".008", ".030", ".153", ".011", ".985", 47, 76, 51, 7, 6),
    (".0001", "1.0017", ".00168", ".0024", ".0285", ".145", ".004", ".994", 45, 71, 48, "6.2", 6)
))


def repeated():
    q0 = F(".44")
    assert 12*hi*3/(40*q0*q0) < 5
    assert 4*F(".04")*F("2.75") < ((b-F(".80"))*20-q0)**2
    for q, u, R, d, b0, a0, t, rho, cap, c, g, C, L in DATA:
        assert w(u) > q and u**8*q/36 < R*R
        for x in (d, F(".15")):
            assert F("1.38")*R+F("1.45")*x*x < x
        assert u**8 < b0*36*(1-F("2.26")*d/2)**2
        assert F("5.08")*b0 < a0 and a0*q < F(".04")
        assert c*F("2.64")*b0+g*F(".114")*a0 < C
        assert C*q/30 < c*t*t
        unit(t, cap)
        assert cap*(F("1.225")+F(".708")*t)**2+F("1.56") < c
        assert 2*t < (1-rho)*F("1.732")
        assert a0*q/2 < ((1-rho)*F("1.732")-t)**2
        assert 4*F(".625")*a0*q < (1-rho)**2*F(".75")*9
        assert 42*hi/rho**8 < g
        assert (10/F(".8")**5*(F(1, 20)+F(2, 7)))**2*2*a0 < L*L
    print("four recurrence ranges passed")


def step(t, k, n):
    assert k >= 20 and n >= 30
    C, L = next(row[-2:] for row in reversed(DATA) if t <= row[0])
    scale = 10**50
    r = t/k**7
    up = F(isqrt(scale**2*r.numerator//r.denominator)+1, scale)
    return F(-(-(C*t/n+L*up)*scale//1), scale)


def films():
    p, t = 0, DATA[0][0]
    bounds = {112: (600, "0.009"), 224: (700, "0.0025"),
              560: (1000, "4e-7"), 797: (1200, "3e-9"),
              1050: (1500, "6e-11"), 1220: (1600, "1e-11"),
              1705: (2000, "1.2e-13"), 2275: (2500, "1e-14")}
    tab = {}
    for k, n in ([(20, 92)]*2+[(20, 36)]*6+
                 [(32, 35), (40, 40), (50, 40), (65, 46), (90, 52),
                  (115, 55), (150, 60), (205, 70), (470, 100),
                  (500, 120), (700, 160), (1000, 250), (1500, 300),
                  (2200, 450), (2700, 550), (3200, 600)]):
        p, t = p+k+n, step(t, k, n)
        tab[p] = t
        if p in bounds:
            height, per_length = bounds[p]
            margin = height-500-B*p
            assert margin > 0 and margin**2 > p*F(".04")/8
            assert t < 4*F(per_length)
            print("rows", p, "height", height, "per length below", per_length)
    assert set(bounds) <= set(tab)
    tab[14500] = step(tab[9455], 4695, 350)
    for i, j in [(12705, 14500), (14500, 16505), (16505, 18150)]:
        assert tab[i]*j**7 < 10**8
        print(i, "through", j, "coefficient below 1e8")
    assert 18150*7 == 12705*10 and 18150//20 >= 900
    assert F(10, 7)*F(41, 10) < 6
    assert F("6.2")/900*F(10, 7)**7+F(6, 10000)*6**4 < 1
    assert 20*F(".79")-F(".151") > 14


def triangle_counts():
    z = F(".88")**2
    assert 1+F("1.31")**2 < 4*z and 1 < 2*z
    assert (2-z)**2 < 4*F(".35")**2*(4-z)
    assert F(".433")**2 < F(3, 16) and 36*F(".93")**8 < 32
    for count, depth in [(76, F("14.05")+F("1.31")), (2327, 500)]:
        for m in range(4, 8):
            faces = 2*count+8-2*m
            u = F("2.223")-F(".445")*(m-4)
            gap = F(".433")*faces-4*depth
            assert gap > 0 and gap**2 > F(".35")**2*6*faces*u/36
    assert 20*F(".79")-F(".151") > F("14.05")
    assert 1-2*F(".053") > F(".88") and 2326+4*560 == 4566
    print("at most 75 observed orbits and 2326 above row zero")


if __name__ == "__main__":
    triangle_counts()
    three_rows()
    observation()
    band()
    repeated()
    films()
    band_forms()
