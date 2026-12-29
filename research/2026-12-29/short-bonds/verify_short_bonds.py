"""Exact rational certificate for Uniform isoperimetry for short bonds.

Python 3.10+, standard library. No floating point or external data.
"""
from fractions import Fraction as Q
from math import comb

alo, ahi = Q("1.060911"), Q("1.060912")
a, rho, b = Q(".88"), Q(".44"), Q("1.31")
lam = Q("10.35")
pi_lo, pi_hi = Q("3.141592"), Q("3.141593")
# radius, displacement, multiplier, allowed gap, edge cost, quotient
# deficit constant, square-root constant
rows = [
    (Q("1.22"), Q(".24"), 20, Q("1e-5"), Q(".355"), 440, 200),
    (Q("1.14"), Q(".05"), 2600, Q("1e-5"), Q(".247"), 80000, 40000),
    (Q("1.13353"), Q(".005"), 50000000, Q("1e-7"), Q(".235"),
     1600000000, 700000000),
]


def require(cond, label):
    if not cond:
        raise ArithmeticError(label)


def pi_bounds():
    def series(q, n):
        return sum(Q((-1)**j, (2*j+1)*q**(2*j+1)) for j in range(n+1))
    require(pi_lo < 16*series(5, 7)-4*series(239, 2), "pi lower")
    require(pi_hi > 16*series(5, 8)-4*series(239, 1), "pi upper")
    print("Machin bounds:", pi_lo, "< pi <", pi_hi)


# Polynomials are in ascending powers. Finite certificate on [l,r]
# by the sign of (1+t)^degree P((l+r*t)/(1+t)).
def add(*pp):
    out = [Q(0)] * max(map(len, pp))
    for p in pp:
        for i, c in enumerate(p):
            out[i] += c
    return out


def mul(*pp):
    out = [Q(1)]
    for p in pp:
        if isinstance(p, (int, Q)):
            out = [p*c for c in out]
        else:
            z = [Q(0)]*(len(p)+len(out)-1)
            for i, u in enumerate(out):
                for j, v in enumerate(p):
                    z[i+j] += u*v
            out = z
    return out


def nonneg(p, l, r, depth=0):
    require(depth < 13 and l < r, ("interval", l, r))
    n = len(p)-1
    # Homogeneous Horner formula.
    result, den = [p[-1]], [Q(1)]
    for c in p[-2::-1]:
        den = mul(den, [1, 1])
        result = add(mul(result, [l, r]), mul(c, den))
    if min(result) >= 0:
        return 1
    m = (l+r)/2
    return nonneg(p, l, m, depth+1)+nonneg(p, m, r, depth+1)


def circle(h, alpha):
    # q = alpha*x^3, z = h^2*x, x = r^-2.
    q = [0, 0, 0, alpha]
    def power(k):
        return [comb(k, j)*(-h*h)**j for j in range(k+1)]
    def numerator(p):
        return [comb(p-1, j)**2*h**(2*j) for j in range(p)]
    den = power(11)
    m3 = mul(numerator(3), power(6))
    m6 = numerator(6)
    g = add(mul(2, m3), mul(-2, den), mul(q, add(den, mul(-1, m6))))
    return q, den, g  # G = q*g/den


def check_circles():
    mid = rows[1][0]
    for r, h, w, *_ in rows:
        size = 0
        for alpha in [alo, ahi]:
            q, den, g = circle(h, alpha)
            # w*G - phi + 2*q*max(1-lam*x,0), divided by q
            p = add(mul(w, g), mul(add(q, [-2]), den))
            size += nonneg(add(p, mul([2, -2*lam], den)), Q(0), 1/lam)
            size += nonneg(p, 1/lam, 1/max(mid, r)**2)
            if r < mid:
                neg, pos = Q("7.31e-8"), Q("6.55e-7")
                size += nonneg(add(mul(q, g), mul(neg, den)), 1/mid**2, 1/r**2)
                size += nonneg(add(mul(q, g), mul(-pos, den)),
                               1/Q("2.274")**2, 1/mid**2)
                z = alpha/r**6
                require(z < 1 and z*(2-z) < Q(".751"), "weak attraction")
                margin = pos - 7*neg
                require(r+mid < Q("2.274") and margin > Q("1e-7"), "witness")
                require(w*margin > 8*Q(".751"), "witness budget")
        print("Circle R =", r, "certified polynomial subintervals:", size)
    print("One witness pays for seven weak pairs. Net gain >=", margin)


def annular_prices():
    rings = [(880, 1660, "7.07"), (1510, 2260, "1.18"),
             (2110, 2860, ".26"), (2710, 3460, ".081"), (3310, 4060, ".033")]
    total = Q(0)
    step = 5  # units 1/1000
    for lo, hi, price in rings:
        cost = Q(price)
        weights = {}
        count = 0
        for i in range(lo, hi, step):
            l, u = Q(i, 1000), Q(i+step, 1000)
            dist = max(Q(0), alo/u**6-1, 1-ahi/l**6)
            share = min(Q(1), Q(i+step-lo, 150) if lo > 880 else Q(1),
                        Q(hi-i, 150) if hi < 4060 else Q(1))
            weights[i] = share*max(Q(0), 1-dist**2)
        for i, p in weights.items():
            for j in range(lo, i+1, step):
                z = Q(880**2-(i-j+step)**2, 4*(i+step)*(j+step))
                t = 1 + z/6 + 3*z**2/40 + 5*z**3/112
                require(0 < z < 1 and
                        (pi_hi*(p+weights[j]))**2 <= 4*z*(cost*t)**2,
                        ("angular comparison", i, j))
                count += 1
        print("Annulus", lo, hi, "price", cost, "cell pairs", count)
        total += cost
    tail = Q(".032")
    require(4*ahi/(a*a*(Q("4.06")-rho)**4) < tail, "row tail")
    require(total+tail < Q("8.66") and Q("8.66")-Q("3.38212") < Q("5.28"),
            "deletion")
    print("Row positive attraction <=", total+tail, "< 8.66")


def check_kernel():
    def coeff(p, j):
        return Q(comb(p+j-1, j)**2*comb(2*j+2, j), (j+1)**2)
    z = rho*rho/lam
    n = 10
    u3 = sum(coeff(3, j)*z**j for j in range(n+1))
    u4 = sum(coeff(4, j)*z**j for j in range(n+1))
    ratio = 4*Q(n+5, n+2)**2*z
    require(36*rho*rho < 9 and 0 < ratio < 1, "kernel ratios")
    u4 += coeff(4, n+1)*z**(n+1)/(1-ratio)
    require(lam*u3 - 9*u4 > Q(".02"), "two-disk comparison")
    print("Two-disk comparison: lambda*U3 - 9*U4 > .02 at endpoint")
    A, B = Q(".05666"), Q(".01128")
    require(2*ahi*4/(pi_lo**2*rho**4*15*27) < A, "normal coefficient")
    require(2*ahi/(rho**2*12*81) < B, "area coefficient")
    d, f = Q(".445"), Q(".29")
    counts = 0
    for l, r, k in [(a, Q(".93"), 32), (Q(".93"), b, 36)]:
        # [f/2*(d+w(l)) - A*l - 2B/3]*l^8
        p = add(mul([0]*8+[1], [f*d/2-2*B/3, -A]), mul(f*k/2, [1, -2, 1]))
        counts += nonneg(p, l, r)
    require(A*b + 2*B/3 < f*d and B/3 < f*d/2, "side endpoints")
    print("Face budget 29/100 certified. Polynomial subintervals:", counts)


def check_local_defects():
    l, u = Q(".999"), Q("1.001")
    c, bcos = Q(".502"), Q(".863")
    require(c < 1-(2*pi_hi/7)**2/2, "seven directions")
    for x in (l, u):
        for y in (l, u):
            require(x*x+y*y-2*x*y*c < l*l, "neighbour angular gap")
        for y in (rows[0][0], Q("1.72")):
            require(x*x+y*y-2*x*y*bcos < l*l, "no extra point")
    require((1+16*c**5-20*c**3+5*c)/2 > bcos*bcos, "five angles")
    require(Q("2.237")**2 > 5 and Q("2.236")**2 < 5, "root five")
    for x in (l, u):
        for y in (l, u):
            require(x*x+y*y-2*x*y*(1+Q("2.236"))/4 < a*a, "top site")
    require(36/u**8 > 35 and 32*Q(".07")**2 > Q(".000035"), "marked")
    require(32/rows[0][0]**8 > 6, "strain")
    require(2*444+54*444*Q(".355")/Q(".000035")+72 < 244000000, "defects")
    print("Six-neighbour and empty-annulus implication verified.")


def constants():
    r0, r1, r2 = [row[0] for row in rows]
    require(r2**6 < 2*alo and r2 > 1, "trace")
    require(r0*r0 < 2*a*a and a*a > rho*rho+(b/2)**2, "empty disks")
    # sin^2(pi/5)=(5-sqrt(5))/8, cos(pi/4)=sqrt(2)/2
    require(Q(2237, 1000)**2 > 5 and
            (b/(2*r2))**2 < (5-Q("2.237"))/8, "six sides")
    for r, cosine in [(r0, Q(".76")), (r1, Q(".707"))]:
        require((1-(2*pi_hi/9)**2/2+(2*pi_hi/9)**4/24-(2*pi_hi/9)**6/720
                 > cosine) if r == r0 else 2*cosine*cosine < 1, "angle")
        for x in [a, r]:
            for y in [a, r]:
                require(x*x+y*y-2*x*y*cosine < a*a, "degree")
    for r, h, w, gap, wr, D, C in rows:
        require(r-h > Q(".855") and r < Q(4, 3), "translation")
        require(36*(r-1)**2/r**8 >= wr and wr < Q(".445"), "bond cost")
        require(r == r2 or (1+w)*gap < Q(".71")*wr, "connected")
        require((1+w)*(Q("5.28")+gap) < Q(".71")*wr*D, "quotient")
        require(2*pi_hi*rho < 3*r and r*(D+4) < C*2*pi_lo*rho, "root")
        require((r/a)**2+Q(1, 2) < Q("2.43") and r*r < a*r+a*a, "diameter")
        print("R", r, "quotient deficit", D, "lift deficit", D+4, "root", C)
    require(r0*444/2 < 271 and Q("2.43")*444 < 1100, "diameters")


if __name__ == "__main__":
    pi_bounds()
    check_circles()
    check_kernel()
    constants()
    check_local_defects()
    annular_prices()
    print("PASS. All scalar certificates verified using rational arithmetic.")
