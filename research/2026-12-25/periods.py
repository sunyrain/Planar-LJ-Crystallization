"""All periods, with and without a mesh completion.
Run with assertions enabled. Only integer and rational arithmetic is used.
The geometric and summation arguments are in Parts XIV, XVII and XXXVIII--XL.
"""
from fractions import Fraction as F
from math import isqrt, factorial
from functools import lru_cache
from holes import (inventory, directions, tail, transport, J, U, A, mu, ds,
                   up, report)

if not __debug__:
    raise RuntimeError("This certificate requires Python assertions.")

R = 60
one = F(1)
a, y0, jump = map(F, (".919", ".329", "5.94"))
u, t, d, delta = map(F, (".0202", ".0243", ".00406", ".02"))
h0 = 4*t*ds
h2 = 2*d*ds
H, H1 = F(".247"), F(".216")
floor2 = F(".578")**2
eps = F(5, 3)*F(".0404")
scale = 10**12


def ceilq(x):
    return F(up(x, scale), scale)


def stress():
    # Reuse the rounded totals in holes.stress(16). Transfer its
    # improvement at squared norm 3 also to the first moment.
    gain = F(0)
    r = F(1732050, 10**6)
    assert r*r <= 3 < (r+F(1, 10**6))**2
    for k, fact in [(1, 2), (1, 2), (2, 1)]:
        base = F("12.74")*k/3**4
        prev = F("1.18")*k+(8/r+4/F(".866"))*fact
        now = 16*F(".871")/3 if k == 1 else 8/r+F(".002")
        gain += base*(prev-now)*(F(".008")+k*A)
    assert F(".246522") < H and F(".320392")-gain < H1
    C, K, g = map(F, ("1.62", "1.95", ".87"))
    h = 1+delta
    cost = F(".503")*9*C**2+F(".51")*4*C**2+3*C*K+F("1.011")*2*C
    out = []
    # B, M, N
    for z, b, n, discarded, w in [
            (1, 1, 0, 0, 0), (2*h0, 0, 0, 1, H),
            (2*h0, 0, 1, 2, 2*(H+H1))]:
        L = H*cost*z+(g+F(".00932"))*w+2*A*H*n+2*delta*H*discarded
        D = h*w+2*h*H*discarded
        out.append(2*((1+delta)*L+delta*D+F(".52")*H*b))
    report("stress", *out)
    assert all(x < F(y) for x, y in zip(out, ("15.367", ".508", "1.800")))
    return out


def trace():
    # Cauchy inequality with the square root of the diagonal
    # of the covariance matrix. Three families of crossing times.
    assert 2*F(".867")+2*J*F(".014") < F("1.767")
    assert F("1.767")/6+(3*mu+F(6, 4))/R < F(".320")
    assert F(".866")**2 < F(3, 4) < F(".867")**2
    assert y0*(1+mu)**2 < floor2 and a*(1+mu)**2 < 1-eps
    assert F(4, 3)*F(".08")**2 < F(".0092")*(1-eps)
    print("weighted crossing trace below 0.320 r")


def slope(y):
    return 4*U*(1/(a*y**3)+1/(a*a*y*y)+1/(a**3*y))


def fee(ratio2):
    return F(".008")+F("25.48")*F(5, 3)*u+4*U*(ratio2**(-3)-1)


def price(data, ceiling=F(".93")):
    assert fee(one) < F(".866")
    assert F(".93")-F(256, 400) < floor2
    assert F(3)*(F(".93")-F(3, 400)) > F("1.01")**2
    assert 16**2*floor2 > F("1.01")**2
    # Endpoints missing from X have a separate credit.
    assert 2*(2*F("1.06091")-U**2/27) > 4
    big = fee(floor2)
    B, E = J+F(3, R), J+F(1, R)
    M = big*(J+F(2, R))*tail(R, 5)
    N = big*B*E*tail(R, 4)
    O = F(0)
    for (j, k, s), (_, _, ss, z, _) in zip(directions(R), data, strict=True):
        assert s == ss
        test = max(floor2, ceiling-F(s, 400))
        bound = 1-eps-F(".0092")*z
        assert test <= max(floor2, bound)
        if s < 256:
            assert bound >= floor2
        if s < 25:
            assert s*bound > F("1.02")**2
        cost = fee(test)/s**3
        if j >= 0:
            w = max(j, 1)
            M += cost*(w-int(k == 0))/2
            N += cost*((w+1)*max(k, 1)-int(k > 0))
        elif j <= -k:
            w = max(1, -j-k)
            M += cost*w/2
            O += cost*((w+1)*k-1)
        else:
            x, y = j+k, -j
            N += cost*(x*(2+y)-1)/2
            O += cost*(y*(2+x)-1)/2
    report("blocked", M, N, O)
    assert M < F(".181") and N < F(".753") and O < F(".550")
    tilt = sum((j-1)*fee(max(floor2, ceiling-F(j*j, 400)))/(2*j**6)
               for j in range(2, R+1))
    phi = 2*F("1.06091")/64-U**2/4096
    assert tilt < F(".022")
    assert 2*(phi-fee(one)/64) > F(".038")
    report("horizontal asymmetry", tilt)
    return M, N, O


def good(data, theta=F(".16")):
    # Translation error per diagonal sums to J_p ds (M+N).
    # On the far tail use (x+y)^2 <= 2 x^2 + 2 y^2.
    unit = 2*jump*F(".320")*F("4.85")*slope(y0)
    vb = unit*2*tail(R, 4)
    vm = unit*2*h2*(J*tail(R, 3)+tail(R, 4))
    mb = (1+theta)*F(".188")/3+F("4.85")*tail(R, 5)
    mm = F("4.85")*h0*(J*tail(R, 4)+tail(R, 5))
    report("tail variance", vb, vm)
    for width, _, s, z, leak in data:
        y = max(y0, a-F(".0092")*z)
        v = ceilq(2*jump*z*slope(y)/s**3)
        vb += v
        vm += v*h0*width
        f = F(".033")+leak
        mb += f/s**3
        mm += (f*h0+(1+1/theta)*h2)*width/s**3
    report("variance", vb, vm)
    report("mean", 156*mb, 156*mm)
    assert vb < F("39.380") and vm < F(".098")
    assert 156*mb < F("12.624") and 156*mm < F(".016")
    return vb+156*mb, vm+156*mm


def check(data, ceiling):
    B, M, N = stress()
    lm, ln = transport(R, u)
    assert lm < F(".153") and ln < F(".276")
    b, h = good(data)
    m, n, o = price(data, ceiling)
    B = 70-B-b
    M = F(".996")-M-lm-h-m
    N = F("1.992")-F(".040")-N-ln-h-n
    O = F("1.992")-o
    print("remaining lower millionths", [-up(-x, 10**6) for x in (B, M, N, O, (N+O)/2)])
    rem = F(".996")-F(".508")-F(".153")-F(".016")-F(".098")
    assert rem == F(".221")
    assert 70-F("15.367")-F("39.380")-F("12.624") > 2*F("1.301")
    pair = F("3.984")-F(".040")-F("1.800")-F(".276")-F(".016")-F(".098")
    assert pair-F(".753")-F(".550") >= 4*F(".11")
    assert F("1.992")-F(".550") >= 2*F(".11")
    assert rem-F(".181") >= 2*F(".02")
    assert rem-F(".181")-F(".020")-F(".022")+F(".038")-F(".011") >= 2*F(".012")
    assert F(".012")-F(".002") >= F(".010")
    assert 2*H*((1+delta)*delta+delta*delta) < F(".011")
    assert F(".11")-F(".026") >= F(".08")
    print("all periods and inclinations PASS")

@lru_cache(None)
def cosine(x):
    if x >= F("3.14159"):
        return -one
    return max(-one, sum((-1)**i*x**(2*i)/factorial(2*i) for i in range(8)))


def path(j, k, sharp):
    """Squared lower distance on a path from an upper tip.
    One entering diagonal, j (or j-1) horizontals, remaining diagonals.
    """
    seq = [1]+[0]*j+[1]*(k-1) if k else [1]+[0]*(j-1)+[-1]
    lo, hi = F(".98"), F("1.02")
    sig = [0]
    for v, w in zip(seq, seq[1:]):
        sig.append(sig[-1]+int(v != w))
    h = len(seq)*lo**2
    for m in range(len(seq)):
        for i in range(m):
            diff = abs(seq[m]-seq[i])
            turns = sig[m]-sig[i]
            angle = F("1.048")*diff+F(".144")*(m-i-turns)
            if sharp:
                if diff:
                    assert diff == turns
                else:
                    assert turns in (0, 2)
                angle += (F(".096") if diff else F(".144"))*turns
            else:
                angle += F(".192")*turns
            c = cosine(angle)
            h += 2*c*(lo if c >= 0 else hi)**2
    return h


def downroot(x):
    return F(isqrt(x.numerator*scale**2//x.denominator), scale)


def centre(j, k):
    # Compare the tips with the midpoints of their bases.
    rr = (F(2*j+k, 2))**2+F(3, 4)*max(0, k-1)**2
    return F(".578")*downroot(rr)-(F(".90") if k else F("1.80"))


def terrace():
    lo, hi, D = F(".98"), F("1.02"), F("1.72")
    assert hi**2-(lo/2)**2 < F(".90")**2
    assert (D**2-hi**2)/(2*hi) > F(".94")
    assert 2*hi**2*(1+sum((-1)**i*F("1.143")**(2*i)/factorial(2*i)
                          for i in range(7))) < D**2
    assert F("1.143") < F("3.14159")/3+F(".096")
    assert F(".578")*(5-F(".867"))-F(".90") > hi
    assert F(".578")*5-F("1.80") > hi
    assert F(".578")*F(".867")+F(".90") < F("1.80")
    assert 2*F(".867")*2 < (F(1, 2))**2*16

    number = 0
    for j in range(5):
        for k in range(6):
            if 1 < j*j+j*k+k*k < 25:
                assert path(j, k, False) > hi**2
                number += 1
    print("preliminary separation", number, "short paths")
    blocked = outside = F(0)
    for j, k, s in directions(R):
        if s >= 256:
            assert centre(j, k) > 0
            diff = 4*U*max(0, centre(j, k)**(-6)-(floor2*s)**(-3))
            count = F(abs(2*j+k), 4)+F(".75")*(downroot(F(s))+one/scale)+1
            outside += ceilq(count*diff)
        if -k < j < 0:
            continue
        width = max(j, -j-k)
        n = F(max(1, width), 2) if k else F(j-1, 2)
        q = D**2
        if s == 4 and k == 0:
            q = F("1.88")**2
        if s < 256:
            q = max(q, path(width, k, True))
        q = max(q, max(0, centre(j, k))**2)
        cost = fee(min(one, q/s))/s**3
        blocked += ceilq(n*cost)
    assert F(".578")-F("1.80")/R >= F(".548")
    residual = F("1.267")*4*U*F(".548")**(-6)*tail(R, 5)
    assert F("1.25")+F(1, R) < F("1.267")
    report("one upper layer, blocked, good, tail", blocked, outside, residual)
    assert blocked < F(".1741") and outside < F(".0341") and residual < F(".0013")
    assert F(".221")-F(".1741")-F(".0341")-F(".0013") >= 2*F(".005")
    print("one incomplete layer PASS")


def hexagon():
    # Enclose sine and cosine by their alternating series on [-1.3, 1.3].
    def sin_lo(x):
        z = sum((-1)**i*x**(2*i+1)/factorial(2*i+1) for i in range(8))
        return z if x >= 0 else z+x**17/factorial(17)

    def sin_hi(x):
        return -sin_lo(-x)

    def cos_hi(x):
        return cosine(x)+x**16/factorial(16)

    l, u, D, T = map(F, (".98", "1.02", "1.72", "1.136"))
    pi0 = F("3.14159")
    assert 2*u**2*(1+cos_hi(T)) < D**2
    assert 5*T < 2*pi0 and D**2+l*l-u*u > F("1.35")*2*u**3
    low, high = F("1.002"), F("1.270")
    assert (pi0-T)/2 > low and (5*T-pi0)/2 < high
    assert low-T == F("-.134") and 4*T-pi0-low < F(".401")
    assert low-2*T == -high and 3*T-pi0-low < F("-.735")
    assert cosine(F(".401")) > F(".91") and F("1.35")*l*F(".91") > 1
    w = F(".85")
    assert cos_hi(low) < F(".54") and cos_hi(F(".735")) < F(".75")
    assert F("2.5")*cos_hi(low)+w*sin_hi(low) < F("2.08")
    assert F("2.5")*sin_lo(low) > w
    assert F("1.5")**2+w*w < F("1.73")**2
    assert F(".5")*cos_hi(F(".735")) < w*sin_lo(F(".735"))
    assert (w+w*cosine(F(".401"))-F("1.5")*sin_hi(F(".401")))/2 > F(".52")
    assert F("1.5")*cosine(F(".401")) > w
    for x in (-high, F("-.735")):
        assert w*cosine(x)-F(".5")*sin_hi(x) > F(".72")
    for a0 in (low, T):
        z = sum((F("2.5")-i)*cosine(a0-i*T)+w*sin_lo(a0-i*T)
                for i in range(3))
        assert u*z/3 > F(".939")
    loss = F("2.08")-l*F("1.35")*(F(".52")+F(".72"))
    assert l*F("1.35")*(F(".52")+2*F(".72")) > F("1.73")
    assert 0 < loss < F(".44")
    assert F(".939")-(u-l)*loss/3 > F(".933")
    assert u*(F("2.5")*F(".54")+F("1.5")+F(".5")*F(".75"))/3 < F("1.10")
    assert (F("2.5")*(u-l)+2*(u*F(".535")+u-l))/6 < F(".22")
    assert F("1.10")**2+F(".22")**2 < F("1.13")**2
    assert u*u/2 < F(".933")**2
    for r in (F(".933"), F("1.13")):
        assert 6*(2*F("1.06091")/r**6-U*U/r**12)-F("3.385") > F(".30")
    print("six-sided faces, centroid radii and insertion PASS")

if __name__ == "__main__":
    trace()
    data = inventory(R)
    check(data, F(".93"))
    terrace()
    hexagon()
