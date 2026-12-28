"""Integer upper prices for One-Layer Returns, using only the standard library.
Run python -I -B verify_columns.py. Assertions must be enabled.
All quantities in the proof test are integers or fractions. Display only is decimal.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import isqrt, factorial

if not __debug__:
    raise RuntimeError("Use python without -O")
R, UMAX = 60, 71
T, N = 10**10, 10**14  # length and price scales
roots = [isqrt(n*T*T) for n in range(6000)]
pi6 = F("0.523599")  # above pi/6


def up(x, y):
    return -(-x // y)


def trig(x, j=0):
    """Lower and upper cosine (j=0) or sine (j=1), 0<=x<=pi."""
    assert 0 <= x <= F("3.141593")
    s = sum((-1)**i * x**(2*i+j) / factorial(2*i+j) for i in range(14))
    return s, s + x**(28+j) / factorial(28+j)


def scalars():
    # Error of one logarithmic angle linearization.
    a, b = F(49, 50), F(51, 50)
    C, L = F("1.155"), F(".040006")
    assert C*C > F(4, 3) and sum(L**i/factorial(i) for i in range(6)) > b/a
    y = (b/a)**2
    assert y < F("1.68")**2 * (1-y/4)**3
    assert (a*a+b*b)/(2*a*b)-1 < F(".000801")
    assert F(".000801")/F(".83") < F(".00136")
    assert F(".84")*L*L < F(".00136")
    d, eps = F(".0505"), F(".00136")
    assert C*L < F(".047")
    assert C*L + 3*eps < d and 2*C*L + 4*eps < 2*d
    assert 2*C*L + 2*eps < 2*d
    # Single angles, four-edge chord, and two-edge chords.
    tmin, tmax = F("1.047197")-F(".048"), 2*pi6+F(".0475")
    assert trig(tmin)[0] > 1-a*a/(2*b*b)
    assert trig(tmax)[1] < 1-b*b/(2*a*a)
    assert trig(tmin, 1)[0] > F(".83")
    assert trig(tmin)[1] < F(".65")*trig(tmin, 1)[0]
    assert trig(tmax)[0] > F(".51")*trig(tmax, 1)[1]
    assert trig(F(".288"))[0] > F(".958")
    assert trig(F(".427"), 1)[0] > F(".414")
    assert F(".98")*(F(".958")+F(".414")) > F("1.34")
    assert F("1.34")*F(".51") > b*F(".65")
    assert F(".51")*F(".958") > F(".288")
    assert 2*a*(trig(pi6+F(".095"))[0]-trig(F(".19025"), 1)[1]) > F("1.226")
    assert 2*a*trig(pi6+F(".096"))[0] > F("1.59")
    assert 2*a*trig(F(".072"))[0] > F("1.954")
    # Signed flux term, upper bound on tail, and net resources.
    signed = 2*F(".02")*F(".247")*(F("1.5")+2*F(".062"))
    def phi(z, n):
        return 2*z/n**6-z*z/n**12
    assert signed+sum(n*phi(F("1.060911"), n) for n in range(2, 61)) > F(".093")
    assert (signed+sum(n*phi(F("1.060912"), n) for n in range(2, 61))
            + F("2.122")/(4*60**4)) < F(".095")
    tail = F("1.19")*F("4.244")*F(".306")**-6 * F(22, 7)*F(61, 60)**5
    assert tail/(F(".866")*3*59**3) < F(".0395")
    print("scalar angle, pressure and tail tests passed")


@lru_cache(None)
def angular(j):
    rad = F(188+101*j, 4000)  # .047 + .0505*j/2
    if rad >= F("3.14159"):
        return None
    l, u = trig(rad)
    z = trig(rad, 1)[1]
    return int(l*T//1), int(-(-u*T//1)), int(-(-z*T//1))


# A unit direction, specified in the (e,f) basis.
VEC = {1: (0, 1), 0: (1, 0), -1: (1, -1), -2: (0, -1)}


def norm2(a, k):
    return a*a + a*k + k*k


def divlower(v, q):
    return v // (2*(roots[q]+int(v >= 0)))


@lru_cache(32000)
def projected(a, k, direction):
    """Prefix sums of the projected length times 100*T, on both parities."""
    q = norm2(a, k)
    x, y = VEC[direction]
    h, j = (2*a+k)*x+(2*k+a)*y, abs(a*y-k*x)
    assert h*h + 3*j*j == 4*q
    cos_lo = divlower(h*T*T, q)
    out = []
    for parity in (0, 1):
        prefix = [0]
        for m in range(parity, 280, 2):
            ang = angular(m)
            v = -T
            if ang is not None and cos_lo + ang[0] > 0:
                c, s = ang[h < 0], ang[2]
                v = max(-T, divlower(h*c*T-(roots[3]+1)*j*s, q))
            prefix.append(prefix[-1]+100*v-2*abs(v))
        out.append(prefix)
    return out


def block(a, k, d, first, n):
    """Distances |first+2*i|, 0<=i<n, from a chosen doubled clock."""
    P = projected(a, k, d)[first % 2]
    j = min(n, max(0, (1-first)//2))
    left = ((-first)//2+1) if j else 0
    right = (first+2*j)//2 if j<n else 0
    return P[left]-P[left-j]+P[right+n-j]-P[right]


@lru_cache(None)
def path(a, k, w, v):
    t = w-v-k
    q = norm2(a, k)
    runs, end = [], -4
    for d, n in zip((1, 0, -1, -2), (w, a-t, t, v)):
        assert n>=0
        if n:
            runs.append((d, n, end+4))
            end += 2*n+2
    assert all(d==e+1 for (d, _, _), (e, _, _) in zip(runs, runs[1:]))
    assert 0 <= end < 280
    if a>42 or abs(k)>42:
        return 0
    refs = {end, end//2} | {s for _, _, s in runs}
    u = max(sum(block(a,k,d,s-r,n) for d,n,s in runs) for r in refs)//100
    if a+w+v == 2:
        u = max(u, {3: 1590, 4: 1954}[q]*T//1000)
    if (w, a-t, t, v)==(1, 1, 1, 1):
        u = max(u, 1226*T//1000)
    return u

@lru_cache(None)
def price(a, k, w, v, cx, cy):
    """An occupied blocked end, units N^{-1} of doubled energy."""
    q = norm2(a, k)
    if q<=1 or q>R*R:
        return 0
    L = (34*roots[norm2(a, k+cy-cx)]-102*T*(cx+cy))//100
    if k<=-a or a==0:
        L = max(L, (75*roots[q]-204*T)//100)
    L = max(L, path(a,k,w,v))
    assert L>122*T//100, (a, k, w, v, cx, cy, L)
    base = 866
    if q==3 and (a,k)!=(1,-2):
        base = 352
    if (a,k)==(2,0):
        base = 0
    if a==0 or k==-a:
        base = 557
    n = N//1000
    out = up(base*n, q**3)
    if L*L<q*T*T:
        v6 = L**6
        out += up(4244*n*T**6, v6) - 4244*n//q**3
        out += up(2250*n, q**6) - 2250*n*T**12//(v6*v6)
    return out


def axial():
    # Relative to x, y and S respectively.
    x = sum(price(0,k,k,0,1,1) for k in range(2,R+1))
    y = sum(price(a,-a,0,0,1,1) for a in range(2,R+1))
    g = sum(a*price(a,-a,0,0,1,1) for a in range(2,R+1))
    h = sum(a*price(a,-a,0,1,1,1) for a in range(2,R+1))
    m = sum(a*price(a,-a-j,0,j,1,1) for a in range(1,R+1)
            for j in range(1,R+1) if norm2(a,-a-j)<=R*R)
    print("axes and middle", x, y, g, h, m)
    assert max(x,y)<204*N//10000 and g+h+m<494*N//1000


def credit(a, d):
    if a>3:
        return 0
    return sum((3134*(N//1000)*max(0, (d-k)*(1 if k>=0 else -1)))//q**3
               for k in range(-2*R,R+1) if 1<(q:=norm2(a,k))<=R*R)


def tile(a, u, z, top, v):
    k = u-z
    if k<=-a or (u<1 if k>=0 else z<1):
        return 0
    w = max(u, k, 0)
    if not 0<=w-v-k<a:
        return 0
    return price(a,k,w,v,top,v)


def inventory(a):
    """F(U,Z,H) with cx=1 on the final row and v=H on the final column."""
    vals = {}
    col0, col1 = {}, {}
    # No positive price outside 2-a<=u<=70 and 1-R<=z<=a+1.
    for u in range(min(0,2-a), UMAX+1):
        left = 0
        for z in range(1-R,a+2):
            v1 = int(z>=2)
            base0 = tile(a,u,z,0,0)
            base1 = tile(a,u,z,0,v1) if v1 else base0
            last0 = tile(a,u,z,1,0)
            last1 = tile(a,u,z,1,v1) if v1 else last0
            col0.setdefault(z, 0)
            col1.setdefault(z, 0)
            if u>=0 and z>=0:
                common = left-credit(a,u-z)
                if z<a or (z==a and u==0):
                    vals[u,z,0] = common+col0[z]+last0
                if z>=2 and (z<a+1 or u==0):
                    vals[u,z,1] = common+col1[z]+last1
            left += col0[z]+last0
            col0[z] += base0
            col1[z] += base1
    return vals


def direct(a, U, Z, H, profile=None):
    ans = -credit(a,U-Z)
    for k in range(1-a, R+1):
        if not 1<norm2(a,k)<=R*R:
            continue
        lo = 1 if k>=0 else k+1
        if profile is not None and k<0:
            lo = 1+max(profile)-max(b+min(i,-k) for i,b in enumerate(profile))
        for u in range(lo,1+min(U,Z+k)):
            v = H if u-k==Z else 0
            ans += price(a,k,max(u,k,0),v,int(u==U),v)
    return ans


def local(tables):
    # The marker 4 represents any increment >=4. No site is identified modulo P.
    count = 0
    slack = []
    for seq in product(range(-2,5), repeat=3):
        h, z, cost = 0, 0, 0
        b = [0]
        for a, d in enumerate(seq,1):
            if a>=2 and seq[a-2]==-2 and d>0:
                break
            h = max(h-d-1,0)
            if h>1:
                break
            z = max(z-d,0)
            b.append(b[-1]+d)
            u = z+b[-1]
            if 4 in seq[:a]:
                cost += max(tables[a][j,z,h] for j in range(u,UMAX+1))
            else:
                assert tables[a][u,z,h] == direct(a,u,z,h)
                cost += direct(a,u,z,h,b)
        else:
            count += 1
            bound = 86*max(seq[0],0)
            bound += {-1:289, -2:2037}.get(seq[1],0)
            bound += {-1:39, -2:119}.get(seq[2],0)
            delta = bound*(N//1000)-cost
            if bound:
                slack.append((delta,seq,cost))
            assert delta>=0, (seq,cost,bound)
    print("short words", count, "minimum paid slack", min(slack))
    assert count==277


def large_columns():
    plus = minus = cases = 0
    for a in range(4,70):
        t = inventory(a)
        cases += len(t)
        assert t[0,0,0] == 0
        # beta in price units, on the integer grid.
        beta = max([0]+[up(s,z) for (u,z,h),s in t.items() if not u and z])
        beta += up(4*N,5*a**4)
        steps = [0]*(a+1)
        for (u,z,h),s in t.items():
            if u:
                j = a-z+h
                assert 1<=j<=a
                steps[j] = max(steps[j], up(s-z*beta,u))
        for j in range(a-1,0,-1):
            steps[j] = max(steps[j],steps[j+1])
        for (u,z,h),s in t.items():
            assert s<=beta*z+u*steps[a-z+h]
        plus += sum(steps)
        minus += a*beta
        if a in (4,10,20,30,42,60,69):
            print("through",a,plus,minus)
    print("long records",cases)
    assert plus<179*N//1000 and minus<120*N//1000


def main():
    scalars()
    print("price scale", N, "length scale", T)
    axial()
    tables = {a:inventory(a) for a in range(1,4)}
    local(tables)
    large_columns()
    print("path bounds", path.cache_info().currsize)
    print("all checks passed")


if __name__=="__main__":
    main()
