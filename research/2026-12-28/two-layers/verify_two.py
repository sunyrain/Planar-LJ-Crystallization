"""Integer upper prices for Two-Layer Returns, using only the standard library.
Run python -I -B verify_two.py. Assertions must be enabled.
All quantities in the proof test are integers or fractions. Display only is decimal.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import isqrt, factorial

if not __debug__:
    raise RuntimeError("Use python without -O")
R, UMAX = 60, 73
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
    print("angles and signed pressure passed")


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


# An angular estimate from the two meeting rays.
@lru_cache(None)
def straight(n):
    assert 1 <= n <= 32
    a = F(".98")*sum(1-F(188+101*abs(2*i-n+1),4000)**2/2 for i in range(n))
    assert a >= F(".85")*n
    return a


@lru_cache(None)
def spoke(n):
    """First incremental angle of G 625, in hundredths of a degree."""
    H = F(".947")
    X, Y = 1-3*H/4, H/2
    length2 = X*X + 3*Y*Y/4
    U = F("1.0004")*length2 + F(".04")/3*sum(
        abs(t*t-length2) for t in (2*X, X+3*Y/2, -X+3*Y/2))
    A = straight(n)/n
    B = F(".929")*H*F(".8660254")
    assert F(".8660254")**2 < F(3,4) and B < A
    def good(i):
        c = trig(i*F("3.14159")/18000)[1]
        y = max(B,c*A)
        return U < A*A + y*y - 2*c*A*y
    lo, hi = 3000, 3797
    while hi-lo>1:
        i = (hi+lo)//2
        if good(i):
            hi = i
        else:
            lo = i
    assert good(hi)
    return hi


@lru_cache(None)
def meet(a, k, cx, cy):
    """Lower length from the rays, paying only for the right return."""
    m = a+k+cy
    u = m-cx
    if a==0 or k<=-a or u<=0 or max(m,a)>32:
        return 0
    f, h = straight(m), straight(a)
    L = F("1.02")
    value = max(0, f-L*a, h-L*m)**2
    x = F(min(u,a), max(u,a))
    for j, gap in ((975,2444),(940,2388),(890,2262),(820,1990)):
        if x >= F(j,1000)**4:
            gap += 2*3797-spoke(a)-spoke(u)
            s = cx*L**2*u*(F(".094")+F(".02525")*m)/(f*straight(u))
            assert f > cx*L and s <= F(".18")
            loss = F("1.01")*s
            assert loss-loss**3/6 >= s
            rad = gap*F("3.14159")/18000-loss
            assert 0<rad<1
            value += f*h*(rad**2-rad**4/12)
            break
    return isqrt((value*T*T)//1)-102*T*cy//100


modest = {}

@lru_cache(None)
def price(a, k, w, v, cx, cy):
    """An occupied blocked end, units N^{-1} of doubled energy."""
    q = norm2(a, k)
    if q<=1 or q>R*R:
        return 0
    L = (34*roots[norm2(a, k+cy-cx)]-102*T*(cx+cy))//100
    if k<=-a or a==0:
        L = max(L, (75*roots[q]-408*T)//100)
    L = max(L, path(a,k,w,v), meet(a,k,cx,cy))
    if L<=122*T//100:
        key=(a,k,w,v)
        modest[key] = min(modest.get(key,2*T),L)
        L=122*T//100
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


@lru_cache(None)
def credit(a,d):
    if a>3:
        return 0
    return sum((3134*(N//1000)*max(0, (d-k)*(1 if k>=0 else -1)))//q**3
               for k in range(-2*R,R+1) if 1<(q:=norm2(a,k))<=R*R)




def tail(r,p):
    return F(22,7)/F(".866")*F(r+1,r)**p/((p-2)*(r-1)**(p-2))


def variance():
    """Rebuild the crossing bound in G 526--528,611 with a new length ratio."""
    A, M, E = F(".919"), F(".007"), 10**8
    def slope(y):
        return 4*F("1.061")*(1/(A*y**3)+1/(A**2*y*y)+1/(A**3*y))
    h = 4*F(".0243")*F(".00406")
    h2 = 2*F(".00406")**2
    coef = F("5.87")*F(2,3)+F(".060")
    cm = F("5.87")*F(3,4)+F(".060")
    nb = nc = vb = vm = 0
    for k in range(2*R+1):
        for j in range(-2*R if k else 1,2*R+1):
            q = norm2(j,k)
            if not 1<q<=R*R:
                continue
            turns = []
            for d in (k,abs(j),abs(j+k)):
                if d<2:
                    continue
                w = min(E,isqrt(3*d*d*E*E//(4*q))+1+14*E//1000)
                for i in range(1,d):
                    turns.append((F(i,d),up(w*(1000*i+7),1000*d),
                                  up(w*(1000*(d-i)+7),1000*d)))
            nb += 1
            nc += len(turns)
            area = prefix = 0
            for _,left,right in sorted(turns):
                area += (2*prefix+left)*right
                prefix += left
            z = F(area,E**2)
            if q<144:
                assert q*(1-F(5,3)*F(".0404")-F(".0092")*z)>F("1.59")**2
            r0 = max(0,F(".75")-F("4.08")*T/roots[q])
            y = max((r0/(1+M))**2,A-F(".0092")*z)
            v = F(-((-2*z*slope(y)*10**12)//q**3),10**12)
            vb += v*coef
            vm += v*cm*h*(abs(j)+int(j==0 or j==-k))
    y = ((F(".75")-F("4.08")/R)/(1+M))**2
    m = 4*F("5.94")*F(".32")*F("4.85")*slope(y)
    vb += m*tail(R,4)
    vm += m*h2*(F("1.155")*tail(R,3)+tail(R,4))
    print("variance",nb,nc,"millionths",-(-vb*10**6//1),-(-vm*10**6//1))
    assert (nb,nc)==(6525,556464)
    assert vb<F("25.789") and vm<F(".057")


def outer():
    x = y = 0
    D = N*10**6
    assert 3*278**2>4*240**2
    for a in range(278):
        for k in range(1 if not a else -277,278):
            q = norm2(a,k)
            if not R*R<q<=240**2:
                continue
            slope = 75 if not a or k<=-a else 34
            low = (slope*isqrt(q*T*T)-408*T)//100
            cost = up(4244*D*T**6,1000*low**6)
            x += cost*(1+a*int(k>=0))
            y += cost*(1+a*int(k<0))
    assert F(".34")-F("4.08")/240>=F(".323")
    far = F("1.19")*F("4.244")*F(".323")**-6*tail(240,5)
    print("blocked tail",-(-N*(F(x,D)+far)//1),
          -(-N*(F(y,D)+far)//1))
    assert F(x,D)+far<F(".0086") and F(y,D)+far<F(".0162")


def tile(a,u,z,i,j):
    """An entry for left shift i, final leg length j."""
    k = u-z
    if k<=-a or (u<1 if k>=0 else z<1) or norm2(a,k)>R*R:
        return 0
    if j and z<=j:
        return 0
    w = max(0,u,k)
    if not 0<=w-j-k<a:
        return 0
    return price(a,k,w,j,i,max(j,i-k-a))


def inventory(a):
    """Prefix table from the last two rows and columns."""
    keys = [(z,h) for h in range(3)
            for z in range(h+int(h>0),a+h+1)]
    acc = dict.fromkeys(keys,0)
    old = acc.copy()
    data = {}
    for u in range(min(0,2-a),UMAX+1):
        rows = []
        for i in range(3):
            cur = {}
            prefix = 0
            prev = 0
            for z in range(1-R,a+3):
                A = tile(a,u,z,i,0)
                B = tile(a,u,z,i,1)
                C = tile(a,u,z,i,2)
                if z>=0:
                    cur[z,0] = prefix+A
                    cur[z,1] = prefix+B
                    cur[z,2] = prefix+prev+C
                prefix += A
                prev = B-A
            rows.append(cur)
        for z,h in keys:
            if u>=0 and (not u or z-h<a):
                data[u,z,h] = (acc[z,h]+old[z,h]+rows[2][z,h]
                               -credit(a,u-z))
            old[z,h] = rows[1][z,h]-rows[0][z,h]
            acc[z,h] += rows[0][z,h]
    return data


def direct(a,U,Z,H,profile=None):
    total = -credit(a,U-Z)
    for k in range(1-a,R+1):
        if not 1<norm2(a,k)<=R*R:
            continue
        lo = 1 if k>=0 else k+1
        if profile is not None and k<0:
            lo = 1+max(profile)-max(b+min(i,-k) for i,b in enumerate(profile))
        for u in range(lo,1+min(U,Z+k)):
            z = u-k
            xi, v = max(0,2+u-U), max(0,H+z-Z)
            total += price(a,k,max(u,k,0),v,xi,max(v,xi-k-a))
    return total


@lru_cache(None)
def extra(a,U,Z,H):
    """Actual obstructed g-rows in the four-column part."""
    cost = 0
    for v0 in range(1,H+1):
        z = Z-H+v0
        for j in range(max(0,z-U-a),R+1):
            k = -a-j
            if not 1<norm2(a,k)<=R*R:
                continue
            w, v = max(0,z+k), max(v0,j)
            cost += price(a,k,w,v,2,2)
            if j==0:
                cost -= price(a,k,0,0,2,2)
    return cost


def axes():
    def p(a,k,w=0,v=0):
        return price(a,k,w,v,2,2)
    x = sum(p(0,k,k) for k in range(2,R+1))
    y = sum(p(a,-a) for a in range(2,R+1))
    s0 = sum(a*p(a,-a) for a in range(2,R+1))
    s1 = sum(a*max(p(a,-a,0,1),p(a,-a,1,2),p(a,-a,0,2))
             for a in range(5,R+1))
    s2 = sum(a*max(p(a,-a-j,0,j),p(a,-a-j,0,2) if j==1 else 0)
             for a in range(5,R+1) for j in range(1,R+1))
    print("axes and outside columns",x,y,s0,s1,s2)
    assert max(x,y)<204*N//10000 and s0+s1+s2<58*N//1000


def long_table():
    # T[u][g] is the cost retained on the first four increments.
    block4 = [[0]*5 for u in range(UMAX+1)]
    total = x = y = 0
    for a in range(5,70):
        tab = inventory(a)
        total += len(tab)
        beta = max([0]+[up(s,z) for (u,z,h),s in tab.items() if not u and z])
        beta += up(4*N,5*a**4)
        y += a*beta
        w = [0]*(a+1)
        m = [[0]*5 for _ in block4]
        for (u,z,h),s in tab.items():
            j = a-z+h
            v = s-beta*z
            if u:
                assert 1<=j<=a
                w[j] = max(w[j],up(v,u))
            else:
                assert v<=0
            if j<=4:
                m[u][j] = max(m[u][j],v)
        for j in range(a-1,0,-1):
            w[j] = max(w[j],w[j+1])
        x += sum(w[5:])
        for u in range(UMAX+1):
            for g in range(5):
                block4[u][g] += max([u*w[5]]+m[u][g:])
        if a in (5,10,20,32,42,60,69):
            print("through",a,x,y)
    print("large records",total)
    assert x<27*N//1000 and y<93*N//1000
    return block4


def ok(e):
    h = 0
    for i,d in enumerate(e):
        if i and e[i-1]<-1 and d>0:
            return False
        h = max(0,h-d-1)
        if h>2:
            return False
    return True


def state(e):
    b = [0]
    z = h = 0
    for d in e:
        b.append(b[-1]+d)
        z = max(0,z-d)
        h = max(0,h-1-d)
    return z+b[-1],z,h,b


def saving(e):
    if e[1]!=-3 or e[0]<2:
        return 0
    gains = (0,0,116,216,305,315) if e[2]==-1 else (0,0,79,83,114,115)
    return gains[min(e[0],5)]*(N//100)


def short_table(block4):
    data = {a:inventory(a) for a in range(1,5)}
    @lru_cache(None)
    def head(e):
        a = len(e)
        u,z,h,b = state(e)
        if 6 in e:
            return max(data[a][t,z,h]+extra(a,t,z,h) for t in range(u,UMAX+1))
        assert data[a][u,z,h]==direct(a,u,z,h)
        return direct(a,u,z,h,b)+extra(a,u,z,h)
    edges = []
    V = {}
    for e in product(range(-3,7),repeat=4):
        if not ok(e):
            continue
        u,z,h,_ = state(e)
        g = 4-z+h
        assert 0<=g<=4
        amount = block4[u][g]
        if 6 in e:
            amount = max(block4[t][g]-(t-u)*(65*N//1000) for t in range(u,UMAX+1))
        amount += sum(head(e[:a]) for a in range(1,5))-saving(e)
        d = e[0]
        charge = 260*max(d,0)+380*max(-d,0)+1932*max(-1-d,0)
        edges.append((e[:-1],e[1:],amount-charge*(N//1000)))
        V[e[:-1]] = V[e[1:]] = 0
    for t in range(1,21):
        W = dict(V)
        for i,j,b in edges:
            W[j] = max(W[j],V[i]+b)
        if W==V:
            break
        V = W
    assert all(b<=V[j]-V[i] for i,j,b in edges)
    print("nodes, edges, passes, max potential",len(V),len(edges),t,max(V.values()))
    assert (len(V),len(edges),t)==(718,6085,7)
    return V


def scale_low(z):
    return (z*T)//1


def scale_high(z):
    return -((-z*T)//1)


def component(d, sign):
    return d + sign*abs(d)/50


@lru_cache(None)
def run(ar,br):
    """Sum enclosed horizontal losses and vertical travels for 1 to 5 steps."""
    h = F(3,80)
    low = [ar*h,br*h]
    high = [(ar+1)*h,(br+1)*h]
    for i in range(3,6):
        rad = F(".094")+F(".0505")*(i+2)
        low.append(max([-rad]+[low[j]-F(".094")-F(".0505")*(i-j-1)
                               for j in (0,1)]))
        high.append(min([rad]+[high[j]+F(".094")+F(".0505")*(i-j-1)
                               for j in (0,1)]))
    seq = [(0,0,0,0)]
    for l,u in zip(low,high):
        assert F("-.45")<=l<=u<=F(".45")
        s = trig(l,1)[0] if l>=0 else -trig(-l,1)[1]
        t = trig(u,1)[1] if u>=0 else -trig(-u,1)[0]
        a,b,c,d = seq[-1]
        seq.append((a+scale_low(component(s,-1)),
                    b+scale_high(component(t,1)),
                    c+scale_low(F(".98")*trig(max(-l,u))[0]),
                    d+scale_high(F("1.02")*trig(max(F(0),l,-u))[1])))
    add = [None]
    for j in range(2):
        p = F(".523598")+low[j]-F(".096")
        r = pi6+high[j]+F(".096")
        assert 0<p<r<1
        add.append((scale_low(F(".98")*trig(r)[0]),
                    scale_low(F(".98")*trig(p,1)[0]),
                    scale_high(F("1.02")*trig(r,1)[1])))
    return seq,add


def correction(a,k,L):
    q = norm2(a,k)
    if L*L>=q*T*T:
        return 0
    v = L**6
    return (up(4244*(N//1000)*T**6,v)-4244*(N//1000)//q**3
            +up(2250*(N//1000),q**6)-2250*(N//1000)*T**12//(v*v))


def savings_test():
    # Prices here all include the unmodified path lower bound.
    floor, err = 122*T//100, 24*T//1000
    assert F(".094")+4*F(".0505")<=F(".30")
    assert F(4,1)*F(3,80)>F(".144")
    assert F(".04")*trig(pi6+F(".096"),1)[1]<F(".024")
    cost = {}
    for a,i,j in product((2,3),range(1,6),(1,2)):
        k = i-j-(a-1)
        q = norm2(a,k)
        L = max(floor,path(a,k,i,j))
        P = correction(a,k,L)
        for u in (0,1,2):
            if k==-a:
                u0,j0 = 2,2
            else:
                u0,j0 = u,j
            # The stronger geometric bounds cannot lower these initial prices.
            assert (34*roots[norm2(a,k+j0-u0)]-102*T*(u0+j0))//100<=L
            assert meet(a,k,u0,j0)<=L and (75*roots[q]-408*T)//100<=L
        cost[a,i,j] = P,L
    boxes = [run(i,j) for i,j in product(range(-8,8),repeat=2) if abs(i-j)<=4]
    values = [[50*N]*6 for _ in range(2)]
    def diff(Q,i,j):
        # Lower bound on the signed difference of prefix losses.
        slot = int(i<j)
        return Q[i][slot]-Q[j][slot]


    for (X,_),(Y,slant) in product(boxes,repeat=2):
        G = {}
        for r,s in product((1,2),repeat=2):
            vertical = err+max(X[r][3]-Y[s][2],Y[s][3]-X[r][2])
            gap = 159*T//100-X[r][1]-Y[s][1]
            assert gap>0
            G[r,s] = max(gap,isqrt(max(0,floor**2-vertical**2)))
        first = second = 0
        for i in range(1,6):
            for j in (1,2):
                gap = max([159*T//100-X[i][1]-Y[j][1]]+
                          [z+diff(X,r,i)+diff(Y,s,j) for (r,s),z in G.items()])
                l = -err+X[i][2]-Y[j][3]
                u = err+X[i][3]-Y[j][2]
                for a in (2,3):
                    if a==3:
                        gap += slant[j][0]
                        l -= slant[j][2]
                        u -= slant[j][1]
                    dl = isqrt(max(0,gap)**2+max(0,l,-u)**2)
                    P,L = cost[a,i,j]
                    gain = max(0,P-correction(a,i-j-(a-1),max(L,dl)))
                    if a==2 or j==1:
                        first += gain
                    second += gain
            for r,v in enumerate((first,second)):
                values[r][i] = min(values[r][i],v)
    print("gap boxes",len(boxes)**2)
    for r,tab in enumerate(values):
        print("extra depth",r+1,"minimum savings",tab[2:])
        for i in range(2,6):
            assert tab[i]>=saving((i,-3,-r,0))


def main():
    print("length and price scales",T,N)
    scalars()
    variance()
    outer()
    axes()
    savings_test()
    short_table(long_table())
    print("exceptional (a,k,w,v) and least automatic bounds",sorted(modest.items()))
    assert set(modest)=={(2,-1,2,2),(2,0,3,2),(3,-1,3,2)}
    # Accounts in ten-thousandths of doubled energy.
    assert 70000-23928-12624-25789==7659
    assert 9960-1270-3480-160-570==4480
    assert min(4480-200-950-3330,4480-200+930-5210)==0
    assert 3330-2600-270-204-86==170
    assert 5210-3800-930-204-162==114
    assert 19920-19320-580==20
    assert 170+114+420>2*210*5//3
    print("passed")


if __name__=="__main__":
    main()
