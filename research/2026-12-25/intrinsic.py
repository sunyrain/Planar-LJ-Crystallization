"""Exact scalar bounds for Part XIII. Run with assertions enabled.

Reuse the oriented lattice enumeration and tail bound of metric.py.
No floating point is used. The analytic and geometric steps are in the paper.
"""
from fractions import Fraction as F
from math import isqrt

from metric import directions, tail, mu, pi

if not __debug__:
    raise RuntimeError("This certificate requires Python assertions.")

L, U = F("1.06091"), F("1.061")
eps = F(".0335")
a, y0, jump = F(".953"), F(".416"), F("5.72")
tmax = F(".016")


def korn():
    # t in [2*pi/3,pi], u=1-t/pi, v=u^2 <= 1/9.
    p, h = F(".257"), F("1.154")
    assert h*h < F(4, 3)
    assert pi**2 < 10 and 8/pi**3 > p  # pi here is the majorant 22/7
    assert 6-F(5, 2)-15*F(1, 9) == F(11, 6)
    assert p*p+h*p > F(1, 3) and (2*p+h)*p*F(11, 6) > F(3, 4)
    assert F("6.83")**2-8*F("6.83")+8 > 0
    assert F("2.614")**2 > F("6.83")
    # The two endpoints of the nearest neighbour remainder.
    s, t = F("1.006")**2, F("1.15")**2
    assert t**3 < F("2.8")*L
    def pot(z):
        return L*L/z**6-2*L/z**3
    deriv = 6*L*(1-L/s**3)/s**4
    assert 8*(pot(t)-pot(s)-deriv*(t-s))/(t-s)**2 > F("27.9")
    m = F(".826")
    assert 1-F(".006")**2/2-F("1.155")*F(".15") > m
    assert 4*U*(m**-6-1+6*(m-1))/(1-m)**2 < 155
    root = F("2.614")
    short = F("27.9")*(1-F(".078")*root)**2-F(".78")*F("6.83")
    loss = 155*F(".188")/3*(1+F(".006")*root)**2
    assert short-loss > 2
    print("trace symbol, 15 percent bond estimate PASS")


def geometry():
    lo, hi = F(".99"), F("1.01")
    assert (hi**2-1)*F(5, 3) == eps
    assert hi**2 < 2*F(".855")**2
    # Dyadic descent from two interior points.
    M, m = F("1.0167"), F(".9831")
    assert M*M >= 1+eps and m*m <= 1-eps
    assert 9*(1-eps) > 5*(1+eps)
    C, J = F(".07353"), F(".1533")
    assert 2*(C*(1-eps))**2 >= (3*eps)**2
    assert (M-m)**2+4*M*M*C*C < J*J
    assert (1-F("3.5")*eps)/M-F("1.415")*J > F(".65")
    assert a*(1+mu)**2 < 1-eps and y0*(1+mu)**2 < F(".65")**2
    assert 2*tmax >= max(F("1.006")**2-lo**2, hi**2-1)
    # Taylor estimates and directional jumps.
    assert 24*L/hi**10*(7*L/hi**6-4) > 69
    assert 96*U/a**5 < 130
    assert (F("2.31")+2*mu*F("1.64"))**2 < jump*a
    assert (4*mu)**2*F(4, 3) < F(".033")**2
    # Trace argument without a common choice of rotation.
    C, K = F("1.51"), F("1.84")
    co = (2*hi**2-lo**2)/(2*lo**2)
    fac = hi**2/(2*lo**2)
    assert 1+2*fac**2 < C*C*lo**4*(1-co**2)
    assert 1/lo**2+hi**2*C*C < K*K
    assert 2/(1+lo)**2 < F(".51") and hi/2 < F(".51")
    assert 4*C*F("1.733")*tmax < F(".168")
    assert F(".25")+F(".871")*F(".168")/6 < F(".28")
    trace = F(".57")*(F(".51")*(1+4*C*C)+F(".28")*16*C*C+4*C*K)
    assert trace < F("15.1")
    print("chord geometry, local Taylor bounds and stress PASS")


def up(x, den):
    return -((-x.numerator*den)//x.denominator)


def crossings(R=42):
    # At each crossing round both weighted times upwards, using integer
    # products for all terms of the covariance upper bound.
    assert R == 42
    scale = 10**8
    acc = count = nsteps = 0
    leak = F(0)
    def slope(y):
        return 4*U*(1/(a*y**3)+1/(a*a*y*y)+1/(a**3*y))
    for j, k, s in directions(R):
        nsteps += 1
        times = []
        for d in (k, abs(j), abs(j+k)):
            if d <= 1:
                continue
            # b*d/r = sqrt(3*d^2/(4*s)).
            w = min(scale, isqrt((3*d*d*scale**2)//(4*s))+1+14*scale//1000)
            leak += 2*mu*(d-1)/(d*s**3)
            for i in range(1, d):
                left = -((-w*(1000*i+7))//(1000*d))
                right = -((-w*(1000*(d-i)+7))//(1000*d))
                times.append((F(i,d), left, right))
        count += len(times)
        total = prefix = 0
        for _, left, right in sorted(times):
            total += (2*prefix+left)*right
            prefix += left
        z = F(total, scale**2)
        y = max(y0, a-6*jump*tmax**2*z)
        acc += up(2*jump*z*slope(y)/s**3, 10**12)
    n = F("4.85")
    tailcost = jump*n*n*tail(R,4)*slope(y0)/2
    cost = F(acc,10**12)+tailcost
    mean = F(".188")/3+leak+n*tail(R,5)
    print(nsteps, "directions,", count, "crossings")
    print("variance, tail within variance, flat mean in millionths, upper",
          [up(x,10**6) for x in (cost, tailcost, mean)])
    assert mean < F(".255")**2
    assert F(".191") < F(".438")**2
    assert (F(".255")+F(".033")*F(".438"))**2 < F(".073")
    assert cost < 36
    assert 69-130*F(".073")-36-F("15.1") > 8
    print("full metric reserve > 8 in doubled units PASS")



# Angles in degrees. Alternating remainders for cosine, with standard
# strict lower and upper bounds on pi.
def coslo(t):
    x = F(t)*F("3.141593")/180
    assert 0 <= t <= 179
    term = value = F(1)
    for i in range(1,16):
        term *= -x*x/((2*i-1)*(2*i))
        value += term
    return value


def coshi(t):
    return coslo(t)+F(".0000011")  # 3.141592 < pi < 3.141593, next term < 1e-18


def contact_angles():
    x,y,s = F(".99"), F("1.01"), F("1.72")
    def co(a,b,c):
        return (a*a+b*b-c*c)/(2*a*b)
    assert co(y,y,x) < coslo(F("58.69"))
    assert co(x,x,y) > coshi(F("61.342"))
    assert co(y,y,s) < coslo(F("116.74"))
    assert 360-2*F("58.69")-F("116.74") < 126
    assert 360-4*F("58.69") < 126
    assert coslo(126) > -F(".589") and coshi(F("116.74")) < -F(".449")
    assert x*x*(1-F(".589")**2) > F(".80")**2
    assert y*y-F(".454")**2 < F(".903")**2
    assert (s*s-y*y)/(2*y) > F(".9595")
    assert (s*s-y*y+y*y)/(2*y)-F(".514") > F(".950")
    m = F("1.0043")
    assert co(m,y,s) < coslo(F("117.22"))
    assert co(m,m,s) < coslo(F("117.70"))
    assert co(m,x,y) > coshi(F("60.862"))
    assert 5*(F("63.26")-F(".96"))+12*F("4.026") < 360
    # Cumulative annular bound for the noncontacts.
    bins = [175,190,205,220,226,232,235,241,244,247,250]
    weights = [172]*10+[175,190,205,220,226,232,235,241,244,247,247]
    for i,r in enumerate(bins):
        z = F(r,100)
        k = i+10 if r<250 else 21
        c = coslo(F(360,k+1))
        assert max(a*a+b*b-2*a*b*c for a in [s,z] for b in [s,z]) < x*x
    tail = F("2.122")/(2*F(".495")**2*F("2.005")**4)
    assert sum(2*U*F(100,r)**6-L**2*F(100,r)**12 for r in weights)+tail < F("1.33")
    print("contact angles, turning and low degree deletion PASS")


def attraction(left, right, gain):
    assert min(1-(a/F(r)**6-1)**2 for a in (L,U)
               for r in (left,right)) > F(gain)


def blockers(tight):
    # u is the horizontal distance to the midpoint. A lies on the left.
    # Enclose |z-A| using both possible signs of the horizontal coordinate.
    if tight:
        s, a, b, h, offset, xl, xr, yl, yr = map(F,
            ("1.732",".4979",".5021",".878","0",".991","1.038",".84",".89"))
    else:
        s, a, b, h, offset, xl, xr, yl, yr = map(F,
            ("1.72",".495",".505",".87",".019",".959","1.10",".8",".903"))
    assert offset+F(".9") < F(".92") and h-F(".9") > -1
    count = 0
    for i in range(920):
        u,v = F(i,1000), F(i+1,1000)
        w = max(0,u-offset)
        if w>F(".9"):
            continue
        lo = s*s-max(abs(b-u),abs(v-a))**2
        hi = F(".9")**2-w*w
        assert lo > 1
        Y = h+F(isqrt(int(hi*10**12))+1,10**6)
        y = F(isqrt(int(lo*10**12)),10**6)
        if y>Y:
            continue
        count+=1
        assert xl>v and y>yr
        assert (xl-v)**2+(y-yr)**2 > F("1.01")**2
        assert (xr+v)**2+(Y-yl)**2 < s*s
    print("empty insertion disk PASS",tight,count,"surviving intervals")


def inserts():
    assert 1-F(".9")**2/(2*F(".99")**2)>coshi(F("54.5"))
    # cosines of the angles at B and C for the proposed point.
    def check_dir(z,h,lo,hi):
        cos2 = z*z/(z*z+h*h)
        assert coshi(hi)**2 < cos2 < coslo(lo)**2
    for z in (F(".476"),F(".496")):
        check_dir(z,F(".87"),60,62)
        assert F(".991")**2<z*z+F(".87")**2<F("1.002")**2
    check_dir(F(".514"),F(".87"),59,60)
    assert F("1.01")**2<F(".514")**2+F(".87")**2<F("1.011")**2
    assert F("1.01")*F("1.589")-F(".514") < F("1.091")
    assert F("1.091")**2+F(".07")**2<F("1.095")**2
    assert F("1.109")**2+F(".07")**2<F("1.115")**2
    assert F("1.01")*F(".589")+F(".514") < F("1.109")
    assert (F("4.026")*pi/360)<F(".036")
    assert 2*(F(".514")*(1-F(".036")**2/2)-F(".87")*F(".036")) > F(".964")
    assert 2*(F(".514")+F(".87")*F(".036")) < F("1.092")
    for angle,dist in [(126,"1.81"),(122,"1.78"),(128,"1.83")]:
        assert 2*F("1.011")**2*(1-coslo(angle)) < F(dist)**2
    for v in [(".991","1.002",".985"),("1.01","1.011",".999"),
              (".950","1.095",".803"),(".96","1.115",".79"),
              (".964","1.092",".859"),("1.2","1.81",".059"),
              ("1.2","1.78",".065"),("1.2","2.022",".030"),
              ("1.2","1.83",".055")]:
        attraction(*v)
    assert 2*F("2.996")+F(".859")>F("6.81")
    assert sum(map(F,(".985",".999",".803",".059",".065",".030",".055")))>=F("2.996")
    blockers(False)
    # Isolated apex under the tighter assumptions.
    l,h,d = F(".9959"),F("1.0041"),F("1.732")
    assert 1-l*l/(2*h*h)<coslo(F("59.46"))
    assert 1-h*h/(2*l*l)>coshi(F("60.55"))
    assert 360-4*F("59.46")<F("122.17")
    assert coslo(F("122.17"))>-F(".533")
    assert h*F("1.033")<F("1.038") and (d*d-h*h)/(2*h)>F(".991")
    assert l*l*(1-F(".533")**2)>F(".84")**2
    assert h*h-(F(".991")-h/2)**2<F(".89")**2
    assert F("1.038")**2+F(".038")**2<F("1.04")**2
    for z in (l/2,h/2):
        check_dir(z,F(".878"),60,61)
        assert F("1.008")**2<z*z+F(".878")**2<F("1.012")**2
    assert 2*l**2*(1-coshi(55))>F(".91")**2
    assert 2*F("1.012")**2*(1-coslo(91))<F("1.45")**2
    assert 2*F("1.012")**2*(1-coslo(123))<F("1.78")**2
    assert (h*h+F("1.04")**2-F("1.008")**2)/(2*h*F("1.04"))<coslo(58)
    assert (l*l+F(".991")**2-F("1.012")**2)/(2*l*F(".991"))>coshi(63)
    assert 2*F("1.04")**2*(1-coslo(124))<F("1.84")**2
    for v in [("1.008","1.012",".999"),(".991","1.04",".973"),
              (".91","1.45",".215"),("1.2","1.84",".053"),
              ("1.2","2.045",".028")]:
        attraction(*v)
    assert 2*F(".999")+F(".973")+F(".215")+2*F(".065")+F(".053")+2*F(".028")>F("3.41")
    blockers(True)
    print("single and double insertions, apex PASS")


def three_contacts():
    # Coordinates in 1/10000 units. The middle neighbour is horizontal.
    low, high, gap, R = 9959, 10041, 17320, 26300
    p, q = 4897, 5103
    assert 2*p*low <= 2*low**2-high**2
    assert 2*q*high >= 2*high**2-low**2
    assert 8552**2+q*q <= low**2 and 8767**2+p*p >= high**2
    l, h = F(low,10000), F(high,10000)
    force = 12*L/h**7*(L/h**6-1)*(1+F(2*p,high))
    assert force > F(".859")
    # Disks for the part beyond R. The positive part of x/r^10
    # (positive part on the numerator) is subharmonic.
    rho, c = F(".4979"), F(".94")
    r = F(R,10000)-rho
    assert rho**2/8*(48-80*c/r**2) > c
    far = 2*F("12.74")/(F("3.14159")*rho**2)*(1/(5*r**5)-c/(7*r**7))
    assert far < F(".127")
    # Output rectangles are in the positive quadrant. The first type
    # and its reflection together count only once.
    boxes = [(19600,20300,0,1300), (14500,15400,8100,9100),
             (0,600,17000,19000), (600,10410,17250,18900),
             (0,5200,24500,26300), (19700,24800,9000,17350)]
    for i,(x,X,y,Y) in enumerate(boxes):
        assert (X-x)**2+(Y-y if i else 2*Y)**2 < low**2
    counts, weights = [0]*6, [0]*6
    # Eliminate a square if every distance to a known neighbour is
    # forbidden. Bound the force by the radial multiplier at the lower
    # squared radius times the upper x coordinate.
    sources = [(low,high,0,0), (p,q,8552,8767), (p,q,-8767,-8552)]
    total = 0
    def visit(x, X, y, Y):
        nonlocal total
        total += 1
        d2 = x*x+y*y
        if d2 >= R**2 or X*X+Y*Y < gap**2:
            return
        for u,U1,v,V in sources:
            near = max(0,x-U1,u-X)**2+max(0,y-V,v-Y)**2
            far = max(abs(X-u),abs(x-U1))**2+max(abs(Y-v),abs(y-V))**2
            if far < low**2 or (near > high**2 and far < gap**2):
                return
        idx = next((i for i,(u,v,w,z1) in enumerate(boxes)
                    if u<=x and X<=v and w<=y and Y<=z1),None)
        if idx is not None:
            s = F(max(gap**2,d2),10**8)
            f = up(12*U*(1-L/s**3)/s**4*F(X,10000),10**6)
            if f <= [102000,229000,8800,51900,3000,17400][idx]:
                counts[idx]+=1
                weights[idx] = max(weights[idx],f)
                return
        assert X-x>10 or Y-y>10, (x,X,y,Y)
        i,j=(X+x)//2,(Y+y)//2
        for a1,b1 in [(x,i),(i,X)]:
            for c1,d1 in [(y,j),(j,Y)]:
                visit(a1,b1,c1,d1)
    for lo,hi in ((0,600),(600,R)):
        visit(lo,hi,0,R)
    near = F(weights[0]+2*sum(weights[1:]),10**6)
    print("fan",total,"visited,",counts,"retained, force millionths",weights)
    print("near, total, lower repulsion",up(near,10**6),
          up(near+far,10**6),int(force*10**6))
    assert near < F(".730")


def neck():
    # Four nearly horizontal edges sum to (4,0). Every successive turn
    # is at most 4.026 degrees. A projection across the sum bounds slopes.
    turn = F("4.026")*pi/180
    lo,hi = F(".99"), F("1.01")
    assert hi**2*turn < F(".072")
    assert F(6,4)*hi**2*turn < F(".108")
    assert lo**2-F(".072")**2 > F(".98")**2
    assert F(".072")/lo < F(".073") and 1-F(".073")**2 > F(".997")**2
    assert (2*lo**2-hi**2)/(2*lo) > F(".47")
    assert (2*hi**2-lo**2)/(2*hi) < F(".53")
    assert lo**2-F(".53")**2 > F(".836")**2
    assert hi**2-F(".47")**2 < F(".9")**2
    assert F(".997")*F(".836")-F(".073")*F(".53") > F(".79")
    assert F(".9")+F(".073")*F(".53") < F(".94")
    gap = F("1.72")
    assert gap**2-F(".505")**2 > (F("1.51")+F(".108"))**2
    # Pairs from the apex to the upper piece with height offset >= 0.5.
    # The relevant angular width is at most the indicated angle.
    radii = [190,218,240,250]
    for last,k,span in zip(radii,[5,6,8,11],[150,154,156,157]):
        b = F(last,100)
        assert coshi(F(span,2))*b < F(".5")
        c = coslo(F(span,k))
        assert max(r*r+s*s-2*r*s*c for r in (gap,b) for s in (gap,b)) < lo*lo
    noncontacts = sum(2*U*F(100,r)**6 for r in [172]*5+[190]+[218]*2+[240]*3)
    noncontacts += 2*U/(4*F(".495")**2*F("2.005")**4)
    assert noncontacts < F(".67")
    # For each upper site and each lower row, bound its entire attraction
    # using six intervals for the phase of the closest point on that row.
    assert 5**2*(lo**2-F(".56")**2)>16
    def loss(h,x):
        den = max(1720**2,h*h+x*x)**3
        return -((-2122*10**15*10**12)//den)
    N=32
    sums=0
    for i in range(N+1):
        for j in range(N-i+1):
            h=1510+560*i+790*j
            def phase(l):
                return loss(h,l)+sum(loss(h,980*k+l)+loss(h,980*k-l-85)
                                     for k in range(1,N-i-j+1))
            sums += max(phase(l) for l in range(0,510,85))
    near = F(4*sums,10**12)
    assert 1/F(".56")**2+1/F(".98")**2 < 1/F(".48")**2
    assert F(34*35,2*33**2) < F(".55")
    tailcost = 8*2*U*F(".55")/(F(".48")**6*3*N**3)
    assert near + tailcost < F("1.82")
    assert 8*F(".445")-1-F(".67")-F("1.82")>F(".06")
    print("period four cut PASS, row and apex tail bounds in millionths",
          up(near+tailcost,10**6),up(noncontacts,10**6))


def vacancies():
    attraction(".99","1.01",".9838")
    assert 1-(L-1)**2 < F(".9963")
    assert 3*F(".65")**2 > F("1.01")**2 and U < F("1.01")**6
    assert 1/F("1.0167")**6 > F(".905")
    assert F(".095")*F("3.4")+3*(F(".905")*F(".9963")-F(".9838")) < F(".077")
    assert 38**2 == 1444
    assert F(".9838")*min(F(1,12),F(2,25),F(3,38)) > F(".077")
    print("outgoing attraction, vacancy runs and finite components PASS")


if __name__ == "__main__":
    korn()
    geometry()
    crossings()
    contact_angles()
    inserts()
    three_contacts()
    neck()
    vacancies()
