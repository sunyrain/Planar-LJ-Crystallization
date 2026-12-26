"""Exact checks for the period-two and period-four arguments in Part XII.

The bulk and primitive tension bounds are inputs proved in layers.py. All
tests use integers and rationals. No optimizer or external data are used.
These checks do not replace the reflection, planar or rigidity arguments.
"""
from fractions import Fraction as F
from math import isqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

lo, hi = F("1.060911"), F("1.060912")
s = F(".855")
step = F(".635")
eps = F(".0001")  # total energy per repeat of length two
H = F("1.2888727121")
pi_lo, pi_hi = F("3.1415"), F("3.1416")


def up(x,scale=10**6):
    return -((-x*scale)//1)


def phi(a,b):
    # Signed attraction 2q-q^2 at squared radius in [a,b].
    assert 0 < a <= b
    m, M = lo/b**3, hi/a**3
    return 1-max(abs(m-1),abs(M-1))**2, 1-max(0,1-M,m-1)**2


def setup():
    # From layers.py, Z_6 > 6.37588 and lo < alpha < hi.
    mu = lo*F("6.37588")/2-sum(phi((2*m)**2,(2*m)**2)[1] for m in range(1,6))
    mu -= 2*hi/(64*5*5**5)
    assert mu > F("3.3486")
    assert 2*F("3.3486")-4*H-2*eps > F("1.541")
    assert 4*(s*s-step**2) > (2-s)**2
    # Lower a large gap down to 1.015. Count one crossing pair only.
    assert hi < F("1.015")**6 and 1+F("1.02")**2 < F("1.43")**2
    derivative = 12*lo/F("1.43")**8*(1-hi/F("1.015")**6)
    assert F(".005")*derivative > eps
    assert 2*F(".90")**6 > hi
    print("mu floor in millionths", int(mu*10**6),
          "large gap gain floor in billionths", int(derivative*F(".005")*10**9))


def image_tail(x, n=4):
    # Retain x,2-x and the pairs 2j+x,2j+2-x through j=n.
    # The first omitted starts are at least 2(n+1) and 2(n+1)+1.
    def bound(t):
        return t**-6+F(1,10)*t**-5
    return 2*hi*(bound(2*(n+1)+x)+bound(2*F(n+1)+1))


def row_bound(y0,y1,p,q,n=3):
    # 0 <= p <= x <= q <= 1. Two nearest distances treated as signed.
    assert 0 <= p <= q <= 1 and 0 < y0 <= y1
    out = phi(y0*y0+p*p,y1*y1+q*q)[1]+phi(y0*y0+(2-q)**2,y1*y1+(2-p)**2)[1]
    # Far images are attractive and decrease in magnitude with distance.
    for j in range(1,n+1):
        out += 2*hi*((y0*y0+(2*j+p)**2)**-3+(y0*y0+(2*j+2-q)**2)**-3)
    return out+image_tail(p,n)


def mirror():
    # h < .50 and 2k-h <= .90 imply an impossible triple.
    assert 2*step-F(".90")==F(".37")
    for h in (F(".37"),F(".5")):
        k=(h+F(".9"))/2
        assert sum(isqrt(int((s*s-x*x)*10**12)) for x in (h,k,k-h)) > 2*10**6
    assert s*s-F(".20")**2 > F(".83")**2
    # h >= .50. Partition height and both phases. A prefix maximum
    # over the second phase checks all boxes subject to x+y <= 1.17.
    m=100
    cuts = [(F(j,m),F(j+1,m)) for j in range(m)]
    largest = F(0)
    cells = 0
    for j in range(50,90):
        a,b = F(j,100),F(j+1,100)
        first=[row_bound(a,b,p,q) for p,q in cuts]
        second=[row_bound(max(a,step),(F(".9")+b)/2,p,q) for p,q in cuts]
        for i in range(1,m):
            second[i]=max(second[i],second[i-1])
        near = max(w+second[min(m-1,117-i)] for i,w in enumerate(first))
        cells += sum(min(m,118-i) for i in range(m))
        further = F(0)
        for k in range(1,4):
            y=a+k*step
            further += 2*max(row_bound(y,y,F(i,20),F(i+1,20)) for i in range(20))
        # superlevel count on the horizontal period, followed by an integral
        y=a+4*step
        def series(k):
            return y**(-k)+y**(1-k)/(step*(k-1))
        further += 4*hi*(series(6)+3*pi_hi/16*series(5))
        largest=max(largest,near+further)
    print("top deletion",cells,"boxes, upper in millionths",up(largest))
    assert cells==267160 and largest < F("2.995153") < F("3.30")


def seam():
    # Extra images beyond x and 2-x. In each pair the maximum of
    # (2j+x)^(-6)+(2j+2-x)^(-6) is at the left endpoint.
    for p,b in (("0",".035"),(".75",".008"),(".90",".007")):
        x=F(p)
        extra=2*hi*sum((2*j+x)**-6+(2*j+2-x)**-6 for j in range(1,5))+image_tail(x)
        assert extra < F(b)
    def at(r):
        return phi(r*r,r*r)[1]
    assert 1+at(F("1.25"))+F(".035") < F("1.541")
    assert 1+at(F("1.23"))+F(".008") < F("1.541")
    assert 1+at(F("1.08"))+F(".008") < F("1.986")
    z=1+F(".28")**2
    assert 1+phi(z,z)[1]+F(".007") < F("1.986")
    assert 2+F(".008")-F("1.541") == F(".467")
    assert 2+F(".007")-F("1.541")-F(".445")==F(".021")
    # The flat seam and the primitive cost leave a reserve < .004.
    flat=2*sum(phi(F(j*j),F(j*j))[0] for j in (1,3,5))
    assert flat > F("1.998")
    assert 2+F(".007")-flat+2*eps-4*F(".001326") < F(".004")
    print("flat seam lower in millionths",int(flat*10**6))


def charge(r):
    c = 32 if r < F(".93") else 36
    return c*(r-1)**2/r**8


def graph():
    assert charge(F(".915")) > F(".467")
    assert 2*F(".915")**2 > F("1.23")**2
    # Pointwise lower bound on the attraction for the first few images.
    # For each rectangle take the smaller endpoint value of 2q-q^2.
    for y,goal in (("2.32",".017"),("3.34",".0028")):
        lows=[]
        for j in range(20):
            x,z=F(j,20), F(j+1,20)
            lows.append(sum(phi(F(".915")**2,F(y)**2+r*r)[0]
                            for r in (z,2-x,2+z,4-x)))
        assert min(lows)>F(goal)
        print("mirror attraction for vertical bound",y,"lower in millionths",int(min(lows)*10**6))
    assert F(".017")+2*F(".0028") > F(".021")
    # Monotonicity on either side of the well and the jump at .93.
    low, high = F(".936"),F("1.135")
    for r in (low,high):
        assert charge(r)*2 > F(".467")
        assert charge(r)+1-phi(r*r,r*r)[1] > F(".467")
    assert 32*(1-F(".93"))**2/F(".93")**8 > charge(low)
    assert 2*low**2 > F("1.31")**2
    # Bound the derivative of 2 asin(t/2) and the three resulting costs.
    assert F("1.26")**2*(1-high**2/(4*low**2)) > 1
    assert high**4*F("1.26")/6 < F(".35")
    assert high*F("1.26")/12 < F(".12")
    assert 5*F(".467")*(2*F(".35")**2+F(".24")**2) < (pi_lo/3)**2
    print("seam, graph and angle estimates PASS")


def coefficients():
    # A_k and B_k of Section 201. Only terms with k >= 2 are used.
    # The height is k*sqrt(3)/2. Horizontal shifts are n/2 with n=k mod 2.
    scale=10**15
    total, first, positive = F(0),F(0),F(0)
    terms=0
    for k in range(2,49):
        f=p=0
        for n in range(-84+k%2,85,2):
            s0=F(n*n+3*k*k,4)
            c=6*hi*(1-lo/s0**3)/s0**4
            f+=up(c*k*k/2,scale)
            p+=up(c*max(0,n*n-k*k)/4,scale)
            terms+=1
        first += F((k-1)*f,k*scale)
        total += F((k-1)*f,2*scale)
        positive += F((k-1)*p,2*scale)
    # Outside this box r>40. The bounds sum over one orientation.
    assert 3*49**2>4*40**2 and 3*F("1.155")**2>4
    def tail(a):
        return pi_hi*F(41,40)**a/(F(".866")*(a-2)*39**(a-2))
    first += 4*hi*tail(6)
    total += 2*F("1.155")*hi*tail(5)
    positive += 3*F("1.155")*hi*tail(5)
    print(terms,"chords, rounded upper millionths for L0, sum L, sum P",
          up(first),up(total),up(positive))
    assert terms==3972 and (up(first),up(total),up(positive))==(164234,190867,17959)
    assert first < F(".166") and total < F(".192") and positive < F(".019")
    assert 8*F(".166")*F(".192")+(4*F(".019"))**2 < F(".52")**2
    assert 7*hi < 4*F("1.31")**6


def bootstrap():
    previous=F(".467")
    for radius, mult, bound in (("1.135",".591",".104"), ("1.072",".457",".066")):
        r,m,w=map(F,(radius,mult,bound))
        if r<F("1.135"):
            assert charge(r)>previous
        assert (r+1)*r**4/6<m
        # W <= .004 + .52*m*sqrt(W). Test by dividing by sqrt(W).
        assert (w-F(".004"))**2 > F(".52")**2*m*m*w
        previous=w
    r=F("1.055")
    assert charge(r)>previous and (r+1)*r**4/6<F(".425")
    assert (F(".613")*F(".425"))**2*previous < F(".09")**2
    assert F(".613")**2>F(3,8)
    # Rough angle control for choosing the small root.
    a=F(".936")
    assert r*r-1 < F(".34")**2
    assert (2*a*a-r*r)/(2*r*r)>F(".28")
    assert (2*r*r-a*a)/(2*a*a)<F(".78")
    assert 1-F(".78")**2>F(".62")**2
    assert F(".28")**2+F(".25")**2 < F(".38")**2
    assert F(".34")+F(".064")+F(".38")+F(".064") < F(".90")
    print("whole-cylinder estimate, squared differences and small root PASS")


def flatten():
    # Theorem J for the unforced primitive profile. For row means the
    # vertical part of the four diagonal projections costs at least 3y^2.
    assert F(2,5)*eps == F(".00004")
    assert 6*F(".00004") < F(".016")**2
    assert F(".00004") < 3*F(".004")**2
    # A vertical reference difference <= .010 and a final difference <= .022.
    assert F(".006")+F(".016")==F(".022")
    r=F("1.03")
    assert 24*lo/r**10*(7*lo/r**6-4)>40
    assert 12*hi/F(".99")**8*(hi/F(".99")**6-1)<2
    assert F(".004")/F(".866") < F(".01") and F(".01")/(2*F(".99")*F(".866")) < F(".011")
    assert 1-F(".011")**2/2-F("1.155")*F(".022")>F(".96")
    m=F(".96")
    # In the long-bond remainder the factor r_*^(-8) may cost .99^(-8).
    assert 4*hi*(m**-6-1+6*(m-1))/(1-m)**2 < 101
    # Interpolating the projection between .99 r and .96 r, use
    # .99*(1-.04t) r as a lower bound.
    assert F(".99")*m<F(".96")
    short=40*(1-F(".016")*F("2.45"))**2-12
    long=101/F(".99")**8*F(".188")/3*(1+F(".011")*F("2.45"))**2
    assert short-long>16 and F("2.45")**2>6
    # layers.py and layer_switch.py.
    assert 2*(F(".001327")-F(".0013036")) < eps
    print("flattening and primitive trial margin PASS")


def window():
    # Counts, capped kernel and the bounds for the one-sided primitive.
    c=F(".6")
    assert 470 < lo**2/c**12-2*hi/c**6 < hi**2/c**12-2*lo/c**6 < 500
    assert 12*hi**2/c**13+12*hi/c**7 < 11000
    assert 12*hi*(1+hi)<27
    assert 2*(F(".5")+2/s)**2 < 18
    assert 4*(1+4/s)**2 + 6*(2*hi)*18/(3*2**3) < 140
    assert 2*500+2*3*(1+F(1,5)) < 1100
    assert 2*11000+2*27*(1+F(1,6)) < 25000
    assert 2*1100 < 3000 and 2*25000+1100 < 60000
    assert F(".85")**2 < 1-F(4,16)
    # For t >= .85 r >= 3.4, t^-a+t^(1-a) <= 2 t^(1-a).
    assert 2*(27+3)*(1+F(".85")**(-6)) < 10**4
    assert (1+10/s)**2<162 and (F(".2")+2/s)**2 < 9
    assert 9*5 < 3*5**3 and (1-F(".1")/5)**(-5)<2
    assert 162*3000+10**4<10**6 and 162*60000+2*10**4<11*10**6
    assert F("11e6")/2 < F("2e7") and F("1e6")/F(".1")<F("2e7")
    print("window cap, primitive and packing PASS")


def edits():
    # Section 214. Normalize the direction to x-y and keep beta variable.
    b=F("2.7157")
    assert lo/s**6 > b and lo*F("6.37588")/2 > F("3.36")
    assert (1-eps)**(-14)*F(59,5) < 12
    A=F("1.72")-F(".06")*6*eps*156
    B=F("5.8656")+F(".06")*6*eps*84
    C=F("3.36")-eps-F(".06")
    assert A>0 and 2*A*b>B and A*b*b-B*b+C>F(".006")
    # J(2)-J(1) dominates even the first omitted odd offset.
    assert phi(F(1),F(1))[0] > F(".99")
    # Sections 214-215 and 221. Comparing to the normalized pair energy.
    beta=lo/F(".1")**6
    assert beta > 24 and beta*(beta-F(118,5)) > 10**12
    a,c=F(".1"),F(".45")
    assert 2*(F(".5")+2/a)**2 <= 841
    assert 4*(1+4/a)**2 + 6*(2*hi)*841/(3*2**3) < 7200
    assert 15000 < lo**2/c**12-2*hi/c**6 < hi**2/c**12 < 17000
    assert 12*hi**2/c**13+12*hi/c**7 < 450000
    row=2*17000+2*3*(1+F(1,5))
    lip=2*450000+2*27*(1+F(1,6))
    assert 2*row < 70000 and 2*lip+row < 2*10**6
    assert (1+10/a)**2<=10201 and F(5,3)*(F(".2")+2/a)**2/5**3 < 10
    assert 10201*70000+10*10**4<10**9
    assert 10201*2*10**6+10*2*10**4<22*10**9
    assert 10**9/F(".04") < 3*10**10
    print("closest pair, one-orbit comparison and arbitrary separation PASS")


def block_checks():
    # The misregistered row in Section 209. All sites are separated and
    # a diagonal fails even for the larger of the two offsets.
    assert F(".15")-F(".04")>F(".0055")*2
    assert 1-2*F(".04")>s and F(3,4)>s*s
    assert (F(".50")+F(".19"))**2+F(3,4)<(2*(1-F(".0055")))**2
    # An arbitrary occupied subset of a horizontal cycle. Follow translation
    # by two, with an exact match when both endpoints occur. At each start
    # remove every possible initial run of consecutive matched sources.
    # At most the predecessor of the first deletion can lose its translate.
    checked=0
    for p in range(1,12):
        for mask in range(1<<p):
            S={i for i in range(p) if (mask>>i)&1}
            def misses(A,d):
                return {i for i in A if (i+d)%p not in A}
            old=misses(S,2)
            assert len(old)==len(misses(S,-2))
            for i in S:
                R=set()
                j=i
                while j in S and j not in R:
                    R.add(j)
                    assert misses(S-R,2)-old <= {(i-2)%p}
                    assert misses(R,2)<={j}
                    checked+=1
                    j=(j+2)%p
    # Coalescence is possible when the sites have no prescribed separation.
    # Sources remaining after the through-2*eta deletion step still match
    # injectively into the original set. Distances here are in eighths.
    raw=0
    for p in range(1,9):
        period=8*p
        for mask in range(256):
            S={i for i in range(8) if (mask>>i)&1}
            def dist(i,j):
                return min((j-i)%period,(i-j)%period)
            def missing(d):
                return {i for i in S if not any(dist(i+d,j)<=1 for j in S)}
            F0,B0=missing(16),missing(-16)
            T=set(S)
            while len(T)>1:
                r,i,j=min((dist(i,j),i,j) for i in T for j in T if i<j)
                if r>2:
                    break
                T.remove(i)
            targets=[min(j for j in S if dist(i+16,j)<=1) for i in T-F0]
            assert len(set(targets))==len(targets)
            assert len(B0)<=len(F0)+len(S-T)
            raw+=1
    assert lo**2-F(118,5)*hi*F(".1")**6>1
    assert (F(".1")+9)**2<100
    print("orbit segment cases",checked,"small-spacing patterns",raw)


def period_four():
    # J(1), the flat repeat budget and the seam clearance.
    row=-sum(phi(F(m*m),F(m*m))[1] for m in range(1,15))-2*hi/(5*14**5)
    assert 4*(2*H-lo*F("6.37588")/2-row)+2*eps<F(".914")
    h=4-3*s
    assert h==F("1.435") and 4*(s*s-(h/2)**2)>F(".915")**2
    assert 42*hi*(sum(F(1,j**6) for j in range(2,11))+F(1,5*10**5))/s**8<3
    def rem(r,n):
        v=F(0)
        for j in range(1,n+1):
            v=(v+j)/r
        return v
    # (r^(-n)-1+n(r-1))/(r-1)^2 by a positive polynomial in 1/r.
    count=0
    for j in range(8550,14350):
        a,b=F(j,10000),F(j+1,10000)
        lower=lo**2*rem(b,12)-2*hi*rem(a,6)
        assert lower>3+36/a**8 and lower>(40 if j<10000 else 5)
        count+=1
    assert (2+F(37,3))*F(".26")**2>F(".914")
    assert F("1.26")**2<2*F(".915")**2
    assert phi(F(".915")**2,F("2.04")**2)[0]>F(".029")
    assert F(".914")-F(".029")<2*F(".443")<2*F(".445")
    assert 36*F(".93")**6<32 and 2*s**2>F(".915")**2
    assert 4*(s*s-F(".63")**2)>F("1.15")**2 and 4*F("1.15")**6>7*hi
    # Angular excess in a fan of degree at most five.
    u=F("1.31")
    for r,m in [(1,F("1.155")),(u,F("1.325")),(u/F(".915"),F("1.44"))]:
        assert (1-F(r)**2/4)*m*m>1
    assert F("1.24")*u**4/6<F(".61") and F("1.44")*u/12<F(".158")
    assert 5*F(".443")*(F(".61")**2+F(".316")**2)<(pi_lo/3)**2
    assert 9*(1+F(".93"))**2*F(".93")**8 < 32
    # Halve the reflected energy and keep the strict saving against flat.
    assert 16*F(".166")*F(".192")+(8*F(".019"))**2<F(".74")**2
    assert 4*F(".001326")-eps>F(".0052") and F(".74")**2<2*F(".525")**2
    for rad,w,nxt in [("1.31",".345","1.21"),("1.21",".162","1.10"),
                      ("1.10",".062","1.055"),("1.055",".039","1.04")]:
        r,x,y=map(F,(rad,w,nxt))
        m=(1+r)*r**4/6
        assert x>F(".0052") and (x+F(".0052"))**2>(F(".525")*m)**2*x
        assert charge(y)>x
    a,r=F(".97"),F("1.04")
    assert charge(a)>F(".039") and (1+r)*r**4/6<F(".398")
    assert r*r+1-2*(4-3*r)<F(".57")**2
    assert (2*a*a-r*r)/(2*r*r)>F(".36")
    assert (2*r*r-a*a)/(2*a*a)<F(".65")
    assert 1-F(".65")**2>F(".75")**2 and F(".86")**2<F(".75")<F(".89")**2
    assert F(".15")**2+F(".14")**2<F(".21")**2
    assert F(".57")+F(".04")+F(".21")+F(".04")<F(".9")
    assert F(".398")**2*F(".039")<(F(".09")*F(".91"))**2
    # Raising four nearly level points and redistributing the small deficits.
    d=F(".00004")
    assert (s-d**2)**2<s*s-d*d
    assert s*s-(F("1.436")/2)**2>F(".46")**2
    assert 4-3*(s-d**2)<F("1.436")
    assert 2*F(".46")*16>2*4
    assert d+24*d*d<F("1.01")*d and 1-4*d*d>s
    z=F(".85")
    assert s-F("1.01")*d>z and F(59,5)/z**6<32
    assert 156*hi**2/z**8+84*hi/z**2<900
    assert 2*(F("1.01")*d)**2*900*32<eps
    assert 12*hi*(1/z+hi/z**7)<100
    assert 8*F("1e-9")*100*32<eps and F(".09")+2*d<F(".10")
    print("period four: row intervals",count,"reflection, angle, bootstrap and height tolerance PASS")


def fold_examples():
    # Exact finite examples of (129). A compact truncation at four serves
    # only to give finite sums here. The proof does not truncate the tails.
    def kernel(x,y):
        r=x*x+y*y
        if r>16:
            return F(0)
        q=lo/max(r,F(".36"))**3
        return q*(q-2)

    def images(x,y,period):
        assert abs(x)<=period
        return sum(kernel(x+period*m,y) for m in range(-5,6))

    def energy(X,period):
        return sum((images(x-z,y-t,period) for x,y in X for z,t in X),F(0))/2

    def discrepancy(X,period):
        d=F(0)
        for x,y in X:
            for z,t in X:
                for m in range(-5,6):
                    u=z-x+m*period
                    if abs(u)<2:
                        d+=(1-abs(u)/2)*images(u,t-y,2)
        return d/2-energy(X,period)

    checked=0
    for p in range(1,7):
        for seed in range(4):
            X=[(F(17*i+(3*i*i+seed*i)%11,17),F((i+seed)%3,9)) for i in range(p)]
            X.extend((F((23*i+seed)%(17*p),17),-F(i+1)) for i in range(3))
            ends=sorted({F(0),F(p)}|{(x-w)%p for x,y in X for w in (0,2)})
            total=F(0)
            for l,r in zip(ends,ends[1:]):
                a=(l+r)/2
                Y=[(x+m*p,y) for x,y in X for m in range(-1,4) if a<=x+m*p<a+2]
                total+=(r-l)*energy(Y,2)/2
            assert total-energy(X,p)==discrepancy(X,p)
            checked+=1
    print("window averaging checks with a finite kernel",checked)


if __name__ == "__main__":
    setup()
    mirror()
    seam()
    graph()
    coefficients()
    bootstrap()
    flatten()
    window()
    fold_examples()
    edits()
    block_checks()
    period_four()
