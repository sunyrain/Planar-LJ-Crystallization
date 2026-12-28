#!/usr/bin/env python3
"""Exact arithmetic for Short Pores in a Two-Window Lennard-Jones Surface.

Python 3.10+, standard library only. The complete check runs by default.
This file checks scalar inequalities and covers boxes for local insertions.
The topology, arrival of the boxes, and energy argument are in the paper.

Author: Jiangjie Qiu. OpenAI Codex assisted with derivations and code.
Working draft, mathematical review pending. CC BY 4.0.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import factorial, isqrt
import sys

if not __debug__:
    raise SystemExit("Run without -O. Verification requires assertions.")

N = 10**6                   # integer units for distances and angles
Q = 10**6                   # integer units for rewards
L, U = 980000, 1020000
PI_LO, PI_HI = 3141592, 3141593
MIN_GAIN = 3390000
BASE = N**6
# Taylor enclosures for sine and cosine, for rational arguments |x| <= 4.
# The remainder after degree 36 is <= 4^37 / 37!.
REM = F(4**37, factorial(37))
assert REM < F(1, 10**19)
DEN = factorial(36) * N**36
PREF = [(factorial(36) // factorial(i)) * N**(36-i)
        * (-1)**(i//2) for i in range(37)]
ERR = (DEN * REM.numerator + REM.denominator - 1) // REM.denominator


@lru_cache(maxsize=262144)
def cs(x):
    """Floor, ceiling for cosine, then sine in units 1/N."""
    assert isinstance(x, int) and 0 <= x <= 4*N
    c, s = PREF[36], PREF[35]
    y = x*x
    for i in range(34, 0, -2):
        c = c*y + PREF[i]
        s = s*y + PREF[i-1]
    c, s = c*y + PREF[0], s*x
    return ((c-ERR)*N//DEN, -(-(c+ERR)*N//DEN),
            (s-ERR)*N//DEN, -(-(s+ERR)*N//DEN))


def sin_range(x, y):
    _, _, l1, h1 = cs(x)
    _, _, l2, h2 = cs(y)
    return (min(l1, l2),
            N if 2*x <= PI_HI and 2*y >= PI_LO else max(h1, h2))


def mul_lo(a, b):
    return a*b//N


def mul_hi(a, b):
    return -(-a*b//N)


def root_hi(n):
    return 1 + isqrt(n-1) if n else 0


def square(a, b):
    return (0 if a <= 0 <= b else min(a*a, b*b), max(a*a, b*b))


def radius(rect, x, y):
    a, b, c, d = rect
    l, h = square(a-x, b-x)
    m, n = square(c-y, d-y)
    return isqrt(l+m), root_hi(h+n)


@lru_cache(maxsize=524288)
def f(r):
    """Lower bound Q * [2(1.06091) r^-6 - 1.060912^2 r^-12]."""
    assert r >= 855000
    z = r**6
    return (2*1060910*z*BASE*N - 1060912**2 * BASE**2) // (N*z*z)


def band(l, h):
    assert l <= h
    return min(f(l), f(h))


def half_endpoint(side, length):
    """Linear lower bounds on a half contribution at a three-fan.

    side lists lengths from the three-fan into the chosen arc.
    length lists the linear forms for the partial turning sums into it.
    Returned pairs (v,c) stand for (c + dot(v,box))/100.
    """
    constants = [-67500, 884700, 1837000]
    bound = []
    for j, turn in enumerate(length):
        v = [-100*t for t in turn]
        z = 100*constants[j]
        for i in range(j+1):
            p = 52 if i == j else 106
            v[side[i]] -= p
            z += p*U
        bound.append((v,z))
    return bound


def rules(run, mode=""):
    """Rows dot(v,box) <= c with integer coefficients. Inputs are real."""
    rows = []

    def arc(v, edges):
        n = len(edges)-1
        low = [0,867200,1819400,2771700,3724000][n]
        high = [0,1237100,2379200,3521300,4664000][n]
        for sign, tol, q, ref in [(1,high,62,L),(-1,low,52,U)]:
            row = [sign*100*k for k in v]
            c = sign*100*tol
            for i,k in enumerate(edges):
                p = q if i in (0,n) else 106
                row[k] += sign*p
                c += sign*p*ref
            rows.append((row,c))

    # The columns and signs follow the coordinate formulas of the paper.
    if run == 4:
        # a, b, c, d, s, t, u, r, v
        chains = [([0,1,0,0], [6,5,4]), ([0,0,0,1], [4,7,8]),
                  ([1,0,1,0], [5,4,7]), ([0,1,1,0], [6,5,4,7]),
                  ([1,0,0,1], [5,4,7,8]), ([0,1,0,1], [6,5,4,7,8]),
                  ([1,0,0,0], [5,4]), ([0,0,1,0], [4,7]),
                  ([-1,1,0,0], [6,5]), ([0,0,-1,1], [7,8])]
        for v,e in chains:
            arc(v+[0]*5,e)
        # By reflection choose b >= d.
        rows.append(([0,-1,0,1,0,0,0,0,0],0))
    elif run == 3:
        # a, b, c, t, u, r, v
        for v,e in [([2,0,0],[3,5]), ([-1,1,0],[4,3]),
                    ([-1,0,1],[5,6]), ([1,1,0],[4,3,5]),
                    ([1,0,1],[3,5,6]), ([0,1,1],[4,3,5,6])]:
            arc(v+[0]*4,e)
        rows.append(([0,-1,1,0,0,0,0],0))
        left = half_endpoint([4,3,5], [[0]*7, [-1,1,0]+[0]*4,
                                        [1,1,0]+[0]*4])
        right = half_endpoint([6,5,3], [[0]*7, [-1,0,1]+[0]*4,
                                         [1,0,1]+[0]*4])
        cap = PI_HI
        total = [0,1,1]+[0]*4
    else:
        assert run == 2
        # b, c, t, u, v
        for v,e in [([1,0],[3,2]), ([0,1],[2,4]), ([1,1],[3,2,4])]:
            arc(v+[0]*3,e)
        rows.append(([-1,1,0,0,0],0))
        left = half_endpoint([3,2], [[0]*5,[1,0,0,0,0]])
        right = half_endpoint([4,2], [[0]*5,[0,1,0,0,0]])
        cap = 2094396
        total = [1,1,0,0,0]
    if run < 4 and mode == "share":
        for u,p in left:
            for v,q in right:
                rows.append(([x+y+100*t for x,y,t in zip(u,v,total)],
                             100*cap-p-q))
    return [([(i,w) for i,w in enumerate(row) if w],c) for row,c in rows]


def enclose(l,h,rows):
    """Contract a real box using individual linear inequalities."""
    for _ in range(2):
        for row,c in rows:
            slack = c
            for i,w in row:
                slack -= w*(l[i] if w>0 else h[i])
            if slack < 0:
                return False
            for i,w in row:
                if w > 0:
                    h[i] = min(h[i], l[i]+(slack+w-1)//w)
                else:
                    l[i] = max(l[i], h[i]-(slack-w-1)//(-w))
    return True


def side_rect(l,h,a,b,t,u,offset):
    """Inner and outer vertices measured toward a positive horizontal arm."""
    ca, sA = cs(l[a]), cs(h[a])
    X1 = offset[0]+mul_lo(l[t],sA[0])
    X2 = offset[1]+mul_hi(h[t],ca[1])
    Y1,Y2 = mul_lo(l[t],ca[2]), mul_hi(h[t],sA[3])
    inner = (X1,X2,Y1,Y2)
    c1,c2 = cs(h[b])[0],cs(l[b])[1]
    s1,s2 = sin_range(l[b],h[b])
    outer = (X1+mul_lo(l[u] if c1>=0 else h[u],c1),
             X2+mul_hi(h[u] if c2>=0 else l[u],c2),
             Y1+mul_lo(l[u],s1), Y2+mul_hi(h[u],s2))
    return inner,outer


def left(z):
    return -z[1],-z[0],z[2],z[3]


def large_chord(A,F,threshold):
    x = max(abs(A[0]-F[1]),abs(A[1]-F[0]))
    y = max(abs(A[2]-F[3]),abs(A[3]-F[2]))
    return x*x+y*y >= threshold*threshold

def four(l,h,counts):
    half = (l[4]//2,(h[4]+1)//2)
    B,A = side_rect(l,h,0,1,5,6,half)
    E,F_ = side_rect(l,h,2,3,7,8,half)
    z = (left(A),left(B),(-half[1],-half[0],0,0),
         (half[0],half[1],0,0),E,F_)
    if not large_chord(z[0],z[-1],1220000):
        counts["short chord"] += 1
        return True
    # A guessed sign only determines the order of constructive trials.
    sign = 1 if sum(z[0][:2])+sum(z[-1][:2]) >= 0 else -1
    for moving,options in [
        (False,[(0,860),(0,900),(50,870),(80,860),(110,865),
                (140,875),(170,890),(200,900),(140,830),
                (150,910),(100,830),(100,900),(125,910),(65,910)]),
        (True,[(160,813),(170,817),(180,824),(140,810),
               (190,830),(200,832),(130,820),(150,824),
               (120,820),(160,830)])]:
        for x,y in options:
            score = -500000 if moving else 0
            for i,P in enumerate(z):
                lo,hi = radius(P,sign*x*1000,y*1000)
                if moving and i%3 == (0 if sign>0 else 2):
                    if hi>955000:
                        break
                    lo,hi = lo+30000,hi+30000
                if lo<900000 or hi>1470000:
                    break
                score += band(lo,hi)
                if score+(5-i)*Q < MIN_GAIN:
                    break
            else:
                if score >= MIN_GAIN:
                    counts["push" if moving else "insert"] += 1
                    return True
    return False


@lru_cache(maxsize=262144)
def pay(lo,hi):
    """Best fixed shift on the part of a radial interval below .98."""
    assert 860000 <= lo <= hi <= 1220000
    if lo >= L:
        return band(lo,hi)
    top = min(L,hi)
    best = max(band(lo+d,top+d) - (245*d*d+120000*d+N-1)//N
               for d in range(0,30001,5000))
    return min(best,band(L,hi)) if hi>L else best


def group(z,x,y,mobile,spokes):
    values = [radius(p,x,y) for p in z]
    if any(lo<860000 or hi>1220000 for lo,hi in values):
        return False
    score = sum((pay(lo,hi) if i in mobile else band(lo,hi))
                for i,(lo,hi) in enumerate(values))
    # External triangle apices and middle spokes, after possible motion.
    upper = [h for l,h in values]
    for a,b in zip(upper,upper[1:]):
        score += f(925000 + root_hi(max(a,b)**2 - 490000**2))
    for i in spokes:
        score += f(1050000+upper[i])
    return score >= MIN_GAIN


def triple(l,h,counts,mode):
    B,A = side_rect(l,h,0,1,3,4,(0,0))
    D,E = side_rect(l,h,0,2,5,6,(0,0))
    z = (left(A),left(B),(0,0,0,0),D,E)
    if mode == "wide" and not large_chord(z[0],z[-1],1780000):
        counts["short chord"] += 1
        return True
    # All formulas below produce rational trial points.
    mx = min(145000,49*max(0,l[1]+h[1]-l[2]-h[2])//200)
    my = N + 7*(l[0]+h[0]-N)//100
    for x,y in [(0,N),(mx,my),(3*mx//5,1012000),(mx,N),
                (25000,1012500),(40000,1020000),(60000,1030000),
                (75000,1020000),(100000,1010000),(125000,1005000),
                (135000,1020000),(15000,1010000),(30000,1010000),
                (20000,N),(20000,1020000),(10000,1012000)]:
        assert 0<=x<=145000 and 990000<=y<=1030000
        if group(z,x,y,(0,1,3,4),(1,2,3)):
            counts["trial"] += 1
            return True
    return False


def double(l,h,counts):
    half = l[2]//2,(h[2]+1)//2
    def end(j,k):
        a,b = cs(l[j]),cs(h[j])
        return (half[0]+mul_lo(l[k],b[0]), half[1]+mul_hi(h[k],a[1]),
                mul_lo(l[k],a[2]), mul_hi(h[k],b[3]))
    z = (left(end(0,3)),(-half[1],-half[0],0,0),
         (half[0],half[1],0,0),end(1,4))
    mx = min(145000,max(0,21*(l[0]+h[0]-l[1]-h[1])//100))
    for x,y in [(0,870000),(mx,890000),(mx,910000),(mx,860000),
                (45000,875000),(85000,890000),(120000,915000),
                (135000,920000),(25000,880000),(60000,890000),
                (100000,905000),(10000,870000),(70000,915000)]:
        assert 0<=x<=145000 and 860000<=y<=920000
        if group(z,x,y,(0,3),()):
            counts["trial"] += 1
            return True
    return False


def cover(run,mode=""):
    rows = rules(run,mode)
    counts = Counter()
    max_depth = 0
    if run == 4:
        l = [867200,1819400]*2 + [L]*5
        h = [1237100,2379200]*2 + [U]*5
        weight = [10,11,10,11]+[11]*5
    elif run == 3:
        l = [433600,1340000,1340000]+[L]*4
        h = [618550,1820000,1820000]+[U]*4
        weight = [160,100,100,100,72,100,72]
    else:
        assert run == 2
        l = [867200,867200]+[L]*3
        h = [1237100,1237100]+[U]*3
        weight = [10,10,8,6,6]

    def walk(l,h,depth):
        nonlocal max_depth
        max_depth = max(depth,max_depth)
        counts["nodes"] += 1
        if not enclose(l,h,rows):
            counts["infeasible"] += 1
            return
        if run==4 and four(l,h,counts):
            return
        if run==3 and triple(l,h,counts,mode):
            return
        if run==2 and double(l,h,counts):
            return
        j = max(range(len(l)),key=lambda k:(h[k]-l[k])*weight[k])
        assert h[j]-l[j]>=2, ("uncovered",run,mode,l,h)
        c = (h[j]+l[j])//2
        p = h.copy()
        p[j] = c
        walk(l.copy(),p,depth+1)
        p = l.copy()
        p[j] = c
        walk(p,h.copy(),depth+1)

    walk(l,h,0)
    assert counts["nodes"] == 2*(sum(counts.values())-counts["nodes"])-1
    print("PASS",run,mode or "noncontact",dict(counts),"max depth",max_depth,
          flush=True)

# The scalar checks use rational arithmetic without the coordinate scale.
def pol(x,parity):
    x = F(x)
    assert abs(x) <= 4
    return sum((-1)**(j//2)*x**j/factorial(j)
               for j in range(parity,37,2))


def co(x):
    return pol(x,0)-REM


def si(x):
    return pol(x,1)-REM


def CO(x):
    return pol(x,0)+REM


def SI(x):
    return pol(x,1)+REM


def scalar():
    l,h = F(".98"),F("1.02")
    p,q = F("3.141592653589"),F("3.141592653590")
    assert si(p)>0>SI(q)
    m,mm = F("1.00220357"),F("1.00220358")
    M,MM = F("1.09465774"),F("1.09465775")
    assert co(m)>1-l*l/(2*h*h)>CO(mm)
    assert co(M)>1-h*h/(2*l*l)>CO(MM)
    u,v = MM-p/3,q/3-m
    assert u<F(".047461") and v<F(".044994")
    for b,c,floor in [(h,l,F(".52")),(l,h,F(".62"))]:
        # Lower bound on -d angle(a,b;c) / da.
        for j in range(400):
            a = l+F(j,10000)
            A = a+F(1,10000)
            assert (a*a-b*b+c*c)**2 > (
                floor**2*A*A*(4*A*A*b*b-(a*a+b*b-c*c)**2))
    assert F("1.06")**2*(h*h-l*l/4)<1
    assert h*h-l*l/4<F(".895")**2
    for n,(z,Z) in enumerate([(867200,1237100),(1819400,2379200),
                               (2771700,3521300),(3724000,4664000)],1):
        assert (n-1)*(2*p-2*MM)+4*m-n*q > F(z,N)
        assert (n-1)*(2*q/3+2*MM)+4*MM-n*p < F(Z,N)
    for j,a in enumerate([-67500,884700,1837000]):
        assert j*(2*p-2*MM)+F(3,2)*m-(j+F(1,2))*q > F(a,N)
    assert 5*(4*MM-p)<2*p and 23*MM-6*p-(2*M+m-q)<2*p

    # Centroid of a six-face.
    assert p-2*MM>F(".9522") and q-2*m<F("1.1373")
    a0,a1 = F("1.1373")-F(".52")*(h-l),F("1.1373")
    assert CO(a0)-F(".52")*l*si(a0)<0 and h*co(a1)>F(".428")
    b1 = F(".9522")+F(".62")*(h-l)
    assert co(b1)-F(".62")*h*SI(b1)>0 and h*CO(b1)<F(".571")
    assert F(".571")**2+F(".0182")**2 < F(".572")**2
    assert l*si(".952")>F(".798")
    assert h*SI("1.138")-l*si(".952")<F(".128")
    assert h*SI("1.138")-l*si("1.105")<F(".051")
    assert CO(".952")<F(".581") and SI("1.138")<F(".91")
    assert F(".798")*si(".125") > (
        F(".02")*(1+2*F(".581")) + h*SI(".271")*SI(".186"))
    err = F(".02")*(SI(".186")+F(".581")*SI(".125"))
    assert l*si(".15")*co(".186") > F(".128")+h*(1-co(".125"))+err
    assert l*si(".065")*co(".186") > F(".051")+err
    for A,b,d in [(l*co("1.105"),F(".15"),F(".186")),
                  (F(".428"),F(".065"),F(".186")),
                  (F(".428"),F(".133"),F(".133"))]:
        e = F(".125")+d/2
        assert (5*(A*co(d/2)-F(".0182")*SI(d/2))
                + 3*l*co(b)*co(d/2)
                + F(".428")*co(e)-F(".0182")*SI(e)) > 6*F(".908")
    assert CO(".867") < F(".68")
    assert l*l*(1-F(2,3)*F(".34")*F(".19")**2)>F(".952")
    z = 6*F(".952")-3*F(".908")**2-2*F("1.082")**2
    assert F(".947")**2<z<F("1.082")**2
    assert 24*F("1.06091")*F("1.082")**6 < 42*F("1.060912")**2
    assert F("1.082")**2-l*l/4 < (F("1.87")-F(".895"))**2
    six = (3*f(908000)+2*f(1082000)+band(947000,1082000)
           + 6*f(1870000))
    assert f(908000)<f(1082000) and six>3440000

    # Paired projections and the pocket across a five-edge path.
    assert 2*h*SI(".19")<F(".386")
    assert 2*CO(".4335")<F("1.816")
    Pmin,Pmax = co("1.238"),CO(".867")
    Jmin,Jmax = co("2.380"),CO("1.819")
    assert 3+2*max(2*Pmax+Jmax,Pmax-Pmin-Jmin,
                   -2*Pmin-Jmin)<F("2.258")**2
    for j,S,limit in [(2,F("1.816"),F(".74")),
                      (3,F("2.258"),F(".951"))]:
        assert (limit-F(".386")*S)**2 > F(".04")**2*(j*j-S*S)
        assert F(".386")**2*(j*j-S*S)>F(".04")**2*S*S
    assert 5*F("1.238")<2*p and 5*F(".867")>q
    assert 2*l*si(73*p/180)>F("1.76")
    assert l/2+l*co("1.238")+h*co("2.38")>F(".07")
    assert l*(si(".867")+si("2.38"))>F("1.42")
    assert h*(SI("1.238")+SI("1.819"))<F("1.96")
    assert l*si(".59")>F(".54")
    assert 2*p-3*MM>F("2.97")
    assert (2*l*l-h*h)/(2*h)>F(".43")
    assert l*l-h*h/4>F(".836")**2
    assert l*l-F(".88")**2>F(".43")**2
    assert F(".43")/h*F(".836")/F("1.76")>F(".2")
    assert (F("1.76")**2+h*h)/4 < l*l+F(".2")*(F("1.22")**2-l*l)
    assert F(".43")+F("1.42")-F(".91")>F(".90")
    assert l*(1+2*co("1.238"))>F("1.22")

    # Force and joint radial edits.
    a,A = F("1.06091"),F("1.060912")
    d = F(".03")
    assert F("1.16")**6 > 13*A/7
    assert (156*A*A/l**14-84*a/l**8)/2<65
    assert (A*A*((l-d)**-12-l**-12-12*d*l**-13)
            -2*a*((l-d)**-6-l**-6-6*d*l**-7)) < 79*d*d
    assert F(3,2)/(l-d)<2
    assert 11*F(".575")>2*q
    for x in [l,F("1.64")]:
        for y in [l,F("1.64")]:
            assert x*x+y*y-2*x*y*co(".575")<l*l
    assert 12*A<F("12.74")
    for k,c in [(2,30),(3,27),(4,24),(5,21)]:
        assert F("12.74")*((10-k)/F("1.22")**8+
                            1/(3*F(".49")**2*F("1.15")**6))<c
    assert 79*F("2.692")+8+24<245
    assert 79*F("3.288")+10+21<295
    assert 79*F("1.596")+6+30<245
    t = F(".00018")
    assert F(".00001")/t+300*t < F(".12")
    assert (245+295)*d*d+2*F(".12")*d<F(".5")
    assert (l*l+h*h-F(".86")**2)/(2*l*h)<F(".64")
    assert co(q/3-F(".172"))>F(".64")
    assert 79*(3-co(".268")**2+6*F(".048"))+51*F(".64")**2+12+21<245
    assert 79*(F("1.5")+F(".64")**2+6*F(".048"))+51*F(".64")**2+10+24<245

    # Short words and clearance for three- and two-corner insertions.
    assert 31*u<2*p/3
    assert 32*u-9*(2*(M-q/3)-(q/3-m))-(p/3-mm)<p/3
    assert q/3+5*u<F("1.285") and 2*q/3+7*u<F("2.427")
    assert 8*u+v<F(".425") and 5*v+3*u<F(".37")
    assert 1+2*co(".143")+2*co(q/3+F(".425")/2)*co(".238") + (
        2*co(2*q/3+F(".37")/2)-2-F(".18"))>F(".09")
    assert 2*l*(co(".072")+co("1.262"))+h*co("2.404")>F("1.79")
    assert l*co(".619")+h*co("1.82")>F(".54")
    assert l*(si(".433")+min(si("1.34"),si("1.82")))>F("1.36")
    assert l*si(".867")>F(".74")
    assert l*l*(F(".76")+F(".66")+F(".57"))-h*h*F(".51")>F("1.38")
    assert l*l*(2*F(".66")+2*F(".57"))-h*h*(F(".15")+F(".51"))>F("1.38")
    assert F("1.38")/F("2.34")+F(".33")*co(".30")>F(".90")
    assert (2*h*(CO(".433")+CO("1.34")))**2+F(".26")**2<F("2.34")**2
    assert si(".732")>F(".66") and si("2.38")>F(".66")
    assert si("2.523")>F(".57") and si("3.665")>F("-.51")
    assert 2*MM+m-p<F(".04994") and m>F("1.00220")
    assert F(".43")**2+F(".836")**2+F(".86")**2>F("1.27")**2
    assert l*(si(".867")+si(".724"))>F("1.39")
    assert l/2+l*co("1.238")+l*co("1.285")>F("1.08")
    assert (F("1.08")-F(".145"))**2+(F("1.39")-F(".92"))**2>1
    assert l*(si(".867")+si(".724")+si("2.523"))-h*SI(".068")>F("1.89")
    assert f(900000)>0
    print("PASS scalar inequalities. Six-face attraction >=",str(F(six,Q)),
          "=",f"{six//Q}.{six%Q:06d}",flush=True)


def main():
    if len(sys.argv)>1:
        raise SystemExit("Usage: python verify_pores.py")
    scalar()
    cover(4)
    cover(3,"share")
    cover(3,"wide")
    cover(2,"share")
    print("PASS all local inequalities and complete covers")


if __name__ == "__main__":
    main()
