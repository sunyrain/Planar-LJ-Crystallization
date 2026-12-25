"""Rational checks for Parts X and XI of the independent surface paper.

Use with layers.py and surface.py. The finite checks below concern constants,
lattice directions and the local cases. They do not replace the compactness,
force, density or gluing arguments, or the cited bounds of the joint paper.
"""
from fractions import Fraction as F
from itertools import product
from math import isqrt
from surface import B, PI, iv

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

lo, hi = F("1.06091"), F("1.061")
spacing = F(".855")
rho = spacing/2
d = F(".0055")
radius = F(21, 8)
norm = F("1.155")
pi_lower = F("3.14")


def constants():
    assert PI.inside("3.14", "3.143")
    assert 3*F(".59")**2 > 1
    assert lo > 25*F(".59")**6
    assert 25*(25-F(118,5)) > 1
    assert lo > F("2.7157")*spacing**6
    assert hi < F("1.010")**6 and 2*hi < F("1.134")**6
    assert 3*lo > F("3.18") and hi*F("6.376")/2 < F("3.4")

    # D in row units was enclosed in layers.py. Convert to physical depth.
    k = iv(".00128728035",".00128728036")*B**7
    assert k.inside(".00047031362", ".00047031364")
    assert (k/128).inside(".0000036743251", ".0000036743253")
    print("depth coefficient", k, "band half-width coefficient", k/128)
    # Explicit primitive test w = C*(1-(1+s)^-3), f=12AC.
    # Energies in units of A*C^2/b. Derivative cutoff by a linear return
    # at distance M has squared derivative error of order 1/M.
    linear = 12*(F(1,4)-F(1,7))
    quadratic = F(9,14)
    assert linear == 2*quadratic
    for M in (2,8,32,128,512):
        # On [M,2M] the return slope is -w(M)/M. Compare with w'.
        h = 1-F(1,(1+M)**3)
        jump = F(1,(1+M)**3)-F(1,(1+2*M)**3)
        error = h*h/M+2*h*jump/M+F(9,7*(1+M)**7)
        assert 0 < error <= F(2,M)
    print("separation, attraction radii and scalar variation PASS")


def shell(n):
    # 4 n = (2i+j)^2 + 3j^2. Count all directions, including opposites.
    points = set()
    m = isqrt(4*n//3)
    for j in range(-m,m+1):
        x = isqrt(4*n-3*j*j)
        if x*x+3*j*j == 4*n and (x-j)%2 == 0:
            for y in {x,-x}:
                points.add(((y-j)//2,j))
    return points


def directions():
    assert [len(shell(i)) for i in range(1,8)] == [6,0,6,6,0,0,12]
    assert all((i*i+i*j+j*j)%2 for i,j in ((1,0),(0,1),(1,1)))
    for s in (1,3):
        base = shell(s)
        for m in range(13):
            assert shell(s*4**m) == {(i*2**m,j*2**m) for i,j in base}
    assert len(shell(49)) == 18  # the horizontal length seven allows a turn
    print("parity, 26 dyadic shells and a multiple-orientation shell PASS")


def end_forces():
    assert 3*norm**2 > 4
    assert 7*(1-d)**2 > radius**2 and 4*d < spacing
    # A nominal direction recovered using the horizontal neighbour of an
    # upper atom is unambiguous. The two outer offsets have length sqrt(3).
    assert F("1.733")**2 > 3
    assert F("1.733")+d+F(".10") < radius
    assert F(".10")+3*d < 1
    assert F(".90")+2*d < 1
    assert F("1.733")*d < F(".01")
    # Tail energy, using disk integration for the term past the cutoff.
    far = radius-rho
    energy = 6*(2*hi)*(F(1,27)+F(1,64))/(1-d)**6+hi/(rho**2*far**4)
    assert energy < F(".943")

    def repulsion(alpha,r):
        return 12*alpha*(alpha-r**6)/r**13

    # Positive decreasing convex on the tested interval, increasing in alpha.
    assert (1+d)**6 < lo
    assert 13*lo > 7*(1+d)**6 and 13*14*lo > 7*8*(1+d)**6
    assert repulsion(hi,1-d) < F("1.28")
    assert 2*repulsion(lo,1+d/2) > F("1.088")
    force = F("1.088")*(1-norm*d)/(1+d)-2*F("1.28")*norm*d/(1-d)
    assert force > F("1.058")

    # After taking e and f as the two directions, n.p = i+j.
    attraction = F(0)
    for s, upper in ((3,F("1.733")),(4,F(2))):
        assert upper**2 >= s
        factor = 12*hi*(1-lo/((1+d)**6*s**3))/((1-d)**8*s**4)
        for i,j in shell(s):
            attraction += factor*max(0,i+j+norm*d*upper)
    assert attraction < F(".845")
    outer = 2*norm*F("12.74")/(5*pi_lower*rho**2*far**5)
    assert 12*hi < F("12.74") and outer < F(".201")
    assert F("1.058")-F(".845")-F(".201") > norm*F(".01")
    print("end estimates PASS, millionths: unit force lower bound",
          int(force*10**6), "opposing upper bounds",
          int(attraction*10**6)+1, int(outer*10**6)+1,
          "energy upper", int(energy*10**6)+1)


def end_cases():
    # All six directions in cyclic order. The upper neighbours at an
    # upper end occur together. If present, both outer upper steps also
    # exist. Use only the two adjacent pairs containing a horizontal step.
    counts = [0]*3
    for adj in product((False,True),repeat=6):
        if (adj[0] and adj[3]) or adj[1] != adj[2]:
            continue
        if sum(adj) <= 2:
            counts[0] += 1
            continue
        if any(adj[i] and adj[j] and not adj[(i+3)%6] and not adj[(j+3)%6]
               for i in (0,3) for j in ((i+1)%6,(i-1)%6)):
            counts[1] += 1
            continue
        assert adj[1] and adj[2]
        assert (not adj[3] and adj[4]) or (not adj[0] and adj[5])
        counts[2] += 1
    # The four nominal neighbours of -e used for insertion.
    for i,j in ((0,0),(-1,1),(-2,1),(0,-1)):
        assert (i+1,j) in shell(1)
    assert sum(counts) == 24 and min(counts) > 0
    print("upper-end direction cases PASS (delete, force, insert)", counts)


def changes():
    # V(r)=(alpha/r^6-1)^2-1.
    assert 2*F(".90")**6 > hi
    for x in (lo/F("1.01")**6,hi/F(".99")**6):
        assert (x-1)**2 < F(".02")
    assert 4*F(".98")-F("3.4") > F(".5")
    assert (1+F("3.8")/spacing)**2 < 30
    a, step = 1-d,F("1e-6")
    assert a-2*step > F(".99") and a-2*step > a*F(".994")
    assert (156*hi**2/F(".99")**6+84*hi)/F(".994")**8 < 300
    assert 8*(F(1,8)+4*a/(7*spacing)+4*a*a/(6*spacing**2))/a**8 < 15
    assert min(F(".18"),F(".5")/30,F(".01")*step-4500*step**2) > 3*F("1e-9")
    assert 1+2*F(".1") == F("1.20")
    # Circle translation of an arbitrary separated union of components.
    drift = F(".05")
    fac = 72*lo*(1-2*hi/F("1.15")**6)/(1+drift/F("1.20"))**8
    assert fac > 4 and drift**2 == F(1,400)
    assert F(1,400*5**8) > F("1e-9")
    print("simultaneous changes, step propagation and circle average PASS")


def tube_constants():
    eta = F(".0064")
    error = F("1.155")*d
    assert 3*F("1.155")**2 > 4 and error < eta
    assert F(".7")+F("1.7")*d/(1-d) < 1
    assert 2*eta*53 < F(".70") and 1-d < 1
    assert (2*d+eta)*53+d < 1-d
    assert 53*(1+eta) < 54*(1-eta) and 2*54*eta < 1
    assert F(".007")*2*F("1.155")*53 < 1
    assert F("1.014") < F("1.055")*F("1.03")
    assert F(".578")**2*3 > 1 and F("52.4")+F(".578") < 53
    assert F(".578")+53*error < 1-d
    assert F(2,3)+error*(F("52.4")+F(".578")) < 1+F(".0128")*F("52.4")
    assert 2*error < F(".0128")*(1-error)
    assert 1+2*d == F("1.011")
    assert PI.inside("3.14", "3.143")

    # For 0 < x < 1, sin(x) > x-x^3/6.
    def sine(x):
        assert 0 < x < 1
        return x-x**3/6

    assert sine(F(".0065")) > error
    delta = 1-d
    R = delta/2
    U, V = F("1.52"), F(".0128")
    assert 1+2*R*V+R < U and F("52.4")-2*R > 51
    assert F("1.36")*(51+2*R)+R < F("1.40")*51
    assert 4*hi == F("4.244")
    far = 4*hi*F("1.40")**2/(R**4*51**2)
    assert far < F(".0524")
    fixed = F(".00075")*(112*F(".413")+F("14.3")*F("13.5"))+F(".248")+F(".057")
    assert fixed == F(".4844795")
    for L, r2, outer, theta, ceiling, horiz, diag, a, c in (
        ("4.5",19,21,".231",".830",".399",".676",".010",".36"),
        ("8.1",64,67,".131",".087",".0361",".065",".19",".67"),
    ):
        L, theta = F(L), F(theta)
        assert F("1.011")**2*r2 < (L-d)**2
        assert shell(r2) and shell(outer)
        assert not any(shell(s) for s in range(r2+1,outer))
        assert L**2 < delta**2*outer
        assert sine(theta-F(".0065")) > 2*R/L
        B0 = L-2*R
        C = 4*hi/R**4*((2*V/pi_lower+V**2)/(2*B0**2)
                        +(2*U/pi_lower+2*U*V)/(3*B0**3)+U**2/(4*B0**4))
        assert C < F(ceiling)
        hc = C*(F(1,3)+2*theta/pi_lower)
        dc = C*(F(2,3)+2*theta/pi_lower)
        assert hc < F(horiz) and dc < F(diag)
        assert F(".498")-F(".020")-(fixed+F(".0524")+F(horiz))/2 > F(a)
        assert F(".996")-F(".020")-(fixed+F(".0524")+F(diag))/2 > F(c)
        print("range", L, "doubled charges in millionths (upper)",
              *(int(x*10**6)+1 for x in (C,hc,dc,far)), "strip", a,c)
    assert 2*(1+F("10.02")/spacing)**2 < 324
    assert 3*F("1.0047")+F("1.99") < F("5.01")
    assert F("4.5")-4*F(".75") < 2
    assert F("4.5")-3*F(".75") > 2


def tube_lists():
    # Frozen coordinates in adjacent directions A and B. Integer comparison
    # of successive crossing times includes both orders at a vertex.
    def sq(i,j):
        return i*i+i*j+j*j

    def vertices(m,n):
        if not n:
            return {(i,0) for i in range(m+1)} | {(i,1) for i in range(m)}
        boxes, i, j = set(), 0, 0
        while i < m and j < n:
            boxes.add((i,j))
            left, right = (i+1)*n, (j+1)*m
            if left == right and i+1 < m:
                boxes.update(((i+1,j),(i,j+1)))
            i += int(left <= right)
            j += int(right <= left)
        return {(i+a,j+b) for i,j in boxes for a,b in product((0,1),repeat=2)}

    # Include all three sectors and the horizontal and diagonal rays.
    directions = ((1,0),(0,1),(-1,1),(-1,0))
    counts = [0,0,0]
    paths = 0
    for q in range(2,53**2+1):
        for x,y in shell(q):
            if y < 0 or (y == 0 and x < 0):
                continue
            if y == 0 or x == 0 or x+y == 0:
                a,b,m,n = ((0,1,x,0) if not y else
                           (1,0,y,0) if not x else (2,3,y,0))
            elif x > 0:
                a,b,m,n = 0,1,x,y
            elif x+y > 0:
                a,b,m,n = 1,2,x+y,-x
            else:
                a,b,m,n = 2,3,y,-(x+y)
            A,D = directions[a],directions[b]
            assert (m*A[0]+n*D[0], m*A[1]+n*D[1]) == (x,y)
            assert sq(m,n) == q and m > 0 and n >= 0
            ls = vertices(m,n)
            assert (0,0) in ls and (m,n) in ls
            for i,j in ls:
                assert 0 <= i <= m and 0 <= j <= max(1,n)
                assert n or i+j <= m
                assert (i,j)==(0,0) or (i-1,j) in ls or (i,j-1) in ls
                assert 0 <= i*(2*m+n)+j*(2*n+m) <= 2*q
                assert 3*(i*n-j*m)**2 <= 4*q
                s = sq(i,j)
                assert s <= q and 3*(i+j)**2 <= 4*s
                # Compare to the other word used by transport in Section 184.
                u,v = i*A[0]+j*D[0], i*A[1]+j*D[1]
                assert v >= 0 and sq(u,v)==s and (abs(u)+v)**2 <= 4*s
            counts[a] += 1
            paths += len(ls)
    assert len(set(counts)) == 1 and min(counts)>0
    print("lists by sector", counts, "vertices with multiplicity", paths)


def arc_bound():
    # Two concentric bands. In either band a neighbour of weight w
    # claims angular half-width pi*w/C. Check all pairs of radii.
    pi_hi = F("3.143")

    def weight(a,b):
        q0,q1 = lo/b**6, hi/a**6
        return max(F(0),1-max(F(0),1-q1,q0-1)**2)

    def band(l,h,C):
        pending = [(l,h,l,h,0)]
        leaves, deepest = 0,0
        while pending:
            a,b,c,d0,level = pending.pop()
            q = pi_hi*(weight(a,b)+weight(c,d0))/C
            assert 0 <= q < 1
            majorant = max(b-c,d0-a)**2 + b*d0*(q**2-q**4/12+q**6/360)
            if majorant < spacing**2:
                leaves += 1
                deepest = max(deepest,level)
                continue
            assert level < 32
            if b-a >= d0-c:
                z = (a+b)/2
                pending.extend(((a,z,c,d0,level+1),(z,b,c,d0,level+1)))
            else:
                z = (c+d0)/2
                pending.extend(((a,b,c,z,level+1),(a,b,z,d0,level+1)))
        print("angular coverage",l,h,"budget",C,"boxes",leaves,"max depth",deepest)

    band(spacing,F("1.60"),F("7.30"))
    band(F("1.60"),F("2.20"),F("1.45"))
    assert hi/(rho**2*(F("2.20")-rho)**4) < F(".59")
    assert [len(shell(s)) for s in (1,3,4,7)] == [6,6,6,12]
    assert 3*lo*(1+F(1,27)+F(1,64)+F(2,343)) > F("3.36")
    assert F("7.30")+F("1.45")+F(".59")-F("3.36") < 6
    print("deletion per site below six PASS")


if __name__ == "__main__":
    constants()
    directions()
    end_forces()
    end_cases()
    changes()
    tube_constants()
    tube_lists()
    arc_bound()
