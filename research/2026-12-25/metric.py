"""Rational checks for the local displacement test in Part IX.

Use with the earlier row and lattice estimates in layers.py and surface.py.
The strip arguments, the matching construction and the reductions to these
scalar bounds are in the paper. Run with Python assertions enabled."""
from fractions import Fraction as F
from math import isqrt

if not __debug__:
    raise RuntimeError("This certificate requires Python assertions.")

L, U = F("1.06091"), F("1.061")
b = F(".866")
A = F(".00548")
G = F(".008")
delta = F(".0055")
D = F(".00552")
J = F("1.155")
pi = F(22, 7)
mu = F(".007")


def directions(R):
    # j horizontal steps plus k steps (.5,b). Each pair of opposites once.
    for k in range(2*R+1):
        for j in range(-2*R, 2*R+1):
            s = j*j+j*k+k*k
            if 1 < s <= R*R and (k or j > 0):
                yield j, k, s


def tail(R, p):
    # Sum of r^-p over one of each pair of lattice vectors, r>R.
    return pi/b*(1+F(1,R))**p/((p-2)*(R-1)**(p-2))


def layers(j, k):
    # Fraction of time on triangles with horizontal side at depth l.
    # Only for nonaxial chords going down.
    times = sorted(set(F(i,d) for d in (k,abs(j),abs(j+k)) for i in range(d+1)))
    w = [F(0)]*(k+1)
    for x,y in zip(times,times[1:]):
        u = (x+y)/2
        l = k*u//1
        w[l+int((j*u)%1+(k*u)%1>1)] += y-x
    assert w == w[::-1] and sum(w)==1
    return w


def reference():
    from layers import TRIAL
    res = 6*78*F(".00000117")+F(20, 3*32**3)
    assert F(sum(TRIAL), 10**15)+res/78 < A
    assert F(max(TRIAL), 10**15)+F(".00000117") < F(".00466")
    # First moment of the excess gaps, using the same row-stress bounds.
    n = 128
    forcing = sum(F(70*k*(k-1)*(k-2), 6*k**6) for k in range(2,n+1))
    forcing += F(70, 12*n**2)
    shift = 600*(sum(F(1,k**4) for k in range(2,n+1))+F(1,3*n**3))
    assert forcing+shift*A < 78*G
    assert A < delta and A/b < mu
    assert J*b > 1 and b**2 < F(3,4) < F(".86603")**2
    assert F(".86603")+F(".00466") < F(".871")
    assert F(".00466")*(F(".86603")+F(".00466")/2) < F(".00406")
    assert A*(F(".86603")+F(".00466")/2) < F(".00477")
    assert F(".25")+F(".871")**2 < F("1.006")**2
    assert 12*U < F("12.74")
    assert 14*U < 8*27
    assert 4*(42*L**2/F("1.006")**16-24*L/F("1.006")**10) > 75
    assert 120*F("1.006")**6 < 336*L
    assert 1-J*delta > F(".9936")
    assert 96*U*(1+mu)**4/F(".9936")**10 < 112
    assert delta+delta**2/2 < D
    assert J*delta+F(".00466")/b < F(".013")
    assert F("12.74")+112*(F(".013")+F(".75")*F(".013")**2) < F("14.3")
    # Extra starts at each rank use the derivative estimate in Section 48.
    assert A*F("3.60") < F(".020")
    print("reference profile, first moment and Taylor ranges PASS")


def stress(R):
    # Horizontal stress in the undeformed bulk is zero. At rank i the flat
    # boundary removes the weights on horizontal sides at levels above i
    # in the list of downward chords (offset l>i).
    B = [F(0)]*(2*R+1)
    err = moment = F(0)
    for j,k,s in directions(R):
        if not k:
            continue
        a = j*(j+k)
        r = F(isqrt(s*10**12),10**6)
        if a:
            w = layers(j,k)
            c = 12*L*(1-L/s**3)/s**4
            left = F(1)
            for i in range(k):
                left -= w[i]
                B[i] -= a*c*left
            err += 12*(U-L)*abs(a)*k/s**4
            moment += F("12.74")*abs(a)*k*(k-1)/(2*s**4)
        z = F("12.74")/s**3*k*(F("1.18")*k/s+(8/r+4/b)*abs(a)/s)
        err += z*A
        moment += z*(G+k*A)
    # Use k <= r/b, |a| <= s for omitted directions.
    base = F("12.74")/b
    fac = F("1.18")/(b*R)+F(8,R)+4/b
    err += base*(1+A*fac)*tail(R,5)
    moment += base*(tail(R,4)/(2*b)+fac*(G*tail(R,5)+A*tail(R,4)/b))
    value = sum(map(abs,B))
    assert value < F(".207") and err < F(".09")
    assert value+err < F(".285") and moment < F(".71")
    print("stress and first moment PASS", int((value+err)*10**6)+1,
          int(moment*10**6)+1, "millionths, upper")


def transfer():
    # Coefficient represents q E q on a reference unit triangle. Use the
    # sixfold average 2/(3b) for |j| and k, for each shell separately.
    assert 3*(1+mu)**4 < F("1.76")**2
    assert 12*(1+mu)**2 < F("3.6")**2
    assert (2+mu)**2/(4*b) < F("1.18")
    assert F("1.76")*4*A/b < F(".045")
    assert (F("1.76")*8+F("3.6")*(2+mu))*A*J < F(".136")
    assert F("1.76")+3*F(".136") < F("2.2")
    assert 3*F(".045")*J < F(".17")
    assert (2*F("12.74")*D*
            (J*F(2,3)*(F("2.2")*F(".402")+F(".17")*F(".856"))
             +2*(F("2.2")*F(".188")+F(".17")*F(".402"))) < F(".248"))
    # Translated triangle squares. There is one horizontal and two
    # diagonal edges, at most one failed test of each orientation.
    m, a = F(".00406"), F(".00477")
    lost = D**2+2*(D+m)**2+4*(D+m)*a
    assert lost*(J+1/F("1.732"))+(D+m)**2/F("1.732") < F(".00075")
    assert lost+2*(D+m)**2 < F(".00075")
    print("coefficient variation and triangle transfer PASS")


def variance(R):
    assert R == 42
    assert 2*J*R*mu < 1  # distinct flat crossing times retain their order
    # Sum upper bounds for the variance of the number of crossings.
    # At flat times t_i the weights are min(t_i,t_j)*(1-max(t_i,t_j)).
    z = w = zv = wv = F(0)
    p4 = F(0)
    for j,k,s in directions(R):
        p4 += F(1,s**2)
        steps = (k,abs(j),abs(j+k))
        times = sorted((F(i,d),mu/d) for d in steps for i in range(1,d))
        total = prefix = leak = F(0)
        for t, width in times:
            total += (2*prefix+t+width)*(1-t+width)
            prefix += t+width
            leak += 2*width
        z += total/s**3
        w += leak/s**3
        rr = F(isqrt(s*10**10)+1,10**5)
        zv += total*rr/s**3
        wv += leak*rr/s**3
    assert p4+tail(R,4) < F(".856")
    assert F(".856")*F(".188") < F(".402")**2
    n = F("4.85")
    assert (2*(1+mu)+pi*(1+mu)**2/R)/(b/2) < n
    # The rank-one jump calculation, common to all crossed edges.
    assert F("2.31")**2 > F(16,3)
    assert F("1.64")**2 > F(8,3)
    assert (F("2.31")+F(".014")*F("1.64"))**2 < F("5.7")*F(".987")**2
    v = F("5.7")*(2*z+n*n/2*tail(R,4))
    v1 = F("5.7")*(2*zv+n*n/2*tail(R,3))
    q = F(".188")+w+n*tail(R,5)
    q1 = F(".402")+wv+n*tail(R,4)
    assert v < F("2.07") and v1 < F("13.5")
    assert q < F(".191") and q1 < F(".413")
    print("mean and variance PASS", [int(x*10**6)+1 for x in (q,q1,v,v1)],
          "millionths, upper")


def trace():
    # Angles along the straight interpolation in squared side lengths.
    x,y = 1-delta,F("1.006")
    cos = (2*y**2-x**2)/(2*x**2)
    fac = (1+(y**2-x**2)/x**2)/2
    assert 1+2*fac**2 < F("1.5")**2*x**4*(1-cos**2)
    assert 1/x**2+y**2*F("1.5")**2 < F("1.85")**2
    angle = F(".0056")
    assert delta/(1-delta) < angle
    assert F(".25")+F(".871")*2*angle/6 < F(".26")
    assert (1+delta)/2 < F(".51")
    assert 2/(2-delta)**2 < F(".51")
    assert 2*F("1.5")**2*2 == 9 and 4*F("1.5")**2*4 == 36
    assert F(".51")+F(".26")*36+6*F("1.85")+F(".51")*9 < 27
    H, M1 = F(".285"), F(".71")
    # Two substitutions, with the virtual fourth vertex frozen at a hole,
    # three summations by parts, and the translated triangle offset.
    err = 4*H*delta+(H+M1)*(delta+angle)
    err += (F(".871")*(H+M1)+H*A)*angle
    assert 2*(err+27*H*F(".00075")) < F(".057")
    print("horizontal rotation trace PASS")


def charts():
    R, test = 53, 64
    s = 1-delta
    small = F(".0064")
    a, c, rho = F("1.055"), F("1.36"), s/2
    d0 = R-1
    # The physical test implies unique short assignments and separation.
    assert R*s > d0 and 2*delta*test/s < s
    assert 1+3*delta < test and 3*delta+2*delta < 1
    assert 2*delta*(R+2)+delta*test/s < 1
    assert (R+3)*(1+delta) < test
    assert (J*R+1)*(1+delta)+delta < test
    assert J*delta < small
    assert (1+small)**2 < 3*s**2
    q = F("1.014")
    assert q*(1-small) > 1 and q > 1+small
    assert 1+delta < q
    assert (1+delta)*J*q**2*R+delta < test  # shared short/long pair
    # Completed half disk and horizontal-first words.
    cap = F("1.25")
    assert J*(a+F(1,d0)) < cap
    assert cap*(1+(1+J)*delta) < F("1.30")
    assert 1+(1+mu)/R < a
    assert q**2 < a
    assert small*(1+q**2)*(1+J) < F(".031")
    assert F("1.30")*F("1.03") < c
    assert F("1.30")*q < c
    step = F(".012")+F(1,d0)
    assert step < F(".032")
    assert F(".012")*(b-delta) > F(".008")
    assert 1+step*(1+delta)+F(".008") < F("1.041")
    assert F("1.041")*small < F(".008")
    assert F("1.041")+F(1,d0) < a*F("1.03")
    assert F("1.041")+step < a*F("1.03")
    # Count ordered pairs with one endpoint within c times their
    # distance from a fixed mark, by integration over two disjoint disks.
    h = (2*c+1)*rho
    count = ((1+2*rho/d0)**4/rho**4
             * (c*c/2+4*c*h/(3*d0)+h**2/d0**2))
    assert count < 18
    assert 2*3*F("2.122")*18/d0**2 < F(".085")
    # A missing longer step has its own reserved frozen allowance.
    assert F("12.74")*F("1.76")*(D+F(".00406")) < 1
    assert 2*L/(1+mu)**6-U**2/27 > 1
    print("local charts and unpaid physical pairs PASS")


def facing():
    t = F(".0047")
    assert t*J < delta
    assert J*F("1.99")/(1-delta) < 3
    assert F(".99")+2*t < 1
    assert t*(1+J*64/(1-delta)) < F(".5")
    # d^2+1-2bd < (d-.75-t)^2 for d >= 2.
    a = F(".75")+t
    assert b > a and 4*(b-a) > 1-a*a
    assert 83*F(".75") > 64-2
    assert (1+t)*83+2 < 86
    assert 2*(1+172/F(".855"))**2 < 84000
    assert F(".00466") < t and A < 2*t
    print("short pairs and facing gaps PASS")


def rank_examples():
    # Finite checks of the rank charging rule, independent of the old
    # occupied-column ranks in terraces.py. In axial coordinates the period
    # is J0 e + K f with J0=P-K/2. Use three arbitrary rows, then full rows.
    from itertools import product
    count = links = ends = 0
    for J0 in range(1,5):
        for K in (0,-2,-4):
            if J0+K//2 < 1:
                continue
            for bits in product((0,1), repeat=3*J0):
                def at(j,k):
                    q, j = divmod(j,J0)
                    k -= q*K
                    return bits[3*j+k] if 0 <= k < 3 else int(k >= 3)

                def rank(j,k):
                    n = 0
                    while at(j,k-n-1):
                        n += 1
                    return n

                C = E = N = V = 0
                rows, weights = [0]*7, [1,-3,4,-1,2,0,0]
                charged = {}
                direct = parts = 0

                def w(j,k):
                    q,j = divmod(j,J0)
                    k -= q*K
                    return (k+2*j-3) if k < 6 and at(j+1,k) else 0

                for j in range(J0):
                    for k in range(14):
                        if not at(j,k):
                            continue
                        n = rank(j,k)
                        C += 1-at(j-1,k)
                        E += 1-at(j+1,k)
                        N += 1-at(j,k+1)
                        V += 1-at(j,k-1)
                        if n < len(rows):
                            rows[n] += 1
                            direct += weights[n]*w(j,k)
                        upper = w(j,k+1) if at(j,k+1) else 0
                        parts += sum(weights[:n+1])*(w(j,k)-upper)
                        if not at(j+1,k):
                            continue
                        m = rank(j+1,k)
                        if m == n:
                            continue
                        # Oriented hole one step past the shorter chain.
                        left = int(m > n)
                        u,v = j+left,k-min(m,n)-1
                        side = 1-2*left
                        assert at(u,v) and not at(u+side,v)
                        turn,u = divmod(u,J0)
                        key = (u,v-turn*K,side)
                        a,seen = charged.setdefault(key,(abs(m-n),set()))
                        assert a == abs(m-n) and min(m,n) not in seen
                        seen.add(min(m,n))
                        links += 1
                assert C-E == -K and V-N == J0
                assert len(charged) <= C+E
                assert J0+N == rows[0] >= rows[-1] == J0
                assert rows == sorted(rows,reverse=True)
                assert parts == direct
                ends += len(charged)
                count += 1
    print("rank examples PASS", count, "strips,", links,
          "unequal-rank links,", ends, "oriented charges (examples only)")


def detached():
    # Sections 154-156. Use the short Gabriel graph estimate from
    # Lemma 2 of the joint paper. Each boundary side sees just one face.
    s, edge = F(".855"), F("1.31")
    r, B = s/2, 5-s
    assert 4*(5-edge/2) > 13*edge
    x = F(".22")
    assert x-x**3/6 > s/B and pi+2*x < F("3.6")

    def attraction(length, angle):
        scale = F("2.122")*angle/(F("3.14")**2*r**4)
        return scale*((length+s)/(3*B**3)+(s*length+pi*r**2)/(4*B**4))

    budget = F(".445")
    assert attraction(edge,F("3.6")) < F(".269") < F(4,5)*budget*F(11,14)
    assert attraction(0,2*pi) < F(".182") < F(4,5)*budget*3
    assert edge < 2 and budget/5 == F(".089")
    print("detached components and cross attraction PASS")


def total():
    # Doubled change, measured from the exact rank-profile energy.
    quadratic = 112*F(".191")+F("14.3")*F("2.07")
    loss = F(".00075")*(112*F(".413")+F("14.3")*F("13.5"))
    loss += F(".248")+F(".057")+F(".085")
    assert 75-quadratic-2*27*F(".285") > 7
    assert loss < F(".570"), loss
    assert F(".498")-F(".570")/2-F(".020") > F(".19")
    assert F(".996")-F(".570")/2-F(".020") > F(".69")
    assert F(".38")/F(".867") > F(".438")
    print("strip comparison and facet PASS", loss, "doubled error")


if __name__ == "__main__":
    reference()
    stress(16)
    transfer()
    variance(42)
    trace()
    charts()
    facing()
    rank_examples()
    detached()
    total()
