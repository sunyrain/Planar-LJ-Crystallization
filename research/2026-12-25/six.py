"""Part XXV. Arithmetic and unit boundary words at deficit six.

Run with assertions enabled. The geometric reductions are in the paper.
"""
from fractions import Fraction as F
from itertools import accumulate, product
from math import isqrt
from intrinsic import coshi
from five import a, b, U, pi, attraction

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

S = ((2,0),(1,1),(-1,1),(-2,0),(-1,-1),(1,-1))
T = 10**6


def corners():
    c,d = F(".90"),F("1.31")
    assert 2*a*a>d*d and 3*b<4
    assert 2*b*b*(1-coshi(74)) < d*d  # equal longest incident sides
    x = F(".86")
    assert 1-x*x/2+x**4/24 < d/2
    assert (a*a+d*d)/2-b*b/4-(d*d-a*a)**2/4 > c*c
    assert b**4/(6*c)<F(".28") and (1+b*b-d*d)/(2*a*6*c)<F(".06")
    q = 6*F(".28")**2+3*F(".24")**2+2*F(".18")**2
    assert U*q < F(".31")**2 and 2*pi/3-2*x > F(".37")
    assert 4-3*b > b*coshi(47) and 2*(47+32)<180
    assert (4-2*b)**2+d*d>4*b*b
    print("Interior quadrilateral corner: available < .31, required > .37.")


def four_steps():
    # Two chords of (1+x)^8 and two quadratic lower bounds.
    c,x,h = F(".0155"),F(".05"),F("21.6")
    assert h==36*F(".60")
    assert (1+x)**8 < 1+10*x and b**8 < 1+11*(b-1)
    assert (1-10*c)**2 < 4*(h-10)*c
    assert h*x*x > (x-c)*(1+11*x) and 2*(h-11)*x>1-11*c
    t = F(".775")/2
    assert 2*a*(t*t/2-t**4/24) > F(".14") == F(".60")*U+4*c
    q = F(".193")**2+F(".322")**2
    assert 4*q*U < (pi/3-F(".775"))**2
    assert 3*q*U < (74*pi/180-F(".775"))**2
    assert 5*q*U < F(".31")**2 and 5*pi/3-F(".31")>F("3.142")
    print("Four-edge rim: total projection loss < .14, turns < .775.")


def squared(word):
    x,y = map(sum,zip(*(S[j%6] for j in word)))
    assert (x*x+3*y*y)%4==0
    return (x*x+3*y*y)//4


def pentagon():
    # The straight part consists of 5-e steps. Test the squared length of
    # its difference from the period against the complementary pentagon arc.
    for e,expected in [(1,{1}),(2,{3,7,9}),(3,{4})]:
        size = 5-e
        gaps = {squared([0]*4+[j+3]*size) for j in range(6)}
        turns = [u for u in product((0,1),repeat=size)
                 if u.count(0) <= (e==2)]
        arcs = {squared(accumulate(u,initial=0)) for u in turns}
        assert arcs==expected
        assert gaps & arcs == ({4} if e==3 else set())
        print("Rim contacts",e,"squared lengths",sorted(gaps),sorted(arcs))


def words():
    cases = []
    for v in product(range(6),repeat=6):
        if any((v[i]-v[i-1])%6 not in (4,5,0,1) for i in range(6)):
            continue
        if tuple(map(sum,zip(*(S[j] for j in v))))!=(8,0):
            continue
        assert set(v)=={0,1,5}
        name = ''.join("EU...D"[j] for j in v)
        label = min(name[i:]+name[:i] for i in range(6))
        # Count sites of each incomplete layer below the developed walk.
        y = list(accumulate((S[j][1] for j in v),initial=0))
        h = [v0-min(y) for v0 in y[:-1]]
        assert max(h)<=2
        under = sum(h[j]==h[j-1]==2 for j in range(6))
        cases.append((label,h.count(1)+under,h.count(2)))
    assert len(cases)==27
    assert set(cases)=={("DDEEUU",2,1),("DDEUEU",3,1),("DDEUUE",3,2),
                        ("DEDEUU",3,1),("DEUDEU",2,0)}
    print("Six-step walks",len(cases),sorted(set(cases)))


def score(x,y):
    # Distances in thousandths. The pair is known to be beyond 1.31.
    # Round 10^6 u(2-u) upwards for u=1.061/r^6.
    d = max(1310**2,x*x+y*y)
    c = 1061*10**15
    assert c<d**3
    return (T*c*(2*d**3-c)+d**6-1)//d**6


def row(g):
    # Bracketing sites on each side, with a gap of at least .93.
    return max(sum(score(930*j+x,g)+score(930*(j+1)-x-5,g)
                   for j in range(8)) for x in range(0,465,5))


def facing(x):
    # Bracketing sites P,Q in the first row under the pentagon.
    D = isqrt(1310**2-(x+1)**2)
    assert D>=1192
    return 2*score(0,0)+sum(
        score(930*j+x,D-(144 if j==1 else 288))+
        score(930*(j+1)-x-1,D-288) for j in range(1,8))


def disk_tail(r):
    radius = F(".45")
    assert 2*radius<a
    return F("1.061")/(radius**2*(r-radius)**4)


def rows():
    assert a*a-F(".144")**2 > F(".93")**2
    assert 4*(F(".744")+F(".122"))**2 < 3
    x = pi*74/180-F(".16")
    assert a*(x-x**3/6+x**5/120-x**7/5040)>F(".85")
    assert F(".85")-F(".288")>F(".5")
    x = F("3.141593")/3+F(".222")
    assert a*(1-x*x/2+x**4/24-x**6/720)>F(".28")
    x = pi/3-F(".222")
    assert a*(x-x**3/6)-b > -F(".4")
    assert b-F(".28")<F(".93") and b/2<F(".542")
    assert 8*930>6900 and 500+10*744>6900
    assert disk_tail(F("6.90"))<F(".004")
    leaf = sum(row(500+i*744) for i in range(10))
    top = max(facing(x) for x in range(542))
    rest = sum(row(904+i*744) for i in range(1,10))
    assert (leaf,top,rest)==(2189125,989961,266665)
    print("Row upper bounds in millionths: leaf, facing, rest",leaf,top,rest)


def second_layer():
    assert F(".083")**2*(F("1.30")**2+2*F(".82")**2)<F(".145")**2
    assert F(".222")+2*F(".145")==F(".512")
    assert F(".083")**2+b*F(".512")**2 < F(".54")**2
    total,count = F(0),0
    for i in range(2,10):
        for h in range(-16,17):
            d = h*h+3*i*i
            if (h-i)%2 or not 16 < d <= 256:
                continue
            u = min(abs(h-8*t) for t in range(-3,4))
            assert u<=4
            n = max(i,(u+i)//2)
            r = F(isqrt(d*T*T),2*T)
            D = r-F(".79")-(n-2)*F(".144" if i==2 else ".122")
            assert D>0
            total += attraction(D)
            count += 1
    assert 4*F(".122")**2 < 3*F(".141")**2
    assert F(".859")*8-F(".546")>F("6.32")
    assert 8-F(".79")-F(".144")>F("6.32")
    tail = disk_tail(F("6.32"))
    print("Second layer terms",count,"upper millionths",int(total*T)+1,
          "tail",int(tail*T)+1)
    assert count==93 and total*T < 453410 and tail*T < 4414
    assert total+tail < F(".465")


def deletion():
    assert 4-2*b==F("1.834")
    assert score(1834,0)+score(2000,0)+1060<89000
    assert 2*1005000+116000+score(1834,0)+1060<2185000
    assert attraction(F("1.625"))<F(".116")
    assert attraction(F("1.87"))<F(".05")
    assert 116+2*50==216
    rate = F("3.38159")
    extra = F(".01577")  # Section 370 for m=5.
    assert 1+F("2.189125")+F(".004")<F("3.194")
    assert 2*F("1.005")+F(".089")+F(".989961")+F(".266665")+F(".004")<F("3.36")
    high = F("2.185")+F(".216")+F(".465")
    for k,cost,m in [(1,F("3.194"),4),(1,F("3.36"),5),
                     (2,2*F("2.782")+F("1.005"),4),
                     (1,high,5),(2,2*high+F("1.005"),5)]:
        margin = k*rate-cost
        gap = margin+(m-4)*extra
        assert margin>F(".021") and gap>F(".037")
        print("Delete",k,"new m",m,"saving and gap (millionths)",
              margin*T,gap*T)
    assert F("6.756342")-2*F(".445")-U<F("5.737")
    assert F("6.756342")-3*F(".445")<F("5.422")
    assert F("6.756342")-4*F(".445")<F("4.977")
    assert 7*F(".445")>F("3.017")


if __name__=="__main__":
    corners()
    four_steps()
    pentagon()
    words()
    rows()
    second_layer()
    deletion()
