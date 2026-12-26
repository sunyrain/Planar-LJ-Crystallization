"""Additional rational checks for Part XIX, period four without pair tests.

Use cylinder.py for the earlier reflection and intrinsic.py for trigonometry.
Finite bounds only. The geometry, differentiation and summation are in the text.
"""
from fractions import Fraction as F
from cylinder import charge, phi, s
from intrinsic import coslo, coshi, L, U

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def mirror():
    # The flat budget with tau=.02 replaces the earlier tau=.0001.
    assert F(".914")+2*(F(".02")-F(".0001"))<F(".954")
    assert (2+F(37,3))*F(".26")**2>F(".954")
    assert 2*charge(F(".914"))>F(".954")
    assert 2*F(".914")**2>F("1.26")**2
    assert 4*(s*s-F(".63")**2)>F("1.15")**2
    assert F(".954")-2*F(".445")==F(".064")
    assert min(charge(F(".97")),charge(F("1.035")))>F(".032")
    def reflected(w):
        return phi(F("1.15")**2,w)[0]
    pair=2*reflected(4*F("1.035")**2-F(".97")**2)
    assert pair>F(".111")
    assert 4*charge(F("1.08"))>F(".477")
    intact=3*reflected(F("2.16")**2)+reflected(F("2.62")**2)
    assert intact>F(".068")
    assert F(".954")-F(".068")==2*F(".443")
    print("two and four triangles, reflected attractions floor millionths",
          int(pair*10**6),int(intact*10**6))


def mesh():
    assert F(".02")-4*F(".001326")<F(".0147")
    for R,w,nxt in [("1.31",".384","1.262"),("1.262",".281","1.162"),
                    ("1.162",".147","1.091"),("1.091",".095","1.068"),
                    ("1.068",".083","1.061"),("1.061",".079","1.06")]:
        r,x,y=map(F,(R,w,nxt))
        m=(1+r)*r**4/6
        assert x>F(".0147") and (x-F(".0147"))**2>(F(".525")*m)**2*x
        assert charge(y)>x
    l,r=F(".96"),F("1.06")
    assert charge(l)>F(".079") and (1+r)*r**4/6<F(".434")
    assert coslo(53)>1-l*l/(2*r*r) and coshi(68)<1-r*r/(2*l*l)
    assert 8*F("3.1416")/180<F(".14")
    assert r*3*F(".14")<F(".47")-F(".47")**3/6
    assert F(".47")+F(".14")+F(".06")<F(".80")
    assert F(".434")**2*F(".079")<(F(".145")*F(".855"))**2
    print("six length bounds, direction and small root PASS")


def rep(r):
    return max(F(0),12*L*(L/r**6-1)/r**7)


def forces():
    # Positive force maximum at r^6=13*alpha/7.
    assert F("1.119")**6<13*L/7
    assert 12*7*6/(13**2*F("1.119"))<F("2.67")
    def count(a,r,k,angle):
        a,r,angle=map(F,(a,r,angle))
        assert r*coshi(angle/2)<F(".45")
        assert max(x*x+y*y-2*x*y*coslo(angle/k)
                   for x in (a,r) for y in (a,r))<s*s
    count(".855","1.13",3,"133.2")
    for r,k,arc in [("1.38",4,"142"),("1.56",5,"147"),
                    ("1.64",6,"149"),("1.70",7,"150")]:
        count("1",r,k,arc)
    rho=s/2
    P=4*F("2.67")+sum(12*U/F(r)**7 for r in ("1.38","1.56","1.64"))
    P+=12*U/(5*rho*rho*(F("1.70")-rho)**5)
    assert P<F("17.3")
    assert 12*U*(U/s**6-1)/s**7<66
    assert F("17.3")+3*66<220
    print("one-sided positive radial force upper millionths", -((-10**6*P)//1))


def moving():
    d=F(".007")
    a=F(".854")
    assert (s-F(".6")*d*d)**2<s*s-d*d and s-F(".6")*d*d>a
    assert 4-3*a<F("1.44") and 4-3*(s-F(".6")*d*d)<F("1.436")
    assert 1-F("1.8")*d*d>s
    assert F(".251")*d*d<F(".004")**2 and F("1.001")*d*d<F(".008")**2
    assert s*s-F(".718")**2>F(".46")**2 and F(".46")-d>F(".45")
    assert 2*F(".45")*4>2*F(".9")
    assert 12*U*(U/a**6-1)/a**7<68
    assert 156*U**2/a**14<1700
    # Horizontal order, both sides of the point.
    tail=2*12*U/a**7*(F(1,2**7)+F(1,6*2**6))
    assert tail<1
    assert 2*68+1<=140 and F("17.3")+140*d/a+F(".25")<19
    assert rep(F(".87"))*F(".45")/F(".87")>19
    assert F(".87")-F(".004")>s
    assert F(".25")+(F(".9")*d)**2<F(".251")
    assert (F("1.8")*d)**2+1<F("1.001")
    assert F("1.8")+1/a<3
    assert 2*F("2.67")+1<7
    assert F(".145")+F(".004")<F(".15") and F(".06")+F(".008")<F(".15")
    x=F(".00037")
    cost=F("17.3")*(3*x+16*x*x)+4*220*F(".9")*x*x+2*140*3*x*x
    assert cost+F(".0005")<F(".02")
    print("arbitrary forces upper millionths",-((-10**6*cost)//1))


def curvature():
    # Bound the radial second derivative along each segment by initial pressure.
    d=F(".007")
    assert F("1.126")**6>13*U/7
    for i in range(870,1130):
        a=F(i-4,1000)
        b=F(i+1,1000)
        # The radial second derivative decreases while positive.
        assert 156*U**2/a**14-84*L/a**8 < 82+21*rep(b),i
    eta=2*F(".004")/F(".87")+F("1.8")*d
    assert eta<F(".023")
    assert F(".45")/F("1.13")>F(".39")
    for t in (F(".39"),F(1)):
        assert (t+F(".023"))**2<F("1.05")*t
    lower=F("1.05")/4*(3*82+21*19)+F(".251")*F("17.3")
    top=9*d*d*1700+F("1.001")*7
    cost=2*(lower+top)*d*d
    assert cost<F(".01778")
    assert cost+F(".004")*F(".25")+F(".001")<F(".02")
    assert 4*(F("6e-8")/F("2e-6")+14400*F("2e-6"))<F(".25")
    print("stationary upper millionths",-((-10**6*cost)//1))


if __name__=="__main__":
    mirror()
    mesh()
    forces()
    moving()
    curvature()
