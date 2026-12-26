"""Part XXVI. Two separated surfaces and a shared set of orbits.

These checks concern only scalar bounds. The two-slab comparison, the
contact construction on the cylinder and the counting arguments are
proved in the paper.
"""
from fractions import Fraction as F
from seam import w

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

D = F(".445")
rho = F("1.06")
s = F(".855")
a,b = F("1.060911"), F("1.060912")
energy = 4*F("1.288873")+F(".00001")


def kernel(lo,hi,modified=True):
    # Enclose 1-(alpha/r^6-1)^2 from below over a closed interval.
    value = 1-max((a/hi**6-1)**2,(b/lo**6-1)**2)
    if modified:
        value += 36*max(0,lo-1,1-hi)**2/hi**8-D
    return value


def contact():
    assert kernel(rho,rho) > F(".572")
    assert 2*rho*F(".17") < F(".88")**2
    assert F(".88")**2-F(".70")**2 > F(".53")**2
    assert F(".53")+F(".55") > rho
    assert rho*rho-F(".55")**2 > (rho-F(".16"))**2
    assert F(".16") < F(".17")
    assert 2**2+F(".70")**2 < (2*rho)**2
    assert rho < 2
    assert 3*F(".572")/2 == F(".858")
    print("Half-turn: three contacts give residual above .858.")


def budget():
    assert energy == F("5.155502")
    assert energy-4*D-F(".858") < F("2.518")
    assert energy-9*D-F(".858") < F(".293")
    assert energy-10*D < F(".858")
    assert energy-4*D-F("1.153295") < F("2.223")
    assert energy-8*D-F("1.153295") < F(".443") and w(F(".916"))>F(".443")
    assert energy-9*D < F("1.153295")
    rigid = 4*(F("1.2902")-D)
    assert rigid == F("3.3808")
    for m,cap in enumerate(("6.625","6.155","5.644","5.254","4.646","3.945"),4):
        base = F(".13") if m<=6 else 0
        R = energy-m*D-base
        assert 0<4*rigid*R<F(cap)**2
        print("Deficit",m,"strict upper bound on rigid comparison",cap)


def overlap():
    # The attraction of an internal pair plus its weight minus D.
    def upper(l,r):
        x,y = a/r**6,b/l**6
        return 1-max(0,x-1,1-y)**2+36*max(abs(1-l),abs(r-1))**2/l**8-D
    assert max(upper(F(i,10000),F(i+1,10000))
               for i in range(8800,13100)) < F(".58")
    assert 2*b/F("1.31")**6 < F(".58")
    assert F(".58")+2*b/F("2.69")**6+F(".00106") < F(".59")
    assert F("1.244")**2<2*F(".88")**2
    c = b/F("1.244")**6
    assert c*(2-c)+2*b/F(2)**6+F(".00106") < F(".59")
    # The modified branch uses mesh 1/100000, then 1/10000. On the longer distances
    # monotonicity gives the endpoint at 1.40.
    n = 10000
    low = min(kernel(F(i,n),F(i+1,n)) for i in range(8600,13100))
    n *= 10
    low = min(low,min(kernel(F(i,n),F(i+1,n)) for i in range(85500,86000)))
    assert b<F("1.31")**6
    assert min(low,kernel(F("1.40"),F("1.40"),False)) > F(".26")
    cost = F("3.38159")
    single = cost-3*D+F(".26")
    pair = 2*cost-F(".59")-6*D
    assert min(single,pair,F("2.31"))==2*F("1.153295")
    assert pair>2*(energy-8*D)
    assert min(single,pair)>2*(energy-9*D)
    assert 2*F(".4275")==s and 2*F(".70")==F("1.40")
    print("Shared site and pair: required doubled residual",single,pair)


if __name__=="__main__":
    contact()
    budget()
    overlap()
