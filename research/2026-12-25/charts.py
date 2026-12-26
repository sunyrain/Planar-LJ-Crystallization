"""Rational bounds and finite examples for Part XV.

Run with assertions enabled. The estimates carried over from Part XIV are
checked in holes.py. These programs do not check the full analytic argument.
"""
from fractions import Fraction as F
from math import isqrt
from metric import directions, tail, L, U, A, J
from intrinsic import up

if not __debug__:
    raise RuntimeError("This certificate requires Python assertions.")


def transfer(R=60):
    # Only a g step needs to be replaced by two directions. In the
    # (f,g) rectangle all g steps are taken first.
    mass = extra = F(0)
    for j,k,s in directions(R):
        w = sum(F(abs(d*d-s),3*s) for d in (2*j+k,j+2*k,k-j))
        change = F(".045")*k+F(".136")
        if k==1:
            r = F(isqrt(s*10**12),10**6)
            change = A*w*8/r
        if k==0:
            change = F(0)
        m = min(k,max(0,-j))
        mass += (w+change)/s**3
        extra += m*(m+2)*(w+change)/s**3
    # The large rectangle uses e then f, hence m=0 there.
    mass += F(5,3)*tail(R,6)+(F(".045")*J+F(".136")/R)*tail(R,5)
    for u,limit in [(F(".01005"),F(".248")),(F(".0202"),F(".461"))]:
        charge = F("25.48")*(u*extra+F(".00477")*mass)
        assert charge<limit
        print("vertical transfer upper millionths",up(charge,10**6))
    cost = U*(sum(F(1,i**5) for i in range(2,21))+F(1,4*20**4))
    assert cost<F(".04")
    print("horizontal tilt upper millionths",up(cost,10**6))


def remote():
    R = 4096
    w = F(1,R)
    # Box [-4R,4R] x [0,4R], also starting 3R farther out for
    # the disk at a deep point (only width 3R and height 6R needed).
    assert 8*F("1.02")<12
    assert 9*F("1.02")<12
    assert J*F("2.5")+2*w<3 and 3*F(".866")>F("2.5")+2*w
    assert 2+J*F("1.72")+2*w<4
    assert 2*F(".866")>F("1.72")+2*w
    assert J*F("3.44")+3*w<4
    assert F(".9655")**2 < 1-F(5,3)*F(".0404")
    assert (24/F(".855")+w)**2<800
    mark = 800*50*F(4,3)*w*w
    B = (500*1320+336*3400)*F(8,7)*w**3
    M = mark+(500*250+336*630)*F(8,7)*w**3
    N = mark+(500*450+336*1130)*F(4,3)*w*w
    assert B<F(".001") and M<F(".004") and N<F(".052") and mark<F(".004")
    print("distant losses B,M,N,N' upper millionths",
          [up(v,10**6) for v in (B,M,N,mark)])


def budgets():
    # Reuse the stress, mean, variance and horizontal transfer of p. 269.
    for wide in [False,True]:
        if wide:
            stress = ("21.878",".561","2.216")
            mean = ("11.060",".039",".039")
            var = ("29.161",".059",".059")
            hm,hn = F(".153"),F(".461")
            u,c,price,net = map(F,(".0202",".985",".458",".660"))
            B,M,N = map(F,("3.94",".078",".264"))
            gamma,rho,kappa = map(F,(".007",".066","3.9"))
        else:
            stress = ("19.031",".499","2.126")
            mean = ("9.216",".019",".019")
            var = ("26.606",".050",".050")
            hm,hn = F(".076"),F(".248")
            u,c,price,net = map(F,(".01005",".95",".230",".995"))
            B,M,N = map(F,("7.56",".162",".347"))
            gamma,rho,kappa = map(F,(".05",".049","7.5"))
        a,b,d = [sum(map(F,g)) for g in zip(stress,mean,var)]
        assert (70-a)/2-F(".001")>=B
        assert (F(".996")-F(".020")-b-hm)/2-F(".004")>=M
        assert (F("3.984")-F(".040")-d-hn)/4-F(".028")>=N
        assert F("1.992")/2-F(".004")>=N
        assert F(".004")+F("12.74")*F("1.76")*u < price
        assert 2*L-U**2/27>F("2.08")
        assert price+2*U*(c**-6-1)<net
        assert 2*(2*L/64-U**2/4096)>F(".04")
        assert M-F(".107")*net>=gamma
        assert N-F(".597")*net/2>=rho and B>=kappa
        print("test",("II" if wide else "I"),"PASS",
              "gamma",gamma,"rho",rho,"kappa",kappa)
    # A near pair fits inside the triangle-additivity test along
    # the word for its step, including its two possible endpoints.
    assert 1+F("1.02")*(2/F(".95")+F(2,4096))<4


def example():
    # One upward and one downward ramp. The plateaux differ by one
    # lattice spacing in the upper crystal. Distortions use 128/127
    # and 128/129 when physical coordinates are recovered from labels.
    R = 16384
    assert F(128,129)>F(".99") and F(128,127)<F("1.01")
    assert F(128,127)-1>F(".0055")
    assert 2*R*F(".866")>R and 3*R>128
    # Full top row between the two channels. The index change differs
    # from the bottom row by one across each ramp, with opposite signs.
    def h(x):
        return min(F(1),max(F(0),F(4*R+64-abs(x),128)))
    def index(x):
        return x-h(x)
    a,b,c = -6*R,0,6*R
    assert index(b)-index(a)==b-a-1
    assert index(c)-index(b)==c-b+1
    assert index(c)-index(a)==c-a
    for i in range(R//10):
        left,right,m = -6*R-4*i,-2*R+4*i,3*R+4*i
        assert m%2==0 and 2*R+1<m<5*R-1
        assert -8*R+2<left<-5*R-2 and -3*R+2<right<0
        assert index(right)-index(left)==right-left-1
    assert 4-F(1,2)>2*F("1.01") and F(".95")**2*3>F(128,127)**2
    print("opposite loop increments and local length ratios PASS")


if __name__=="__main__":
    transfer()
    remote()
    budgets()
    example()
