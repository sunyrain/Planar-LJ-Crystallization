"""Part XVII. Full-mesh estimates and the horizontal vacancy count.
Run with assertions enabled. See also the common inventory in holes.py.
"""
from fractions import Fraction as F
from holes import inventory, directions, tail, J, U, H, mu, up

if not __debug__:
    raise RuntimeError("This certificate requires Python assertions.")

l, u = F(".98"), F("1.02")
ep = F(5,3)*(u*u-1)
a, y0, jump = F(".919"), F(".329"), F("5.94")
c = F(".9655")

def chord():
    lo,hi = F(".9657"), F("1.0332")
    assert lo**2<1-ep and hi**2>1+ep
    v,w = F(".133"), F(".124")
    assert ep*(3+F(2,3)) < v*2*(1-ep)
    assert ep*(F(3,4)+F(8,3)) < w*2*(1-ep)
    assert 1-v*v>F(".99")**2 and (1-ep)*25>(1+ep)*17
    assert (hi-lo)**2+hi**2*((v+w)**2+F(".01")**2)<F(".275")**2
    assert (1-F(19,6)*ep)/hi-2*F(".275")/3>F(".578")
    assert (1+mu)**2*y0<F(".578")**2
    assert (1+mu)**2*a<1-ep
    assert F(4,3)*(u*u-l*l)**2<F(".0092")*(1-ep)
    print("global lower ratio 0.578, nominal squared jump below 0.0092")

def total(R, data):
    C,K = F("1.62"),F("1.95")
    assert 3*C*F(".04")<F(".195")
    assert F(1,4)+F(".871")*F(".195")/6<F(".28")
    assert 2/(1+l)**2<F(".52") and u/2==F(".51")
    stress = 2*H*(F(".52")+F(".51")*4*C*C+F(".28")*9*C*C+3*C*K)
    assert stress<F("11")
    def slope(y):
        return 4*U*(1/(a*y**3)+1/(a*a*y*y)+1/(a**3*y))
    var = jump*F("2.42")*F("4.85")*slope(y0)*tail(R,4)/2
    for _,_,s,z,_ in data:
        y = max(y0,a-F(".0092")*z)
        var += F(up(2*jump*z*slope(y)/s**3,10**12),10**12)
    print("stress and variance upper millionths",up(stress,10**6),up(var,10**6))
    assert var<F("39.3")
    assert 70-F("11")-F("11.060")-F("39.3")>8

def holes(R):
    h=F(0)
    for j,k,s in directions(R):
        if j>=0:
            h+=F(max(1,j),2*s**3)
        elif j<=-k:
            h+=F(max(1,-j-k),2*s**3)
    h+=(J+F(2,R))*tail(R,5)
    # At displacement 2e a missing last endpoint requires no charge.
    assert h<F(".0875") and h-F(1,128)<F(".08")
    fee = F(".008")+F("25.48")*F("1.76")*F(".0202")
    assert fee<1 and 2*(2*F("1.06091")-U*U/27)>4
    fee+=4*U*(c**-6-1)
    assert fee<F("1.91")
    assert a*(1+mu)**2<c*c<1-ep
    p=F("1.91")
    B=(70-F("21.878")-F("11.060")-F("29.161"))/2
    M=(F(".996")-F(".020")-F(".561")-F(".153")-F(".039")-F(".059")-p*F(".080"))/2
    N=(F("3.984")-F(".040")-F("2.216")-F(".276")-F(".039")-F(".059")-p*F(".597"))/4
    assert (F("1.992")-p*F(".271"))/2>N
    assert B>F("3.9") and M>=F(".005") and N>F(".05")
    assert B-F(".001")>F("3.9") and M-F(".002")>F(".003")
    assert N-F(".026")>F(".027")
    print("horizontal count before 2e, price upper millionths",up(h,10**6),up(fee,10**6))
    print("full test B,M,N lower millionths",[-up(-x,10**6) for x in (B,M,N)])

def short():
    d=F(".048")
    # Cosines at pi/3 +/- d using alternating upper and lower bounds.
    assert (1-d*d/2+d**4/24)/2-F(".866")*(d-d**3/6) < 1-u*u/(2*l*l)
    assert (1-d*d/2)/2+F(".866")*(d-d**3/6) > 1-l*l/(2*u*u)
    assert 4-3*u>0
    assert l*l*(1-(3*u*d)**2)>F(".969")**2>c*c
    print("period at most four, projected length above 0.969")

if __name__=="__main__":
    chord()
    total(60,inventory(60))
    holes(60)
    short()
