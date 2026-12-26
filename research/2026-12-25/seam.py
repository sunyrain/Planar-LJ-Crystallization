"""Rational checks for the exterior lattice comparison, Part XX.

Coordinates in the field sums use units of 10^-9. Bounds for field values
are rounded down to multiples of 10^-10. Run with assertions enabled.
"""
from fractions import Fraction as F
from math import isqrt
from intrinsic import coslo, coshi

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

a,b=F("1.060911"),F("1.060912")
l,u=F(".855"),F("1.31")
D=F(".445")
def w(r):
    if r>=u:return D
    return (32 if r<F(".93") else 36)*(r-1)**2/r**8

def field(upper):
    S=10**9
    T=10**10
    h=866025404
    assert 4*(h-1)**2<3*S*S<4*h*h
    # The input coordinates x,y are in thousandths. Both signs of x
    # give the same infinite sum. Use a fixed finite subset for x>=0.
    def term(x,y,k):
        off=(-S//2 if k%2 else 0)
        z0=(S//1000)*y+k*(h-1)
        z1=z0+k
        low=0
        for j in range(-10,10):
            v=x*(S//1000)+off+j*S
            m=v*v+z0*z0
            M=v*v+z1*z1
            # 2 alpha/r^6 - alpha^2/r^12
            t=(2121822*T*S**6)//(10**6*M**3)-(1060912**2*T*S**12+10**12*m**6-1)//(10**12*m**6)
            if upper and k==1 and j in (0,1):
                assert 830**2*S**2<=10**6*m<=10**6*M<=1310**2*S**2
                dr=max(0,S-isqrt(M)-1,isqrt(m)-S)
                t+=36*T*dr**2*S**6//M**4-445*T//1000
            else:
                assert m*10**6>=1310**2*S**2
            low+=t
        return low
    if upper:
        xs=range(0,229,4)
        ys=range(-60,81,4)
        rows=range(1,11)
    else:
        xs=range(0,501,5)
        ys=range(1400,2111,5)
        rows=range(10)
    best=10**12
    for x in xs:
        for y in ys:
            low=sum(term(-x if upper else x,y,k) for k in rows)
            if upper:
                target=14586*T//10000 + 57*T*y//100000 - (102*y*y+27*x*x)*T//10**7
            else:
                target=1864*T//10000 - 503*(y*10**6-2*h)*T//10**12
            best=min(best,low-target)
    print("upper" if upper else "lower","grid",len(xs)*len(ys),"least slack in 1e-10",best)
    if upper:
        assert best>80*4**2*T//(4*10**6)
    else:
        assert best>70*5**2*T//(4*10**6)


def curvature():
    # On all but the two modified terms use both Hessian eigenvalues <= 90 r^-8.
    assert 84*b<90
    # |horizontal| >= .272 for the modified terms, >= 1.272 for the next.
    assert F(".272")**2+F(".806")**2>F(".85")**2
    assert F(".728")**2+F(".947")**2<u**2
    for top in (False,True):
        total=F(0)
        for k in (range(1,11) if top else range(10)):
            for j in range(-10,10):
                if top and k==1 and j in (0,1):continue
                v=F(j)-F(1,2) if k%2 else F(j)
                xl,xr=(-F(".228"),0) if top else (0,F(".5"))
                m=max(0,v+xl,-v-xr)**2+(k*F(".866")+(-F(".06") if top else F("1.40")))**2
                assert m>u**2
                total+=90/m**4
        print("other terms upper second derivative",float(total))
        assert total<(42 if top else 70)
    # For modified terms use the polynomial numerators of the two eigenvalues.
    for i in range(8500,13100):
        r,s=F(i,10000),F(i+1,10000)
        # (phi + 36 q)'' * r^14 and (phi + 36 q)' * r^13
        m,M=r-1,s-1
        radial=84*b*s**6-156*a*a+36*(2*s**6-32*m*(s if m<0 else r)**5+72*max(m*m,M*M)*s**4)
        tang=12*b*b-12*a*r**6+36*(2*M*(r if M<0 else s)**5-8*max(0,m,-M)**2*r**4)
        assert radial<=8*r**14 and tang<=8*r**14,(i,float(radial/r**14),float(tang/r**14))
    assert 42+16+F("20.4")<80
    assert F(".1864")-F(".503")*(F("2.11")-F("1.733"))<0

def graph():
    # All strain variables here are absolute lengths in the original units.
    assert l*l-F(".08")**2>F(".851")**2 and (4-3*F(".851"))==F("1.447")
    assert F("1.5")*F(".149")<F(".224")
    assert l*l-(F("1.447")/2)**2>F(".45")**2
    assert F(".08")/F(".851")<F(".10") and F(".37")/u>F(".1")
    assert F(".826")**2+F(".276")**2>l*l
    assert F(".08")**2/(2*F(".851"))<F(".004")
    assert 36*F(".93")**8<32
    for c,h in [(F("2.7"),F(".17")),(F("3.032"),F(".20"))]:
        # c * 2*(sqrt(W)/6+.008)^2 <= h W + .003.
        assert h>c/18 and F(".003")>2*c*F(".008")**2
        assert (4*c*F(".008")/6)**2 < 4*(h-c/18)*(F(".003")-2*c*F(".008")**2)
    budget=4*(F("1.288873")+F("1.2902"))-8*D-4*F("1.4586")-F(".57")*F(".08")+F("10.2")*F(".008")+F(".003")
    assert budget+F(".00005")<F(".961")
    # A top length at least 1.26 forces a large sum of compressions.
    assert F("1.26")-1-4*F(".004")>F(".24")
    assert F(".83")*(w(F("1.26"))+3*36*F(".08")**2*(1+8*F(".08")))>F(".961")
    assert l*l-F(".63")**2>F(".574")**2 and F(".826")+F(".574")>=F("1.4")
    assert 4*(u*u-F(".49")**2)<(3*F(".851"))**2
    # Summed squared distances from a common tip to its two far ends.
    m=F(".56")
    pair=m*(2-4*F(".08")-4*F("1.46")*F(".008"))-F(".022")
    pair-=m*m/4*((F(2,3))**2+2*(2*F("1.46")/6)**2/F(".83"))
    assert pair>F(".81")
    print("top phase and graph budget, common tip floor millionths",int(pair*10**6))


def charges():
    # w increases on [1,1.31] with an upward jump at 1.31.
    assert 36*(u-1)**2/u**8 < D
    # t=r^2-1 at right, w at left for extended edges.
    for i in range(10000,13100):
        r,s=F(i,10000),F(i+1,10000)
        t=s*s-1
        assert F(".56")*t<=w(r)+F(".011")
        assert F(".146")*t<=F(".30")*w(r)+F(".0024")
        assert F(".166")*t<=F(".35")*w(r)+F(".0026")
    assert F(".145")<F(".503")/(4*F(".867"))<F(".503")/(4*F(".866"))<F(".146")
    assert (F(".073")/3)**2/(4*F(".1"))<F(".0015")
    assert 2*F(".0024")+F(".0015")<F(".0065")
    def tips(n):
        return n*(F(".1864")-F(".0065"))-F(".503")*(F(".02")*n+F(".06")*min(n,4-n))
    assert tips(2)+F(".81")>F(".961") and 2*D+tips(2)>F(".961")
    assert (F(".961")-D-tips(3))/F(".70")<F(".053")
    assert (F(".961")-tips(4))/F(".70")<F(".403")
    print("tip coefficients, one and zero extra edges PASS")


def angles():
    # Bounds for a triangle by differentiating the cosine rule.
    for x,y,c,d in [(".96","1.05",".30",".20"),(".945","1.09","1.30",".82")]:
        r,s,c,d=map(F,(x,y,c,d))
        h2=r*r-(s/2)**2
        co=1-r*r/(2*s*s)
        fac=s**4/6 if x==".96" else F(1)
        assert 2*r*r>s*s and fac*fac<c*c*h2 and fac*fac*co**2<d*d*h2
    assert min(w(F(".96")),w(F("1.05")))>F(".053")
    assert 2*F(".96")**2>u*u
    assert 2*F("1.05")**2*(1-coslo(77))<u*u
    assert 2*F("1.05")**2-2*F(".96")**2*coslo(40)<F(".96")**2
    assert 2*77+40>180
    assert 5*F(".053")*(F(".30")**2+F(".40")**2)<(15*F("3.1415")/180)**2
    assert 4*F(".053")*(F(".30")**2+F(".40")**2)<(14*F("3.1415")/180)**2
    assert 3*106+77>360
    assert F(".96")*(1+2*coslo(74))>F("1.05")
    assert 5*F(".403")*(F(".61")**2+F(".316")**2)<(F("3.1415")/3)**2
    assert 2*F(".403")*(F(".61")**2+F(".316")**2)<(F("3.1415")/3-F(".20"))**2
    assert w(F(".915"))>F(".403")
    c=F("1.083")
    assert 4*c**8*F(".13")/36 < F(".166")**2
    assert (1-c*c/4)*F("1.19")**2>1
    assert (1-(c/F(".945"))**2/4)*F("1.23")**2>1
    assert F("1.19")*c**4/6<F(".28") and F("1.23")*c/12<F(".12")
    assert 2*(F(".28")**2+F(".24")**2)*F(".13") < (F("3.1415")/3-F(".85"))**2
    t=F(".425")
    assert 2*F(".945")*(t*t/2-t**4/24)>F(".166")
    print("quadrilateral, angle sums, half fans PASS")


def bootstrap():
    # F_* = |e_*|+J(1)-2D. Bound the first fourteen attractions from below.
    def attraction(j):
        return 2*a/j**6-b*b/j**12
    value=F("3.382124")-2*D-sum(attraction(j) for j in range(1,15))
    assert value<F("1.4594")
    # |p_i| <= sqrt(X) for each top phase. Only W<=.403 used here.
    assert F("3.032")*F(".17")**2>F(".2")*F(".403")+F(".003")
    assert F(".806")**2+F(".33")**2>l*l
    assert F(".806")+F(".574")>u
    cost=-4*F(".001326")+F(".00005")+4*(F("1.4594")-F("1.4586"))
    cost+=F("10.532")*F(".08")**2+F(".003")+8*F(".192")*F(".0026")/F(".166")
    assert cost<F(".65")*F(".145")
    assert min(w(F(".945")),w(F("1.09")))>F(".145")
    norm2=F("1.09")**8*F(".145")/36
    assert norm2<F(".09")**2
    assert (F("1.30")**2+2*F(".82")**2)*norm2<F(".16")**2
    assert (3*F("1.30")**2+10*F(".82")**2)*norm2<F(".31")**2
    assert F(".31")*F("1.09")<F(".35")-F(".35")**3/6
    assert F(".09")**2+F("1.09")*F(".51")**2<F(".55")**2
    assert F(".094")**2+F(".08")**2<F(".15")**2
    print("ideal top upper millionths",-((-value*10**6)//1),
          "strain bound upper millionths",-((-cost*10**6/F(".65"))//1))


def three_rows():
    # Unknowns are (x, sqrt(3)*y) at three rows of four sites.
    # Remove a translation by fixing site (0,0). Rows descend.
    def diff(i,j,h,k,t):
        out=[F(0)]*24
        out[8*i+2*(j%4)+t]-=1
        out[8*h+2*(k%4)+t]+=1
        return out[2:]
    B=[]
    for i in range(3):
        for j in range(4):
            B.append(diff(i,j,i,j+1,0))
            if i==2:continue
            for a0 in (0,-1):
                x=diff(i,j,i+1,j+a0,0)
                y=diff(i,j,i+1,j+a0,1)
                B.append([((1+2*a0)*v+w)/2 for v,w in zip(x,y)])
    assert len(B)==28 and len(B[0])==22
    def dot(x,y):
        return sum(t*s for t,s in zip(x,y))
    C=list(zip(*B))
    # Solve (B^t B)M = B^t by rational row elimination.
    T=[[dot(x,y) for y in C]+list(x) for x in C]
    for i in range(22):
        pivot=T[i][i]
        assert pivot>0
        row=T[i]=[v/pivot for v in T[i]]
        for j in range(22):
            if j!=i:
                c=T[j][i]
                T[j]=[v-c*w for v,w in zip(T[j],row)]
    G=[x[22:] for x in T]
    def recover(d):
        m=[dot(d,y) for y in zip(*G)]
        assert [dot(m,y) for y in C]==d
        return m
    for i,h,j in [(0,1,0),(1,1,1),(0,0,1)]:
        x,y=(recover(diff(i,0,h,j,t)) for t in (0,1))
        if (i,h,j)==(0,0,1):
            # Section 367. The first measurement is this same base edge.
            assert B[0]==diff(0,0,0,1,0) and y[0]==0
        d=F("1.10" if h else "1.38")**2
        a0=d-dot(x,x)
        b0=3*d-dot(y,y)
        assert a0>0 and b0>0 and a0*b0>dot(x,y)**2
        for p in range(-12,13):
            for q in range(-7,8):
                if p==q==0:continue
                v=sum(max(0,-p*s-q*t) for s,t in zip(x,y))
                assert v*v<=F("2.87" if h else "2.72")**2*(p*p+3*q*q)
    assert F(1)-F(1,144)>F(".996")**2
    assert F("2.87")<F("2.90")*F(".996")
    assert F("1.10")*F(".09")==F(".099")
    for t in [F(".15"),F(".55")]:
        assert F(".099")+F("1.45")*t*t<t
    assert w(F("1.083"))>F(".13")
    assert F("1.38")**2*F("1.083")**8*F(".13")/36<F(".115")**2
    assert F("2.72")<F("2.74")*F(".996")
    for t in [F(".15"),F(".55")]:
        assert F(".115")+F("1.37")*t*t<t
    assert 4*(F("1.288873")+F("1.2902"))+F(".00005")-8*D-F("6.627")<F(".13")
    print("three rows: left inverse, three operator norms, negative parts PASS")


if __name__=="__main__":
    field(True)
    field(False)
    curvature()
    graph()
    charges()
    angles()
    bootstrap()
    three_rows()
