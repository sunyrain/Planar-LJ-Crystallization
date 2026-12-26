"""Integer and rational bounds for Part XVIII of Triangular Grids.

All coordinates in the insertion and row sums are in thousandths. The
geometric reductions and graph arguments are in the paper. No optimizer is
used in these checks. Run with Python assertions enabled.
"""
from fractions import Fraction as F
from math import isqrt
from intrinsic import coslo, coshi, up
from metric import L, U

if not __debug__:
    raise RuntimeError("This certificate requires Python assertions.")

l, u, D = 980, 1020, 1720
a, b, d = (F(v,1000) for v in (l,u,D))
pi = F("3.141593")
def gain(w):
    """Lower bound in millionths for attraction at squared distance w/10^6."""
    return (2121820*10**18*w**3-1125721*10**36)//w**6

def minimum(m,n):
    assert m<=n
    return min(gain(m),gain(n))

def geometry():
    assert 2*L==F("2.12182") and U**2==F("1.125721")
    assert 900**6>U*10**18/2
    assert U*F("6.38")/2<F("3.385")
    assert coslo(F("57.42"))>1-F(l*l,2*u*u)
    assert coshi(F("62.72"))<1-F(u*u,2*l*l)
    assert coslo(F("114.94"))>1-F(D*D,2*u*u)
    assert F("2.72")*pi/180 < F(".048")
    assert F("62.72")+4*F("2.72")<74
    assert 2*b*b-2*a*a*coslo(74)<d*d
    assert F("130.32")-F("114.94")<F("57.42")
    assert -b*coslo(F("130.32"))<F(".661")
    assert -b*coslo(F("122.58"))<F(".550")
    assert b*coshi(F("24.94"))<F(".925")
    assert a*coslo(F("40.32"))>F(".747")
    assert F(D*D-u*u,2*u)>940 and F(D*D,2*u)>1450
    assert 2*F("114.94")+3*F("57.42")>360
    assert 2*F("57.42")+2*F("122.58")==360
    assert 360-4*F("57.42")==F("130.32")
    # Top-row directions and two-edge height change.
    turn=F(".144")
    assert b*turn<F(".147") and b*b*turn<F(".15")
    assert 1-F(".147")**2>F(".989")**2 and a*F(".989")>F(".969")
    assert (b-a)**2+b*b*turn**2<F(".154")**2
    assert l*l-510**2>836**2 and u*u-490**2<895**2
    assert (u*u-l*l+u*u)<2*u*550 and 2*l*l-u*u>2*l*449
    assert F("1.01")**6*L>U**2
    assert 989*836-147*550>745000 and 895000+147*550<976000
    assert D*D-510**2>1642**2 and 1642-154==1488
    # Frame at a double gap, and the contact across the other two bases.
    assert ((b-a)*turn/2+2*b*turn)/4<F(".076")
    assert 4*(1-F(".076")**2)>F("3.968")**2/4
    assert ((b-a)*turn/2+b*turn)/3<F(".076")
    assert 3**2*(1-F(".076")**2)>F("2.968")**2
    assert F(".148")-F(".148")**3/6>F(".147")
    assert (4-a*(1-F(".244")**2/2))**2+(b*F(".244"))**2 < F("3.065")**2
    print("row angles, projections and opposite contact PASS")

def single():
    # Blocker in the disk would have a forbidden distance to the tip
    # on its own side. Upper and lower roots enclose the entire box.
    count=0
    for i in range(900):
        lo=isqrt(D*D-max(510-i,i+1-490)**2)
        hi=847+isqrt(900**2-i*i)+1
        if lo>hi:continue
        count+=1
        assert lo>925 and i+1<940
        assert (940-i-1)**2+(lo-925)**2>u*u,(i,lo)
        assert (1171-i)**2+(hi-747)**2<D*D
    assert 490**2+847**2>978**2 and 510**2+847**2<990**2
    assert 60**2+(847+895)**2 < 1750**2 and 847+836>1010
    base=minimum(490**2+847**2,510**2+847**2)
    side=minimum(940**2,1171**2+100**2)
    smaller=minimum(940**2,1060**2+100**2)
    # Common third vertex and the three other rays of a filled fan.
    assert F(510**2,510**2+847**2)<coslo(58)**2
    assert F(490**2,490**2+847**2)>coshi(61)**2
    assert 3*F("62.72")-58<131 and 360-3*F("57.42")-58<131
    assert 990**2+u**2-2*990*u*coslo(131)<1830**2
    extra=gain(1830**2)+gain(2010**2)
    both=2*base+2*side+gain(1750**2)+2*extra
    apex=2*base+side+smaller+gain(1750**2)+extra
    print("single insertion boxes",count,"gains in millionths",both,apex)
    assert (count,both,apex)==(278,3446445,3426077)
    assert min(both,apex)>3420000

def proposals(A,B):
    """S in [A,B]. Return certified candidates (gain, p, height)."""
    slo=max(l,A-661)
    ymin=max(747,isqrt(l*l-(B-l)**2))
    ymax=min(925,1+isqrt(u*u-(A-u)**2))
    possible=[]
    for x in range(-460,1520):
        dist=min(max(abs(x),abs(x+1)),max(abs(slo-x-1),abs(u-x)))
        H=isqrt(D*D-dist*dist)
        assert H>ymax
        dx=max(0,A-x-1,x-B)
        if dx*dx+(H-ymax)**2>u*u:
            H=max(H,ymin+isqrt(max(0,D*D-max(abs(B-x),abs(A-x-1))**2)))
        if H<=1784:possible.append((x,H))
    out=[]
    for p in range(440,621,10):
        h=884
        for x,H in possible:
            q=900**2-max(0,p-x-1,x-p)**2
            if q>=0:h=min(h,H-isqrt(q)-1)
        if h<830:continue
        r=p*p+h*h
        w=(slo-p)**2+h*h
        z=(u-p)**2+h*h
        v=(A-p)**2
        if min(v,r,w)<910**2:continue
        value=gain(r)+minimum(w,z)+minimum(v,(B-p)**2+max(abs(h-ymin),abs(h-ymax))**2)
        out.append((value,p,h))
    return out

def double():
    assert 1-F(".072")**2>F(".9974")**2
    assert 830+836>1010 and 620-449<=180
    assert (1240+128)**2+68**2<1400**2
    assert F(".91")**2+a*a>F("1.01")**2
    assert 180**2+1780**2<1800**2 and 620**2+884**2<1080**2
    assert 580**2+884**2<1080**2
    assert 3*F("62.72")-53<136 and 360-3*F("57.42")-53<136
    assert 3*F("57.42")-68>100 and 2*F("57.42")+53>100
    assert F(".91")**2+a*a>F(".9")**2
    assert F(620**2,620**2+830**2)<coslo(53)**2
    assert F(360**2,360**2+884**2)>coshi(68)**2
    assert 1080**2+u**2-2*1080*u*coslo(136)<1950**2
    extra=gain(1800**2)+2*gain(1950**2)+2*gain(2100**2)
    choices=[(A,min(1681,A+10),proposals(A,min(1681,A+10))) for A in range(1450,1681,10)]
    least=10**7
    count=0
    for A,B,left in choices:
        for C,E,right in choices:
            if A>C:continue
            for z in range(-72,72,6):
                t=z+6
                if (A+C)*9974-10*max(1492*t,1852*t)>3065*10000:continue
                if (B+E)*1000-min(1492*z,1852*z)<2968*1000:continue
                best=0
                for v,p,h in left:
                    for w,q,k in right:
                        lo=((p+q)*9974-10*(h+k)*t)//10000
                        hi=p+q-((h+k)*z)//1000
                        dy=abs(h-k)+(abs(p-q)*72+999)//1000
                        if lo<910:continue
                        best=max(best,v+w+minimum(lo*lo,hi*hi+dy*dy))
                least=min(least,best)
                count+=1
    print("double gap boxes",count,"first seven, extra, total",least,2*extra,least+2*extra)
    assert (count,least,2*extra)==(2182,6516399,374040)
    assert least+2*extra>6890000


def collar():
    # Noncontacts in the complete plane or the sector above one tip.
    def check(span,radii,half):
        total=F(0)
        prev=D
        count=0
        for R,k in radii:
            angle=F(span,k if half else k+1)
            if half:
                assert R*coshi(F(span,2))<500
            assert max(x*x+y*y-2*x*y*coslo(angle) for x in (R,D) for y in (R,D))<l*l,(R,k)
            total+=(k-count)*(2*U*F(1000,prev)**6-L**2*F(1000,prev)**12)
            count=k
            prev=R
        return total+2*U/(2*(1+int(half))*F(".49")**2*F(prev-490,1000)**4)
    annuli=[(1739,10),(1893,11),(2047,12),(2184,13),(2257,14),(2315,15),
            (2361,16),(2400,17),(2432,18),(2459,19),(2482,20),(2500,21)]
    ann=check(360,annuli,False)
    sector=check(158,[(1799,5),(2151,6),(2312,7),(2407,8),(2471,9),(2500,10)],True)
    print("full and sector bounds",up(ann,10**6),up(sector,10**6))
    assert ann<=F("1.324299") and sector<=F(".653702")

def rows():
    assert 25*(l*l-560**2)>4000**2
    assert 1488-976>500
    assert 2*u*(1+coshi(F("24.94")))<4000
    assert 4*(180-2*F("57.42"))+F("57.42")<360
    # Nearest horizontal coordinate in [i,i+10] thousandths.
    def loss(h,x):
        return (2122*10**27+max(D**2,h*h+x*x)**3-1)//max(D**2,h*h+x*x)**3
    N=32
    sums=0
    for i in range(N+1):
        for j in range(N-i+1):
            h=1488+560*i+745*j
            def phase(x):
                return loss(h,x)+sum(loss(h,969*k+x)+loss(h,969*k-x-10)
                                     for k in range(1,N-i-j+1))
            sums+=max(phase(x) for x in range(0,510,10))
    assert F(1)/F(".56")**2+1/F(".969")**2<1/F(".48")**2
    assert F(34*35,2*33**2)<F(".55")
    tail=8*2*U*F(".55")/(F(".48")**6*3*N**3)
    rowcost=F(4*sums,10**12)+tail
    print("all lower rows upper millionths",up(rowcost,10**6))
    assert rowcost<=F("1.876369")
    assert 9*F(".445")-F("1.877")-1-F(".654")>F(".47")


def translate():
    h=F("1.15")
    assert h**6>2*U
    A=2*L-U**2/h**6
    # A circular mean, lower endpoint in the ratio and upper in r.
    vals=[]
    for i in range(172,500):
        r=F(i,100)
        x=(1-h/r)**2
        val=(A*(1+4*x+x*x)/(1-x)**5-2*U)/(r+F(1,100))**6
        vals.append(val)
    assert min(vals)>F(".034")
    print("translation lower millionths",-up(-min(vals),10**6))

if __name__=="__main__":
    geometry()
    single()
    double()
    collar()
    rows()
    translate()
