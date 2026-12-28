#!/usr/bin/env python3
"""Rational certificates for finite components of nontriangular faces.

Run python -B verify_merged.py, with Python 3.10+ and the standard library.
No stored search results or external packages are needed.
The mathematical reduction to these inequalities is in Merged-Pores.tex.

Jiangjie Qiu. OpenAI Codex assisted with derivations, checks and code.
Working draft for mathematical review. CC BY 4.0.
"""
from collections import Counter
from fractions import Fraction as F
from math import factorial, isqrt

if not __debug__:
    raise SystemExit("Do not use -O. The certificate requires assertions.")

l, h = F(".98"), F("1.02")
z = F("1.22")
al, ah = F("1.06091"), F("1.060912")
p, P = F("3.141592653589"), F("3.141592653590")
m, M = F("1.00220357"), F("1.09465775")
u, v = F(".047461"), F(".044994")
step = F(".465")
dx, dy = F(".022"), F(".23")
cap = F(".10")
N = 10**6


def root_low(a):
    assert a >= 0
    return F(isqrt(a.numerator*N*N//a.denominator),N)


def root_high(a):
    return root_low(a)+F(1,N)


def cost(r):
    """Upper bound on old attraction at r."""
    return 2*ah/r**6 - al**2/r**12


def reward(r):
    assert r >= F(".855")
    return 2*al/r**6 - ah**2/r**12


def band(x,y):
    assert x <= y
    return min(reward(x), reward(y))


def square(x,y):
    assert x <= y
    return (0 if x<=0<=y else min(x*x,y*y)), max(x*x,y*y)


def radial(x,X,y,Y):
    assert y>0 and y<=Y
    a,b = square(x,X)
    return root_low(a+y*y),root_high(b+Y*Y)


def trig(x,odd,high):
    x=F(x)
    assert abs(x)<=4
    polynomial=sum((-1)**(i//2)*x**i/factorial(i) for i in range(odd,37,2))
    err=F(4**37,factorial(37))
    return polynomial + (err if high else -err)


def co(x):
    return trig(x,0,False)


def CO(x):
    return trig(x,0,True)


def si(x):
    return trig(x,1,False)


def SI(x):
    return trig(x,1,True)


def scalar():
    assert si(p)>0>SI(P)
    assert co(m)>1-l*l/(2*h*h) and CO(M)<1-h*h/(2*l*l)
    assert CO("1.00220358")<1-l*l/(2*h*h) and co("1.09465774")>1-h*h/(2*l*l)
    assert M-p/3<u and P/3-m<v
    assert v<F("1.09465774")-P/3 and u<3*(p/3-F("1.00220358"))
    assert 5*m>287*P/180 and 2*p-4*M>109*P/180
    assert 3*u<F(".143") and 8*u<F(".38")
    for j,(lower,upper) in enumerate([
          (".8672","1.2371"),("1.8194","2.3792"),
          ("2.7717","3.5213"),("3.7240","4.6640")],1):
        assert (j-1)*(2*p-2*M)+4*m-j*P>F(lower)
        assert (j-1)*(2*P/3+2*M)+4*M-j*p<F(upper)
    assert l/2 + l*co("1.238") + h*co("2.38") > F(".07")
    assert 3*(2*p-4*M)+73*p/180 > 2*P
    assert 3*(4*M-p)+(3*M-p)+107*P/180 < 2*p
    assert 2*(73*p/180)>2*P-4*m
    assert 22*u<p/3
    # Projection of 34434444 and angular signs.
    assert 5*u<F(".238") and 3*u<F(".143")
    assert P/3+3*u+F(".143")<p/2 and 2*p/3-F(".38")>P/2
    assert l*(co(".238")+2*co(P/3+3*u)*co(".143")+2*co(P/3+4*u)) - (
        h*(1-2*co(2*P/3+u+2*v))) > F(".043")
    # Geometry of the two pentagons.
    assert (F(".8672")+F("1.8194"))/2>F("1.343")
    assert (F("1.2371")+F("2.3792"))/2<F("1.809")
    assert l*co(".619")+h*co("1.809")>F(".54")
    height=(h-l)*SI(".619")+h-l*min(si("1.343"),si("1.809"))
    assert height<F(".091")
    assert F("1.08")*si(".088")>height
    assert F("1.90")*si(".049")>height
    assert h*max(CO("1.255"),-co("1.897"))<F(".34")
    assert l*min(si("1.255"),si("1.897"))>F(".92")
    assert h*max(CO("1.294"),-co("1.858"))<F(".29")
    assert l*min(si("1.294"),si("1.858"))>F(".93")
    assert 2*l*co(".619")>F("1.59")
    assert 2*h*CO(".4336")<F("1.852")
    assert F("1.59")**2-F(".10")**2>F("1.58")**2
    assert 2*p-3*M>F("2.999")
    assert F("1.852")+2*CO("1.4995")+F(".04")<2*h
    assert h*h-F("1.59")**2/4<F(".64")**2
    assert z*z-F(".79")**2 > F(".926")**2
    assert l*l-dy*dy > F(".95")**2
    assert (2*h-F(".95"))**2+dy*dy < z*z
    assert (h*h-l*l)/(4*F(".95"))<dx
    assert 4*(dx*dx+dy*dy)<l*l
    assert F(".02")*SI(".619")/(l*co(".619"))<F(".015")
    assert F(".02")*CO(".4336")<F(".0182")
    assert h*CO("1.328")<F(".25") and h/F("1.58")<F(".65")
    assert (h*h-l*l)/(2*F("1.59"))<F(".026")
    assert F(".428")**2-F(".026")**2>F(".427")**2
    assert F(".571")**2+F(".0182")**2<F(".575")**2
    assert (F(".09")/F("1.58"))**2 < 1-F(".99")**2
    assert l*l-(h*h+l*l-z*z)**2/(4*h*h)>F(".947")**2
    assert l*l-h*h/4>F(".836")**2
    assert (cap+dx)**2+(step+dy)**2<F(".706")**2
    assert 1/F("1.78")<F(".562")
    assert F("1.78")-F(".706")>F("1.07")
    assert 3-2*F(".706")>F(".9")
    assert root_high((2*cap)**2+(2*step)**2)<F(".952")
    assert F(".952")**6<al<ah<F("1.07")**6 and (2*step)**6>ah/2
    assert ah/2<F(".531")
    assert 2*ah/3**6*F(6,5)<F(".0035")
    assert 2*F("1.76")-F("3.385")-F(".0035")>F(".13")
    assert 2*l*co(".619")+2*h*co("1.82")>h
    assert l*(1+2*co("1.238"))>h
    assert 2*l*co(".619")+l*co(".762")+h*co("1.857")>h
    assert F("1.2371")+F(".143")/2<p/2 and F(".143")+F(".61855")<F(".762")
    assert F("1.2371")+F(".61855")<F("1.857")
    # Walks with at most 11 nonsingle fans. Except for the triangle with
    # three ones, consecutive ones are impossible, and hence n <= 22.
    assert (1-3)*3 == -6
    checked=1
    for n in range(3,23):
        for ones in range(n//2+1):
            if n-ones>11:
                continue
            for twos in range(n-ones+1):
                for threes in range(n-ones-twos+1):
                    fours=n-ones-twos-threes
                    q=fours-twos-2*ones
                    pairs=n-2*ones
                    enlarged=max(0,pairs-2*twos-threes)
                    assert q+ones<=enlarged<=pairs
                    error=3*n+q-3*ones-pairs-enlarged
                    assert 0<=error<=2*(n-ones) and error*u<p/3
                    checked+=1
    print("PASS scalar bounds and",checked,"complementary-walk counts")


def outside(lo,hi):
    """Uniform gain on an exterior site, after dividing by 2 alpha/r^6."""
    s,y,t = lo
    S,Y,T = hi
    a=(cap+dx)*root_high(1-y*y)
    lower=F(0)
    for height in (-step,step):
        b=T-height
        lin=a+max(y*b,Y*b)
        upper=1+2*max(s*lin,S*lin)+S*S*((cap+dx)**2+max(
            (t-height)**2,(T-height)**2))
        assert upper>0
        lower+=upper**-3*(1-F(".531")*S**6/upper**3)
    return "gain" if lower>=1 else ""


def half(lo,hi):
    """One closed pentagon. The two signs of the old offset are both covered."""
    a,bp,bq,b,d=lo
    A,BP,BQ,B,D=hi
    Xmax=F("1.852")
    Xmin=F("1.58")
    R=F(".29")
    # In this function the variables bp,bq are p,q in the paper.
    if bp+bq>Xmax:
        return "geometry"
    BP,BQ=min(BP,Xmax-bq,A+R),min(BQ,Xmax-bp,A+R)
    BP=min(BP,BQ)
    bp=max(bp,Xmin-BQ,a-R)
    bq=max(bq,bp,Xmin-BP)
    if bp>BP or bq>BQ:
        return "geometry"
    for _ in range(2):
        for _ in range(2):
            # Length and direction of AB, then DE after reflection.
            left,right=square(a-BP,A-bp)
            if right+B*B<l*l or left+b*b>h*h:
                return "geometry"
            b=max(b,root_low(max(0,l*l-right)))
            B=min(B,root_high(h*h-left))
            bp=max(bp,a-F(".25")-F(".65")*max(0,B-d))
            if bp>BP or b>B:
                return "geometry"
            bp,bq,b,d,BP,BQ,B,D=bq,bp,d,b,BQ,BP,D,B
        BP,BQ=min(BP,Xmax-bq),min(BQ,Xmax-bp)
        if min(BP-bp,BQ-bq,BQ-bp)<0:
            return "geometry"
    gap=max(B-d,D-b)
    Zmax=min(Xmax**2,(BP+BQ)**2+gap**2)
    Zmin=max(F("1.59")**2,(bp+bq)**2)
    if Zmin>Zmax:
        return "geometry"
    # C relative to the midpoint of BD. Its vertical offset is positive.
    sine=gap/Xmin
    corr=F(".026")*sine+F(".575")*sine**2/F("1.99")
    g=max(0,(bq-BP)/2)-F(".026")-F(".575")*sine
    G=(BQ-bp)/2+F(".026")+F(".575")*sine
    k=(b+d)/2+max(F(".427"),root_low(l*l-Zmax/4))-corr
    K=(B+D)/2+min(F(".575"),root_high(h*h-Zmin/4))+corr
    assert -g<=G and k<=K
    points=[(bp,BP,b,B),(bq,BQ,d,D),(g,G,k,K)]
    # A single upper bound on signed height of I toward this pentagon.
    T=min(dy,root_high(h*h-a*a))
    for x,X,y,Y in points:
        if X+dx<z:
            T=min(T,Y-root_low(z*z-(X+dx)**2))
    if T<-dy:
        return "position"
    old=F(1)
    cross=reward(2*step)/2
    for x,X,y,Y in points:
        assert -x<=X and y>T and y+step>h
        old+=cost(max(z,root_low(max(0,x-dx)**2+(y-T)**2)))
        cross+=reward(root_high((X+cap)**2+(Y+step)**2))
    for w in [F(j,40) for j in range(5)]:
        score=cross-old
        for shift in (w,-w):
            r0,r1=radial(a+shift,A+shift,step,step)
            assert r0>=F(".855")
            score+=band(r0,r1)
        for i,(x,X,y,Y) in enumerate(points):
            shift=w if i==0 else -w
            r0,r1=radial(x+shift,X+shift,y-step,Y-step)
            if r0<F(".855"):
                break
            score+=band(r0,r1)
        else:
            if score>=F("1.76"):
                return "gain"
    return ""


def cover(name,test,low,high,weight):
    counts=Counter()
    depth=0

    def walk(lo,hi,n):
        nonlocal depth
        depth=max(n,depth)
        counts["nodes"]+=1
        verdict=test(lo,hi)
        if verdict:
            counts[verdict]+=1
            return
        i=max(range(len(lo)),key=lambda j:(hi[j]-lo[j])*weight[j])
        assert n<100,("uncovered",name,lo,hi)
        mid=(lo[i]+hi[i])/2
        child=hi.copy()
        child[i]=mid
        walk(lo,child,n+1)
        child=lo.copy()
        child[i]=mid
        walk(child,hi,n+1)

    walk(list(map(F,low)),list(map(F,high)),0)
    assert counts["nodes"]==2*(sum(counts.values())-counts["nodes"])-1
    print("PASS",name,dict(counts),"max depth",depth)


if __name__=="__main__":
    scalar()
    cover("exterior",outside,["0","0","-.23"],[".562","1",".23"],[1,1,1])
    cover("pentagon",half,[".948",".64",".64",".93",".93"],
          ["1.02",".926","1.25","1.02","1.02"],[5,5,5,6,6])
    print("PASS all bounds and complete real-box covers")
