"""Pressure and height estimates for period four. Assertions required.

All angular tests use outward-rounded integer bounds for cosines.
Lengths in the pressure and strip recurrences are in thousandths
unless explicitly scaled otherwise.
"""
from fractions import Fraction as F
from math import isqrt
from intrinsic import coslo, coshi
if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

L,U=F('1.060911'),F('1.060912')
Q=10**7
def ceil(z):
    return -((-z.numerator)//z.denominator)

def force(r):
    return 12*U*(U/r**6-1)/r**7
def tension(r):
    return 12*U*(1-L/r**6)/r**7
def w(r):
    return (32 if r<F('.93') else 36)*(r-1)**2/r**8

def pressure():
    lo=[int(Q*coslo(F(j,2))) for j in range(181)]
    hi=[ceil(Q*coshi(F(j,2))) for j in range(181)]
    assert hi[180]>0
    table=[hi[max(0,abs(j)-int(j<0))] for j in range(-180,180)]
    # The nearest pair lies on the forward axis. A neighbour at radius r
    # in that half-plane has cosine at most r/(2s).
    assert L>F("1.009")**6 and U<F("1.010")**6
    assert F("1.20")**6>13*U/7
    for j in range(10090,12310):
        r,z=F(j,10000),F(j+1,10000)
        assert 12*U*(1-L/z**6)*z/(2*F(".855")*r**7)-26*w(r)<F(".08")
    assert 2*1231**2*(Q-lo[80])<855**2*Q
    assert (1231**2+1009**2-855**2)*Q<2*1231*1009*lo[80]
    # At most five points in a semicircle with gaps > 40 degrees.
    assert 5*40>180
    def sep(r,t,s):
        # The cosine threshold tests a whole pair of radial bins.
        a,b=0,180
        while b-a>1:
            j=(a+b)//2
            if all((x*x+y*y-s*s)*Q<2*x*y*lo[j] for x in r for y in t):a=j
            else:b=j
        return a
    def repel(s):
        d=sep([s,1010],[s,1010],s)
        assert d>=100
        band=[]
        for j in range(s*10,10100):
            r,z=F(j,10000),F(j+1,10000)
            weight=(32 if j<9300 else 36)*max(0,1-z)**2/z**8
            band.append((max(0,ceil(force(r)*Q)),int(26*weight*Q)))
        reward=[max((p*c+Q-1)//Q-w for p,w in band) for c in table]
        D=[0]
        for j,a in enumerate(reward):
            D.append(max(D[-1],a+D[max(0,j+1-d)]))
        return D[-1]
    def attract(s,base):
        n=35
        rows=[(a,a+20) for a in range(base,base+700,20)]
        steps=[[sep(r,t,s) for t in rows] for r in rows]
        assert min(map(min,steps))>0
        M=[ceil(tension(F(a,1000))*Q) for a,b in rows]
        D=[[0]*n]
        for j,c in enumerate(table):
            A=[]
            for i,(a,b) in enumerate(rows):
                if 2*s*lo[max(abs(j-180),abs(j-179))]>Q*b:
                    A.append(D[-1][i])
                    continue
                price=(min(c,(Q*b+2*s-1)//(2*s))*M[i]+Q-1)//Q
                best=max(D[max(0,j+1-d)][k] for k,d in enumerate(steps[i]))
                A.append(max(D[-1][i],price+best))
            D.append(A)
        return max(D[-1])
    for s,end,start in [(855,870,1209),(870,880,1230)]:
        assert start*start<2*s*s
        m=repel(s)
        v=[attract(s,start+700*i) for i in range(3)]
        # Full-plane tail using disjoint disks.
        r=F(s,2000)
        tail=ceil(24*U*Q/(5*r*r*(F(start+2100,1000)-r)**5))
        res=m+sum(v)+tail+4*Q//10
        t=F(end,1000)
        floor=w(t)+(12*L*(L/t**6-1)/t**7-F(res,Q))/13
        assert (res<18*Q and floor>F("4.07")) if s==855 else (res<166*Q//10 and floor>F("3.086"))
        assert floor-F(".78")/13>F("3.017")
        print('nearest pair',s,end,'residual pieces',m,v,tail,'total',res,'weight millionths',int(10**6*floor),flush=True)

def roofs():
    # A pair periodic in the abscissa. Distance to the nearest image may
    # involve arbitrary depth. For an upper bound retain only the abscissa.
    def price(m):
        if m<=1010:return Q
        a=1060912*10**12
        return (Q*a*(2*m**6-a)+m**12-1)//m**12
    # For the two unused rays starting at 4 or farther, use
    # sum_{j>=1} j^-6 <= 1+1/64+1/160.
    ray=ceil(2*U*F("1.022")/4**6*Q)
    assert ray<5300
    def both(m):
        return price(m)+price(4000-m-2)+2*ray
    pair=max(both(m) for m in range(0,2001,2))
    assert pair<10050000
    # Three cyclic gaps span four. If the height range is <= .25,
    # all horizontal gaps exceed .84.
    assert 880**2-250**2>840**2
    A=[both(m) for m in range(0,2322,2)]
    # If some gap is less than .92, that pair has actual length < .954.
    assert 920**2+250**2<954**2
    t=L/F(".954")**6
    assert t>1 and t*(2-t)+F(".005")<F(".85")
    assert price(1540)+price(2000)+2*ray<Q//5
    assert F(".85")+F("1.005")+F(".20")<F("2.084")
    best=max(A[i]+A[j]+price(3996-2*i-2*j)+price(2*i+2*j)+2*ray
              for i in range(460,667) for j in range(i,(2000-i)//2+1))
    assert best<20840000
    print("internal",pair,best,ray,flush=True)

def packing():
    # All coordinates are in 1/2000. Q is the unit of the rewards.
    R=9600
    scale=2000**6
    a=1060912*scale
    b=1060911*scale
    def score(d,D):
        # d,D squared endpoint radii in scaled units.
        if 10**6*d**3>=a:
            v=10**6*d**3
            return (Q*a*(2*v-a)+v*v-1)//(v*v)
        if 10**6*D**3<=b:
            v=10**6*D**3
            return max(0,(Q*b*(2*v-b)+v*v-1)//(v*v))
        return Q
    def band(g,i,dx,dy):
        w=1520
        stride=1260
        n=w//dy
        assert w==n*dy and R%dx==0
        y=g+stride*i
        p=[(y+j*dy)**2 for j in range(n+1)]
        frac=[min(w-stride,(j+1)*dy if i else w,w-j*dy) for j in range(n)]
        d=[isqrt(1760**2-((j+1)*dy)**2)//dx for j in range(n)]
        M=max(d)
        assert min(d)>0
        prev=[[(M-d[abs(j-k)],k) for k in range(n)] for j in range(n)]
        D=[[0]*n for _ in range(M)]
        for t,x in enumerate(range(-R,R,dx)):
            l,r=sorted((x*x,(x+dx)**2))
            row=D[-1].copy()
            for j in range(n):
                u=score(l+p[j],r+p[j+1])
                if not u:continue
                reward=(u*frac[j]+259)//260
                best=0
                for e,k in prev[j]:
                    z=D[t+e][k]
                    if z>best:best=z
                if reward+best>row[j]:row[j]=reward+best
            D.append(row)
        return max(D[-1])
    for g in (720,800,855,1105,1160):
        a0=[band(2*g,i,*st) for i,st in enumerate([(5,20),(8,16),(20,20),(20,40),(40,40),(40,40),(40,40)])]
        # Half-plane tail by disjoint disks of radius .44.
        t=F(min(R,2*g+7*1260),2000)-F(".44")
        tail=ceil(U*Q/(2*F(".44")**2*t**4))
        cap={720:3362,800:2873,855:2683,1105:1594,1160:1328}[g]
        assert sum(a0)+tail<cap*Q//1000
        print("packing",g,a0,tail,sum(a0)+tail,flush=True)

def totals():
    assert F(".572")**2*9>2*F("4.095")*F(".359")
    assert 4*F("1.288873")+F(".00001")-4*F(".445")-F(".359")<F("3.017")
    eta=F(".000026")
    assert F(".00001")/eta+14400*eta<F(".78")
    assert F("3.086")-F(".78")/13>F("3.017")
    assert 4-2*F(".855")>2*F("1.055")
    assert F("1.022")>1+F(1,64)+F(1,160)
    t=F("3.38212")-F(".00053")
    assert t-F("3.362")>F(".001")
    assert 2*t-2*F("2.873")-F("1.005")>F(".001")
    assert 3*t-3*F("2.683")-F("2.084")>F(".001")
    assert 3*t-2*F("2.683")-F("1.594")-3*F("1.005")>F(".001")
    assert t-F("1.328")-2*F("1.005")>F(".001")
    print("pressure allowance and all five deletion margins PASS")

if __name__=='__main__':
    pressure()
    roofs()
    packing()
    totals()
