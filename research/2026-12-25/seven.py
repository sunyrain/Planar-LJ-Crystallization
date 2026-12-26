"""Part XXVIII. Position and interaction bounds for deficit seven."""
from fractions import Fraction as F
from math import isqrt, lcm
from functools import lru_cache
from six import disk_tail, score
from five import a, b, U, pi, attraction

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

T = 10**6

def geometry():
    from itertools import product
    from six import S
    # A triangular seven-step rim with no degree-two site.
    state={(0,0,-1,-1)}
    for _ in range(7):
        state={(x+p,y+q,i if start<0 else start,i)
               for x,y,start,last in state for i,(p,q) in enumerate(S)
               if last<0 or (i-last)%6 in (0,1,5)}
    assert all((x,y)!=(8,0) or (start-last)%6 not in (0,1,5)
               for x,y,start,last in state)
    # Four-edge rim. Limits on heights, horizontal positions and inner depth.
    assert (4+F(".14"))**2<16+4*F(".54")**2
    assert 3*F(".083")**2<F(".144")**2
    assert 2*F(".083")**2<F(".118")**2
    assert a*a-(b/2)**2>F(".77")**2
    assert F(".77")-F(".08")>F(".60")
    assert F("4.20")/2+7*F(".445")>4*F("1.288873")+F(".055")
    # A quadrilateral diagonal, or the common-neighbour chord.
    R=F(".083")
    assert 4+4*R+R*R-F("1.31")**2<F("1.63")**2
    assert 2*F("1.63")<4
    assert 2*138+74<360
    # No chord in a five-cycle. At most three common vertices.
    edges={frozenset((i,(i+1)%5)) for i in range(5)}
    for v in product((0,1),repeat=5):
        if sum(v)<3:continue
        E=[e for e in edges if all(v[i] for i in e)]
        if not any(len(e&g)==1 for e in E for g in E):
            assert sum(v)==3 and len(E)==1
    # Sum of polygon angles, in degrees before multiplication by pi/180.
    tri=F(".28")**2+2*F(".12")**2
    assert F(".193")**2+2*F(".161")**2<tri
    for e,d in enumerate((0,1,1,2)):
        need=(60-39*e+60*d)*pi/180
        assert need>0
        assert 2*U*((4*(5-e)-d)*tri+e*2*F(".22")**2)<need**2
    # Two common neighbours from opposite triangles.
    assert (F("2.237"))**2>5
    assert 3+2*F("2.237")*R+R**2<F("1.84")**2
    assert F("1.84")+2+F(".118")<4
    assert (b*b-a*a)/F("1.31")<F(".215")
    assert F(".215")**2+b*b-F(".655")**2<a*a
    # The chord of four steps around a pentagon.
    q=F(".28")**2+F(".24")**2
    assert 4*q*U<F(".267")**2
    c,d,t=F("1.083"),F("1.583"),F(".145")
    assert 3<(12*t)**2 and 3<(8*F(".22"))**2
    J=4*q*(2*c*c+d*d)+2*(t*t+2*t*F(".12")*(c+d))
    assert J*U<F(".612")**2
    assert 3>F("1.732")**2 and F("1.732")-F(".612")-F(".22")*F(".267")**2>F("1.10")
    print("Seven steps, rim data, quadrilaterals and pentagon chord PASS")


def linear(tips):
    # Coordinates (twice horizontal, vertical in lattice rows).
    sites=[(2*j+i%2,i) for i in (0,-1,-2) for j in range(4)]
    if tips:
        sites += [(1,1),(3,1),(5,1)]
    n=2*len(sites)-2

    def units(i,t):
        return [F(k+2==2*i+t) for k in range(n)]

    def diff(i,j,t):
        return [a-b for a,b in zip(units(i,t),units(j,t))]

    def dot(x,y):
        return sum(c*d for c,d in zip(x,y))

    rows,edges,errors=[],[],[]
    for i,(x,y) in enumerate(sites):
        for j,(u,v) in enumerate(sites[:i]):
            h=(x-u+4)%8-4
            if h*h+3*(y-v)**2!=4:
                continue
            edges.append((i,j))
            errors.append(500 if v==y==1 else 250 if y==1 else
                          144 if v==y==0 else 122)
            rows.append([(h*c+(y-v)*d)/2 for c,d in
                         zip(diff(i,j,0),diff(i,j,1))])
    assert len(rows)==28+8*tips
    cols=list(zip(*rows))
    A=[[dot(x,y) for y in cols]+list(x) for x in cols]
    for i in range(n):
        piv=A[i][i]
        assert piv>0
        row=A[i]=[x/piv for x in A[i]]
        for j in range(n):
            if j!=i:
                c=A[j][i]
                A[j]=[x-c*y for x,y in zip(A[j],row)]
    G=[row[n:] for row in A]

    def recover(d):
        coeff=[dot(d,v) for v in zip(*G)]
        assert [dot(coeff,v) for v in cols]==d
        return coeff

    # Directions (p, sqrt(3)*q) on the boundary of the integer rectangle.
    grid=[(p,q) for p in range(-16,17) for q in range(-10,11)
          if abs(p)==16 or abs(q)==10]
    assert F(1)-F(3,4*16**2)>F(".998")**2
    assert b**4/6<F(".230")
    def form(target):
        x,y=(recover(d) for d in target)
        den=lcm(*(u.denominator for u in x+y))
        X,Y=([int(t*den) for t in row] for row in (x,y))
        out=[]
        for p,q in grid:
            r=[p*z+q*w for z,w in zip(X,Y)]
            # Use 230/1000 for extension, 167/1000 for compression.
            R=sum((z*(230 if z>=0 else 167))**2 for z in r)
            out.append((den,p*p+3*q*q,13*R,[(i,-z) for i,z in enumerate(r) if z<0]))
        return out

    def bound(data):
        # Bound in thousandths, taking a ceiling before directional rounding.
        result=0
        for den,d,R,neg in data:
            # 10^6 * sqrt(.13 * R/13 / 10^6), before division by den.
            loss=isqrt(10000*R)+1
            corr=sum(z*errors[i]**2 for i,z in neg)
            # (2*loss+corr)/(2*den*998*sqrt(d)) in thousandths.
            result=max(result,1+isqrt((2*loss+corr)**2//(d*(1996*den)**2)))
        return result

    if tips:
        forms=[form([diff(i,j,t) for t in (0,1)]) for i,j in edges]
        for _ in range(5):
            errors=[min(r,bound(data)) for r,data in zip(errors,forms)]
    def centred(i,t):
        return [sum(row)/4 for row in zip(*(diff(i,j,t) for j in range(4)))]
    ans=[bound(form([centred(i,t) for t in (0,1)])) for i in range(len(sites))]
    print("Centred radii (thousandths)",ans)
    assert max(ans[:8])<=80 and max(ans[8:])<=105


# Units .001 in the calculation of attractions.
@lru_cache(None)
def f(x):
    return score(max(1310,x),0)


def envelope(tips):
    # Express both configurations relative to the mean translation
    # on the highest complete row. All heights increase upwards.
    pts=[]
    for i in range(-7,tips+1):
        for j in range(-7,11):
            x=j*1000+(i%2)*500
            if i==1 and j%4==3:
                continue
            e=105 if i==1 else 80 if i>=-1 else 105+(-i-2)*122
            pts.append((x,866*i,e+1))
    assert 866**2*4<3*1000**2 and 4*(7*866+1)**2>3*(7000)**2
    assert 600+8*866-105-6*122>6600 and 7500-105-5*122>6600
    assert disk_tail(F("6.6"))<F(".004")
    assert disk_tail(F(2))<1
    assert f(0)+625000>=T
    # Width 2s. Use integer square roots with outward rounding.
    best=[0,0,0]
    count=0
    def check(x,y,s):
        nonlocal count
        count+=1
        total=4000
        forced=possible=0
        for u,v,e in pts:
            dx,dy=abs(x-u),abs(y-v)
            r=isqrt(max(0,dx-s)**2+max(0,dy-s)**2)-e
            high=isqrt((dx+s)**2+(dy+s)**2)+1+e
            if high<=945 or (r>=1083 and high<=1310):
                return
            if high<=1310:forced+=1
            if r<1083:possible+=1
            if forced>2:return
            total+=f(r)
        vals=[total+min(possible,k)*625000 if k>=forced else 0 for k in range(3)]
        if s>5 and any(x>y for x,y in zip(vals,best)):
            for dx in (-s//2,s//2):
                for dy in (-s//2,s//2):
                    check(x+dx,y+dy,s//2)
        else:
            for k,z in enumerate(vals):
                best[k]=max(best[k],z)
    for x in range(40,4000,80):
        for y in range(640,3000,80):
            check(x,y,40)
    assert (count,best)==[(2620,[1024697,2072072,2697839]),
                          (2500,[1267402,2504196,3216902])][tips]
    assert all(v<w for v,w in zip(best,([1030000,2080000,2700000],
                                           [1270000,2510000,3220000])[tips]))
    print("Core with",3*tips,"tips:",count,best)



def remote(level,eps):
    total=F(0)
    count=0
    for i in range(level,10):
        for h in range(-16,17):
            d=h*h+3*i*i
            if (h-i)%2 or not 16<d<=256:
                continue
            r=F(isqrt(d*T*T),2*T)
            D=r-eps-max(0,i-level-2)*F(".122")
            assert D>0
            total+=attraction(D)
            count+=1
    D=min(8-eps,F(".859")*8-eps+(level+2)*F(".122"))
    tail=disk_tail(D)
    print(level,count,int(total*T)+1,D,int(tail*T)+1,int((total+tail)*T)+1)
    return total+tail


def gaps():
    assert 4*F(".122")**2<3*F(".141")**2
    assert remote(1,F(".210"))<F(".099")
    assert remote(2,F(".750"))<F(".271")
    assert F(".105")+F(".105")+F(".54")==F(".75")
    assert F("1.732")-F(".105")-F(".08")==F("1.547")
    assert score(1547,0)<150000
    first=F(".01577")+3*(F(".178")-F(".099"))+2*(F(".194")-F(".150"))
    high=first+F(".02618")+2*(F(".465")-F(".271"))
    assert first>F(".34") and high>F(".75")
    assert score(1310,0)+score(2000,0)+1060<410000
    # d is the total degree. The extra orbits are outside the chosen core.
    A=[[1030,2080,2700],[1270,2510,3220]]
    for d,tips,num,cost,residual in [
            (0,0,0,1030,"0"),(1,0,3,3310,".015"),
            (2,0,1,3110,".187"),(2,0,2,3520,".194"),
            (2,0,3,3930,".865"),(2,1,1,3630,".36"),(2,1,2,4040,".75")]:
        assert cost==max(A[tips][d-j]+1005*j+410*(num-j)
                         for j in range(min(d,num)+1))
        margin=F("3.38159")+F(residual)-F(cost,1000)
        assert margin>F(".055")
        print("degree, tips, extras, gap in millionths",
              d,3*tips,num,margin*T)
    assert 2*(4*F("1.288873")+F(".015")-8*F(".445"))<F("3.223")
    assert F("3.223")<F("3.50318")
    assert 4*(F("5.155502")-7*F(".445")-U)*F("3.3808")<F("5.083")**2


def packing():
    # All coordinates are in 1/2000. Q is the unit of the rewards.
    Q=10**7
    R=9600
    scale=2000**6
    a=1060912*scale
    b=1060911*scale
    def score(d,D):
        # d,D squared endpoint radii in scaled units.
        if narrow:d=max(d,2620**2)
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
        d=[isqrt(1890**2-((j+1)*dy)**2)//dx for j in range(n)]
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
    for g in (700,1100):
        narrow=g==1100
        a0=[band(2*g,i,*st) for i,st in enumerate([(5,20),(8,16),(20,20),(20,40),(40,40),(40,40),(40,40)])]
        # Half-plane tail by disjoint disks of radius .44.
        t=F(min(R,2*g+7*1260),2000)-F(".44")
        fraction=F("1.060912")*Q/(2*F(".44")**2*t**4)
        tail=-(-fraction.numerator//fraction.denominator)
        assert sum(a0)+tail=={700:31314884,1100:11100928}[g]
        assert F(sum(a0)+tail,Q)+(F("2.27") if g==1100 else 0)<F("3.38158")
        print("packing",g,a0,tail,sum(a0)+tail,flush=True)


if __name__=="__main__":
    geometry()
    for t in (0,1):
        linear(t)
        envelope(t)
    gaps()
    packing()
