"""Two comparisons at an unlabelled closest pair. Run with assertions.
All recurrences, credits and interval calculations use integer arithmetic.
"""
from fractions import Fraction as F
from math import isqrt
from intrinsic import coslo, coshi

if not __debug__:
    raise RuntimeError("Enable assertions.")

D = 1000
Q = 10**8
R = 1850
p = F(11, 100)
cap = 1320
L = F("2.006")
N = 720
# widths in thousandths of the closest separation
grid = (list(range(1000, 1280, 2))+list(range(1280, 1400, 4))+
        list(range(1400, 1550, 6))+list(range(1550, R+1, 10)))
bands = list(zip(grid, grid[1:]))
U = Q*D*D

def ceil(z):
    return -((-z.numerator)//z.denominator)

def disk():
    # Integrate an angular minorant on disjoint radius-1/2 disks.
    x = F(250000, R*R)
    assert (F(9,2)-6*x+4*x*x-x**3)*(1-x)**2 >= 3*(1+2*x+x*x/3)
    w = F(R-500, D)
    assert w*w > 1
    exterior = ceil(Q*L*2/w**4*(1-1/(2*w*w)))
    # factor for half-angle, in units of Q
    pi = F('3.141593')
    mass = {}
    for v in range(R-500, R+500):
        t = F(v+1,D)
        mass[v] = int(Q*8*L/pi*(t**-6-F(3,4)*t**-8)*F(2*v+1,2*D*D)*Q)
    def credit(a,b):
        val = 0
        for v in range(max(R-500,b-499), a+499):
            h = min((Q**2*(250000-(t-r)**2))//(t*r)
                    for r in (a,b) for t in (v,v+1))
            z = isqrt(h)
            val += (z+z**3//(24*Q**2))*mass[v]
        return val//Q**2
    return exterior-credit(D,D), [credit(a,b) for a,b in bands]


def angles():
    # Cosine table: N bins on [0, pi].
    lo = [int(coslo(F(180*i,N))*Q) for i in range(N//2+1)]
    hi = [ceil(coshi(F(180*i,N))*Q) for i in range(N//2+1)]
    lo[0] = hi[0] = Q
    lo[N//2] = hi[N//2] = 0
    lo,hi = lo+[-v for v in hi[-2::-1]],hi+[-v for v in lo[-2::-1]]
    def separation(a,b):
        l,h = 0,N
        while h-l>1:
            mid=(h+l)//2
            if all((x*x+y*y-D*D)*Q < 2*x*y*lo[mid] for x in a for y in b):
                l=mid
            else:
                h=mid
        return l
    gaps = [[separation(a,b) for b in bands] for a in bands]
    assert min(map(min,gaps)) > 0
    return list(zip(lo[1:],hi[:-1])),gaps


def score(B, table, credit):
    # x = radius squared, h = twice the projection. Both in units 1/U.
    # B is 10^5 times beta. Round down a(v), up the other two terms.
    def W(x,h):
        v = 100*x+121*U//100-11*h  # 100 U times the shifted square
        assert v*100 >= 88*100*U
        x3 = x**3
        v3 = v**3
        first = (2*Q*U**3*(200000*x3-B*U**3)-1)//(100000*x3*x3)+1
        second = Q*(100*U)**3*(200000*v3-B*(100*U)**3)//(100000*v3*v3)
        third = (66*h*Q*U**3*(100000*x3-B*U**3)-1)//(10**7*x3*x3*x)+1
        return first-second+third

    # Symmetric reward on the lens. Interpolate separately in x and y.
    near = [(a*a*Q,b*b*Q) for a,b in bands if b<=cap]
    lens=[]
    bnd = {}
    def G(x,y):
        if (x,y) not in bnd:
            bnd[x,y] = bnd[y,x] = W(x,x+U-y)+W(y,y+U-x)
        return bnd[x,y]
    for i,(x,u) in enumerate(near):
        row=[]
        for j,(y,v) in enumerate(near):
            mx = max(G(x,y),G(u,y),G(x,v),G(u,v))
            # Lower second derivative -220 in either squared radius.
            rem = 220*Q*((u-x)**2+(v-y)**2)//(8*U**2)+1
            row.append((mx-credit[i]-credit[j]+1)//2+rem)
        lens.append(row)

    from bisect import bisect_left, bisect_right
    keys = [a for a,b in near]+[near[-1][1]]
    values=[]
    for low,high in table:
        row=[]
        for i,(a,b) in enumerate(bands):
            x,u=a*a*Q,b*b*Q
            # exact directed rounding in the cosine interval
            y=max(U,x+U-2*a*D*high)
            v=u+U-2*b*D*low
            best=0
            if y<=v:
                if i<len(near) and y<=keys[-1]:
                    j=max(0,bisect_left(keys,y)-1)
                    k=bisect_right(keys,v)
                    best=max(best,max(lens[i][j:k]))
                if i>=len(near) or v>=keys[-1]:
                    h=min(2*a*D*low,2*b*D*low)
                    t=min(u,max(2*a*D*high,2*b*D*high))
                    if i<len(near):
                        t=min(t,u+U-keys[-1])
                    if h<=t:
                        mx=max(W(x,h),W(u,h),W(x,t),W(u,t))
                        rem=Q*U**3*(750*(u-x)**2+(t-h)**2)//(8*x**5)+1
                        best=max(best,mx-credit[i]+rem)
            row.append(best)
        values.append(row)
    return values+values[::-1]


def sweep(values,gaps):
    n=len(bands)
    # Store column maxima, omitting nonpositive contributions.
    data=[[0]*(2*N+1) for i in range(n)]
    lists=[list(zip(data,g)) for g in gaps]
    min_gap=min(map(min,gaps))
    for i,row in enumerate(values,1):
        for j,q in enumerate(row):
            z=data[j]
            cur=z[i-1]
            if q>0:
                if i>min_gap:
                    cur=max(cur,q+max(t[i-d] for t,d in lists[j] if i>=d))
                else:
                    cur=max(cur,q)
            z[i]=cur
    return max(t[-1] for t in data)


def images():
    # Each pair of opposite copies at distance d=mP after rescaling by d.
    # F(t) = d^6 / alpha times the attraction, b = alpha/d^6.
    # Enclose z = (s/d)^2 and h = |horizontal separation|/d.
    # z in units 10^-4 and h in 10^-5. Energies in 10^-8.
    A=10**8
    def value(t,B):
        assert t>0
        t3=t**3
        return (2*t3-B*A*A)*A**3*Q//t3**2
    def pair(z,Z,h,H,b,B,i):
        result=0
        for s,t in ((h,H),(-H,-h)):
            l=A+i*i*z+20*i*s
            u=A+i*i*Z+20*i*t
            if i==0 or i==100:
                # concavity in r^-6
                result+=min(value(l,B),value(u,B))
            else:
                # derivative changes sign at r^6=b
                if l**3>=b*A*A:
                    result+=value(l,b)+1
                elif u**3<=b*A*A:
                    result+=value(u,b)+1
                else:
                    result+=(A*Q+b-1)//b
        return result
    for one in (True,False):
        floor=10**12
        if one:
            ranges=((a,a+1,k,k+10,106091000,106100000)
                    for a in range(7310,7762) for k in range(0,5000,10))
        else:
            # q=s/d in [0,.441], b in [0, 1.061/64].
            ranges=((j*j,(j+1)**2,j*k,(j+1)*(k+1),0,1657813)
                    for j in range(441) for k in range(100))
        for a,c,j,k,b,B in ranges:
            if one:
                par=a,c,10*j,10*k,b,B
            else:
                par=a//100,(c+99)//100,j,k,b,B
            m=3*pair(*par,0)+2*pair(*par,100)-2*pair(*par,11)-2*pair(*par,89)
            floor=min(floor,m)
        print("image lower bound",one,floor)
        assert floor>0


def scalar():
    lo,hi=F("1.06091"),F("1.061")
    assert lo/F(".838")**6 > F("3.06")
    assert hi/F(".838")**6 < F("3.08")
    assert F(".855")**2>=F(".731") and F(".881")**2<F(".7762")
    assert F(".881")/2<F(".441") and hi/64<F(".01657813")
    assert lo>2*F(".869")**6
    # One move for the initial reduction, then a force test in each window.
    t=F(1,100000)
    assert F(59,5)/(1-3*t)**14 < 12
    b=F("3.06")
    A=F("1.72")-F(".06")*6*t*156
    B=F("5.8656")+F(".06")*6*t*84
    assert A*b*b-B*b+2-t>F(".06") and 2*A*b>B
    curvature=12*(156*F("3.08")**2+84*F("3.08"))
    assert curvature<21000
    for eps,z,cost in [(t,3*t,".072"),(t/100,3*t/10,".008")]:
        assert p*(eps/z+10500*z)<F(cost)

    # Convexity for the far estimate and a cubic tangent in u=r^-2.
    m=F(R,D)
    assert 24*(m-p)**6>42*F("3.08")
    low=F('2.26894')
    assert 4*(6*p*p)**3 < 27*low*(L-2)**2
    # The box of any ordinary score has h <= u <= 1.022 x,
    # where x,u are the ends of a squared radial interval.
    assert all(F(b,a)**2<=F("1.022") for a,b in bands)
    assert 1-p*F("1.022")>F(".87")
    h=2*m
    assert 42*F("3.08")<130 and 336*F("3.08")<1035
    assert 260+24/F(".87")**5+p*h*1035<750
    assert p*p*24/F(".87")**5<1
    assert 260+24/F(".89")**5+2*p*24+p*1035+1<440

    # Seven neighbours would force a pair strictly too close.
    for a,b in [(".881","1.015"),(".869","1.001"),(".880","1.010"),(".868","1")]:
        a,b=F(a),F(b)
        assert all(x*x+y*y-2*x*y*coslo(F(360,7)) < a*a
                   for x in (a,b) for y in (a,b))
    assert hi < F('1.01')**6
    # The translation disks, and the two contact graphs.
    for cutoff,step,rho,eta in [
            ('1.140','.004','.30','.0000001'),('1.147','.008','.70','.00001')]:
        a,t,m,e=map(F,(cutoff,step,rho,eta))
        for r in (a-t,F("1.72")+t):
            assert 72*lo/r**8*(1-2*hi/r**6) > m
        assert m*t*t>4*e
    assert F('1.147')**2 < 2*F('.868')**2
    for lower,upper,n in [('.880','1.147',8),('.869','1.134',8),('.868','1.147',9)]:
        a,b=F(lower),F(upper)
        assert all(x*x+y*y-2*x*y*coslo(F(360,n)) < a*a
                   for x in (a,b) for y in (a,b))
    assert F('1.134')**6>2*hi
    print("separation, derivatives and graph bounds verified")


def finish(points):
    def bound(x):
        for (a,v),(b,w) in zip(points,points[1:]):
            # beta times this affine majorant decreases on both intervals.
            assert w<v and v < a*(v-w)/(b-a)
            if a<=x<=b:
                return x*(v-(x-a)*(v-w)/(b-a))
        raise ValueError(x)
    for s,b,limit,loss,cost in [
            (".881","2.26894","3.365","0.008","3.38212"),
            (".880","2.2844","3.265","0.072","3.38212"),
            (".869","2.46354","1.994","0.008",2+F(127,4608)),
            (".868","2.4806","1.878","0.072",2+F(127,4608))]:
        assert F("1.06091")/F(s)**6>=F(b)
        total=bound(F(b))
        assert total<F(limit) and F(limit)+F(loss)+F(".00001")<F(cost)
        print("distance, upper millionths",s,ceil(total*10**6))


if __name__=='__main__':
    scalar()
    images()
    tail,credit=disk()
    table,gaps=angles()
    print("bands, angles, exterior, least gap",len(bands),2*N,tail,min(map(min,gaps)))
    assert len(bands)==225 and 2*len(table)==1440 and tail==85873245
    points=[]
    for B,expected in [(226894,256782514),(246354,234574823),(308000,188808569)]:
        result=sweep(score(B,table,credit),gaps)
        assert result==expected
        beta=F(B,10**5)
        fixed=2-beta+12*p*(1-beta)
        points.append((beta,fixed+F(tail+result,Q)))
        print("beta in hundred thousandths, dynamic bound",B,result)
    finish(points)
