"""Rational checks for seven neighbours, graph reduction and angular prices.
Part XLVIII. Run with python -B coordination.py in the research directory.
"""
from fractions import Fraction as F
from math import isqrt
from functools import lru_cache
from itertools import product
from relocation import bands, angles, ceil, Q, N, sweep
from elastic import floor_price, cos_bounds, S
from intrinsic import coslo, coshi

if not __debug__:
    raise RuntimeError("Please enable assertions.")

lo, hi, p = F("1.060911"), F("1.060912"), F(".04")
R=F("1.85")


def disks(s):
    # Radii in units of the lower separation s. Only known sites can
    # require disk credits beyond 1.85.
    a=F(s,1000)
    L=hi/a**6*(2+12*p/(R*a)+12*p**2/(R*a)**2)
    w=R-F(1,2)
    total=ceil(Q*L*2/w**4*(1-1/(2*w*w)))
    pi=F('3.141593')
    mass={}
    for v in range(1350,2850):
        t=F(v+1,1000)
        mass[v]=int(Q**2*8*L/pi*(t**-6-F(3,4)*t**-8)*F(2*v+1,2000000))
    @lru_cache(None)
    def credit(a,b):
        val=0
        for v in range(max(1350,b-499),a+499):
            h=min((Q**2*(250000-(t-r)**2))//(t*r)
                  for r in (a,b) for t in (v,v+1))
            z=isqrt(h)
            val+=(z+z**3//(24*Q**2))*mass[v]
        return val//Q**2
    def known(l,u):
        a,b=l*1000//s,(u*1000+s-1)//s
        return min(credit(x,min(x+4,b)) for x in range(a,b,4))
    prices=[known(l,u) for l,u,_,_ in positions(s)]
    return total-prices[0]-2*sum(prices[1:]), [credit(a,b) for a,b in bands]


def positions(s):
    if s==880:
        return [(963,1022,0,0),(s,928,59,69),(1496,1622,36,41),(1872,2000,11,14)]
    return [(935,1010,0,0),(s,928,58,70),(1450,1609,35,41),(1817,1978,11,15)]


def exterior(s,table,gaps):
    tail,credits=disks(s)
    # certified cosine lower and upper at every quarter degree
    cl=[Q]+[b[0] for b in table]
    ch=[b[1] for b in table]+[-Q]
    D=10**16
    def attraction(x):
        # lower bound, squared distance x/D
        t=x**3
        return (Q*D**3*(2*1060911*10**6*t-1060912**2*D**3))//(10**12*t*t)
    @lru_cache(None)
    def base(r):
        u=F(r,10**6)
        A=ceil(Q*(2*hi/u**6-lo**2/u**12))
        fmin=12*lo/u**7-12*hi**2/u**13
        fmax=12*hi/u**7-12*lo**2/u**13
        return 3*A,(Q*p*fmin).__floor__(),ceil(Q*p*fmax)
    @lru_cache(None)
    def value(r,i):
        a,b,c=base(r)
        square=r*r*10**4+16*10**12
        h=8*r*cl[abs(i-360)]
        f=max(b*cl[i],b*ch[i],c*cl[i],c*ch[i])
        # The error in the lower sine is below 0.0000012.
        return a-attraction(square-h)-attraction(square+h)+(f+Q-1)//Q+2600
    def blocked(a,b,i):
        # Distances here are in millionths.
        for t,u,j,k in positions(s):
            gap=max(abs(i-4*k),abs(i+1-4*j))
            if all((x*x+y*y-(1000*s)**2)*Q<2*x*y*cl[gap]
                   for x in (a,b) for y in (1000*t,1000*u)):
                return True
        return False
    rem=[]
    for j,(a,b) in enumerate(bands):
        width=F((b-a)*s,10**6)
        correction=(10000*F(868000,a*s)**8*width**2 + 25*F(".004364")**2)/8
        rem.append(ceil(Q*correction)-credits[j])
    values=[]
    for i in range(N):
        row=[]
        for j,(l,h) in enumerate(bands):
            a,b=l*s,h*s
            best=0
            if not blocked(a,b,i):
                best=max(0,max(value(a,i),value(b,i),value(a,i+1),value(b,i+1))+rem[j])
            row.append(best)
        values.append(row)
    bound=sweep(values+values[::-1],gaps)
    print('exterior',s,'disk, recurrence and total',tail,bound,tail+bound,flush=True)
    return F(tail+bound,Q)


def sine(a):
    return coslo(abs(90-a))


def sin_up(a):
    return coshi(abs(90-a))


def geometry(s):
    (l,b,_,_),*rows=positions(s)
    A=F(51) if s==880 else F("50.89")
    for c,h in [(b,A),(l,(360-5*A)/2)]:
        assert all(x*x+y*y-2*x*y*coslo(h)<s*s
                   for x,y in product((s,c),(s,b))), (s,c,h)
    assert b*coshi(A)<l
    for k,(r,t,i,j) in enumerate(rows,1):
        a=k*A
        z=360-(7-k)*A
        assert k==1 or 2*l*sine(a/2)>r, (s,k,r)
        assert 2*b*sin_up(z/2)<t, (s,k,t)
        assert l*sine(z)*coslo(i)>(b-l*coslo(z))*sin_up(i), (s,k,i)
        assert b*sin_up(a)*coshi(j)<(l-b*coshi(a))*sine(j), (s,k,j)
    assert F(s,b)*coslo(6)>F(".85") and sine(58)>F(".848")
    if s==880:
        assert (2000-2*l*coslo(27))**2+(b*(sin_up(27)+sin_up(3)))**2<s*s
    avg=F(886859 if s==880 else 876446,10**6)
    x=F("3.141593")/7
    assert 2*b*(x-x**3/6+x**5/120-x**7/5040+x**9/362880)<1000*avg
    return avg


def force(r):
    return 12*hi/r**7-12*lo**2/r**13


def upper(x):
    return 2*hi/x**3-lo**2/x**6


def lower(x):
    return 2*lo/x**3-hi**2/x**6


def trials(s):
    avg=geometry(s)
    a,b=map(lambda i:F(i,1000),positions(s)[0][:2])
    price,slope,spoke,rings,far,limit=map(F,
        ("-3.66",130,"1.036",".530","5.277","3.314") if s==880 else
        ("-5.16",159,"1.006",".635","5.460","1.972"))
    assert 1+3*p*p/a+p*force(b)<spoke
    assert 7*b**6<13*lo
    for j in range(100*s,92800):
        x,y=F(j,100000),F(j+1,100000)
        q=x*x+p*p+2*p*x*F(".848")
        assert 4*upper(y*y)-2*lower(q)+F(".85")*p*force(y)<price+slope*(x-avg), (j,s)
    assert 4*(F("1.45")-2*p)**6>7*hi
    total=0
    for z,_,_,_ in positions(s)[2:]:
        r=F(z,1000)
        total+=2*upper(r*r)+(2*p+3*p*p/r)*force(r)
    assert total<rings, (s,float(total))
    correction=0
    if s==880:
        correction=F(".1")
        assert (4*p*12*hi/F("2.032")**7*F(7,6)+
                4*p*p*84*hi/F("1.298")**8*F(8,7))<correction
    assert p*F(".072")/(F(".11")*F(s,1000))<F(".031")
    assert far+price+spoke+rings+correction+F(".031")==limit
    assert limit+F(".00001")<(F("3.38212") if s==880 else 2+F(127,4608))
    print('seven trials',s,'mean below',limit,flush=True)


def derivatives():
    assert 7*F("1.11")**6<13*lo
    assert 12*hi*6/13/F("1.11")**7<3
    for t,h,f in [(".868",1275,86),(".828",2468,160)]:
        r=F(t)
        assert max(156*hi**2/r**14,84*hi/r**8)<h
        assert max(12*hi**2/r**13,12*hi/r**7)<f
    r=F(".868")
    assert max(2184*hi**2/r**15,672*hi/r**9)<20560
    assert 3*1275+2*2468+p*20560<10000
    assert 2*(160*p+2468*p*p)+86*p<25
    assert 2*160*p*F(868,828)*F(".0000012")<F(2600,Q)
    assert F("3.141593")/720<F(".004364")
    assert 156*hi**2<84*lo*F("1.298")**6
    print('derivatives PASS',flush=True)


def sector(top,k,slack):
    # Angles below pi/3 after clipping the spoke and rim lengths.
    stack=[((S,top),(S,top),(868000,S))]
    count=0
    while stack:
        box=stack.pop()
        (a,A),(b,B),(c,C)=box
        w=floor_price(a,A)+floor_price(b,B)+2*floor_price(c,C)
        t=min(700000,slack+k*w//200)
        m=cos_bounds(-t)[0]
        if all(S*(x*x+y*y-c*c)<=2*x*y*m for x,y in product((a,A),(b,B))):
            count+=1
            continue
        j=max(range(3),key=lambda i:box[i][1]-box[i][0])
        x,y=box[j]
        z=(x+y)//2
        assert x<z<y,(box,t)
        for e in ((x,z),(z,y)):
            stack.append(box[:j]+(e,)+box[j+1:])
    return count


def graph():
    for a,c,d,u in [('51','52.5','.885','1.022'),('50.89','52.775','.890','1.010')]:
        a,c,d,u=map(F,(a,c,d,u))
        assert 5*a+2*c==360 and c>a
        assert 2*sin_up(c/2)<d
        assert F(868,1310)>2*coshi(c)-1
        assert (d*F('1.31'))**2<2*F('.868')**2
        assert d**3*F('1.31')<u
        assert d**(1 if a==51 else 2)*F('1.147')<u
    assert 36*F('.31')**2/F('1.31')**8<F('.445')
    assert F('1.31')**2<3*F('.868')**2
    pi=F('3.141592')
    for t,k,b,n in [(1310000,89,21000,53822),(1310000,35,140000,1223),
                    (1147000,38,61000,51780)]:
        count=sector(t,k,b)
        print('sector',t,k,b,count,flush=True)
        assert count==n
    assert pi/3-7*F('.021')>F('.89')*F('1.01')
    assert 2*pi/3-8*F('.14')>F('.35')*F('2.64')
    assert pi/3-F('.14')>F('.35')*F('1.63')
    assert pi/3-7*F('.061')>F('.38')*F('1.63')
    assert F('.45')*F('1.01')==F('.445')+F('.0095')
    assert F('.45')*F('.62')==F('.279')
    print('replacement lengths and excess-degree charges PASS')


def boundary():
    # Cyclic angular charge for a centre with few contacts.
    a=F(98,100)
    R=F("1.92")
    L=hi/a**6*2
    w=R-F(1,2)
    total=ceil(Q*L*2/w**4*(1-1/(2*w*w)))
    pi=F('3.141593')
    mass={}
    for v in range(1420,2420):
        t=F(v+1,1000)
        mass[v]=int(Q**2*8*L/pi*(t**-6-F(3,4)*t**-8)*F(2*v+1,2000000))
    @lru_cache(None)
    def credit(a,b):
        val=0
        for v in range(max(1420,b-499),a+499):
            h=min((Q**2*(250000-(t-r)**2))//(t*r)
                  for r in (a,b) for t in (v,v+1))
            z=isqrt(h)
            val+=(z+z**3//(24*Q**2))*mass[v]
        return val//Q**2
    assert total==88606710
    assert F('1.704')*a<F('1.67') and F('1.642')*a<F('1.61') and F('1.459')*a<F('1.43')
    # A cyclic angular bound. A row carries its doubled-endpoint reward.
    for start,rate,known in [(1704,1070,0),(1642,1665,55500),(1459,4515,140000)]:
        rings=[]
        if known:
            rings.append((1000,1041,known*100))
        for u in range(start,1920,4):
            v=min(u+4,1920)
            r=F(98*u,100000)
            cost=ceil(Q*upper(r*r))-credit(u,v)
            if cost>0:
                rings.append((u,v,cost))
        for i,(x,X,c) in enumerate(rings):
            for y,Y,d in rings[:i+1]:
                angle=F(c+d,200*rate)
                assert angle<90
                m=coslo(angle)
                assert all(t*t+r*r-2*t*r*m<10**6
                           for t in (x,X) for r in (y,Y)), (start,x,y,c,d,float(angle))
        lim=total+360*rate*100
        print('cyclic bound',start,len(rings),lim,lim-2*known*100)
        if start==1704:
            assert 1+2*upper(F('1.22')**2)+F(lim,Q)<F('3.38')
        elif start==1642:
            assert lim-2*known*100<138000000
        else:
            assert lim-known*100<238000000
    l,h=F('.98'),F('1.02')
    assert F('1.22')**2<2*l*l
    assert 2*h*sin_up((360-5*F('57.42'))/2)<F('1.22')
    assert max(x*x+y*y-2*x*y*coslo(73) for x,y in product((l,h),repeat=2))<F('1.22')**2
    assert 3*F('.048')*180/F('3.141592')<F("8.3")
    assert 180+F("8.3")-73+F("8.3")<124
    assert 180+F("8.3")-73<116 and 73-F("8.3")>64
    assert l*(sine(64)+sine(56))>F("1.67")
    assert F(".836")**2<l*l-h*h/4
    assert F(".834")**2<F(".965")**2*F(3,4)
    assert 4*F('.78')-h>F("1.67")
    print('boundary clearance PASS',flush=True)


if __name__=='__main__':
    derivatives()
    table,gaps=angles()
    cl=[Q]+[b[0] for b in table]
    ch=[b[1] for b in table]+[-Q]
    assert all(0<=y-x<=120 for x,y in zip(cl,ch))
    for s,target in [(880,527644683),(868,545929757)]:
        trials(s)
        assert exterior(s,table,gaps)==F(target,Q)
        assert target<Q*F("5.277" if s==880 else "5.460")
    graph()
    boundary()
