"""Intervals for the removal of a tip, Part XLIX.
Run with python -B tips.py. Angles in quarter degrees. Cartesian
projections in millionths. Tail bounds and scalar tests use fractions.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import isqrt
from intrinsic import coslo
from relocation import ceil

if not __debug__:
    raise RuntimeError("Enable assertions.")

S=10**6
a,b=980000,1020000
L,U=F('1.060911'),F('1.060912')
gap=1220000
cut=3500000
steps=((2,0),(1,1),(-1,1),(-2,0),(-1,-1),(1,-1))
# cosines at acute angles, reflection gives the full table
small=[(int(S*coslo(F(k,4))), ceil(S*(coslo(F(k,4))+F('.0000011')))) for k in range(361)]
small[0]=(S,S)
small[360]=(0,0)
cl=[x for x,y in small]+[-y for x,y in small[-2::-1]]
floorproj=[min(a*x,b*x)//S for x in cl]


def minor(ang):
    return abs((ang+720)%1440-720)


@lru_cache(None)
def project(ang,err):
    return floorproj[min(720,minor(ang)+err)]


def walk(A,path):
    x,y=A
    for k in path:
        u,v=steps[k]
        x,y=x+u,y+v
    return x,y


def rev(path):
    return tuple((3+i)%6 for i in path[::-1])


def legs(A,row):
    for e in product((1,2),repeat=row-A[1]):
        yield walk(A,e),e


def routes(A,B):
    # From the first full row to the given site in the full half-plane.
    x,y=B[0]-A[0],B[1]-A[1]
    assert y>=0 and not (x+y)%2
    if abs(x)>=y:
        flat=(0 if x>=0 else 3,)*((abs(x)-y)//2)
        drop=(1 if x>=0 else 2,)*y
        yield flat+drop
        if flat and drop:
            yield drop+flat
    else:
        rt=(1,)*((y+x)//2)
        lt=(2,)*((y-x)//2)
        yield rt+lt
        yield lt+rt
        yield (1,2)*min(len(rt),len(lt))+(1 if x>=0 else 2,)*abs(x)


def paths(Y,row,starts):
    for A,e in starts:
        for B,f in legs(Y,max(row,Y[1])):
            for m in routes(A,B):
                path=e+m+rev(f)
                if all((u-v)%6!=3 for u,v in zip(path,path[1:])):
                    yield path


@lru_cache(None)
def widths(z):
    t=[0]
    for u,v in zip(z,z[1:]):
        diff=min((u-v)%6,(v-u)%6)
        t.append(t[-1]+(33,44,11)[diff])
    return t


@lru_cache(None)
def chord(z):
    if not z:
        return 0
    t=widths(z)
    return max(sum(project(240*k-h,abs(u-w)) for k,u in zip(z,t))
               for w in t for h in range(0,1440,40))


def far(Y,row,anchor,xbound):
    # Compare a descendant of Y with the fixed anchor on the full row.
    x,n=Y
    j=max(0,row-n)
    d=(abs(x-anchor)+j)**2+3*max(0,n-row)**2
    return isqrt(390000**2*d)-xbound-b*j


def sites(row,anchor,xbound,first=0):
    # A bound for all omitted indices, then the individual cut.
    assert 390000*(29-abs(anchor))-xbound-b*(row-first) > cut
    assert (390000**2*3*(14-row)**2)>(xbound+cut)**2
    for n in range(first,14):
        for x in range(-28+n%2,29,2):
            Y=x,n
            f=far(Y,row,anchor,xbound)
            if f<cut:
                yield Y,max(gap,f)


def phi(d):
    return 2*U/d**6-L**2/d**12


def deriv(d):
    return 12*U/d**7-12*L**2/d**13


def lower_deriv(d):
    return 12*L/d**7-12*U**2/d**13


def exterior(lam):
    r=F(cut,S)
    w=r/F('.98')-F(1,2)
    return 2*U/F('.98')**6*(1+6*lam/r)*2*w**-4*(1-1/(2*w*w))


@lru_cache(None)
def price(d,projection,lam):
    if d>=cut:
        return 0
    r=F(d,S)
    assert d>=gap and 7*r**6>13*U
    x=F(projection,S)
    if x>=0 or lam==0:
        return ceil(S*(phi(r)+lam*deriv(r)*min(1,x/r)))
    # Monotone factors with opposite signs on intervals of width <= .001.
    cost=F(0)
    for i in range(d,cut,1000):
        t,u=F(i,S),F(i+1000,S)
        cost=max(cost,phi(t)+lam*lower_deriv(u)*x/u)
    return ceil(S*cost)


def paths_at_leaf(Y,h):
    # Coordinates relative to O. All sites with n >= h are present.
    w=list(paths(Y,h,[(A,t) for A,t in legs((0,0),h)]))
    x,n=Y
    if n==0 and abs(x)==2:
        w.append((0 if x>0 else 3,))
    if n==1 and abs(x)==1:
        w.append((1 if x>0 else 2,))
    return set(w)


@lru_cache(None)
def detour(z):
    # Unit directions with known first turn from O to its right lower neighbour.
    t=widths(z)
    assert z[0] in (0,1,2,3)
    return [(w,h,sum(project(240*k-h,abs(u-w)) for k,u in zip(z,t))) for w in t for h in range(0,1440,20)]


def leaf(h,stride=4):
    # h=0 O is on full row, h=1 on the upper row
    A,B=(960,1176) if h==0 else (1072,1388)
    base=F(1)+phi(F(3))+exterior(0)
    initial=ceil(S*base)
    totals={t:initial for t in range(A,B,stride)}
    assert (B-A)%stride==0
    for n in range(h-1,14):
        for x in range(-28+n%2,29,2):
            Y=x,n
            if Y==(0,0) or (n==-1 and abs(x)==1):
                continue
            d=far(Y,h,1 if h else 0,b*(h+1))
            if d>=cut:
                continue
            zlist=paths_at_leaf(Y,h)
            assert zlist
            for z in zlist:
                assert walk((0,0),z)==Y
            lower=max(d,gap,max(chord(z) for z in zlist)-b)
            if lower>=cut:
                continue
            for t in totals:
                if n==0 and abs(x)==2:
                    r=0 if x>0 else 720
                    if minor(t+stride//2-r)+stride//2+(11 if x>0 else 22)<=292:continue
                mn=lower
                for z in zlist:
                    e=abs(z[0]-1)*11
                    ang=t+stride//2+720
                    add=e+stride//2
                    val=max(v+project(ang-j,add+w) for w,j,v in detour(z))
                    mn=max(mn,val)
                if Y==(5,1):
                    angle=240+1440-t
                    d2=max(i*i+j*j-2*i*j*cl[angle]//S for i,j in product((a,b), repeat=2))
                    # |Z-Y| and |Y-A| differ by a vector of norm at most .154
                    v=2*gap**2+2*a*a-d2-308000*gap
                    mn=max(mn,isqrt(max(0,v)))
                if mn<cut:
                    k=price(mn,cut,F(0))
                    totals[t]+=k
    key=max(totals,key=totals.get)
    print("leaf",h,key,totals[key],initial)
    assert totals[key]<3340000
    return totals


def upper_x(z,tilt):
    # CB is fixed at 120 degrees plus tilt from the force axis.
    t=widths(z)
    if z[:2]==(1,2):
        err=[abs(t[1]-u) for u in t]
    elif z[0]==1:
        err=[44+u for u in t]
    else:
        assert z[0]==0
        err=[55+u for u in t]
    return -sum(project(240*k+tilt+720,e) for k,e in zip(z,err))


def find_ear(tilt):
    starts=[(A,(1,)+z) for A,z in legs((1,1),2)]
    starts+=[(A,(0,)+z) for A,z in legs((2,0),2)]
    for Y,f in sites(2,0,2*b):
        if Y in [(0,0),(-2,0),(-1,1),(1,1),(2,0)]:
            continue
        paths_here=list(paths(Y,2,starts))
        if Y==(-3,1):
            paths_here.append((1,2,3,4))
        if Y==(-4,0):
            paths_here.append((1,2,3,4,4))
        if Y==(3,1):
            paths_here.append((0,1))
            f=max(f,1670000)
        if Y==(4,0):
            paths_here.append((0,0))
        if Y==(5,1):
            paths_here.append((0,1,0))
        if Y==(6,0):
            paths_here.append((0,1,0,5))
        assert paths_here
        for z in paths_here:
            assert walk((0,0),z)==Y
        r=max([f]+[chord(z) for z in paths_here])
        x=min(upper_x(z,tilt) for z in paths_here)
        yield Y,r,x


def ear(tilt,lam,debug=False):
    # Nonnegative projections of XC and XE.
    assert 55<=tilt<=76
    c=-cl[720-(240+tilt-44)]
    assert F(c,S)>=0
    contacts=2+lam*deriv(F('1.02'))*(1+F(c,S))
    total=0
    for Y,r,x in find_ear(tilt):
        val=price(r,x,lam)
        total+=val
        if val and debug:
            print(Y,r,x,val)
    tail=exterior(lam)
    images=phi(F(3))
    force=lam*F(".40")/F(".98")
    loss=contacts+F(total,S)+tail+images+force
    assert loss<F("3.30")
    print('ear',tilt,lam,ceil(contacts*S),total,ceil(tail*S),ceil(images*S),ceil(force*S),ceil(loss*S))
    return loss


def single_view(t,minimum):
    # Coordinates relative to X (t=0) or Y (t=1).
    row=2+t
    starts=[]
    if not t:
        origins=[((1,1),(1,)),((2,0),(0,)),((3,-1),(5,0))]
        special={(3,-1):(5,0)}
    else:
        origins=[((0,2),(2,1)),((1,1),(1,)),((2,0),(0,))]
        special={(0,2):(2,1),(2,2):(1,1)}
    special.update({(3,1):(0,1),(4,0):(0,0),(5,1):(0,1,0),(6,0):(0,1,0,5)})
    for O,p in origins:
        assert walk((0,0),p)==O
        starts.extend((A,p+z) for A,z in legs(O,row))
    out={}
    for T,f in sites(row,-t,(2+t)*b,t-1):
        x,y=T
        j=row-y
        if j>0 and -2-t-j<x<j-t:
            continue
        if T in [(1,1),(2,0)]:
            continue
        paths_here=list(paths(T,row,starts))
        if T in special:
            paths_here.append(special[T])
        assert paths_here
        for z in paths_here:
            assert walk((0,0),z)==T
        r=max([f,minimum]+[chord(z) for z in paths_here])
        if T in [(3,1),(3,-1) if not t else (0,2)]:
            r=max(r,1673000)
        if r<cut:
            out[x+t,y+1-t]=r
    return out


@lru_cache(None)
def arc(m,e):
    # m is the centre of an angular interval of half width e.
    # First coordinate parallel to AL, second along heading 150 degrees.
    return project(m,e), -project(m+720,e), project(m-360,e), -project(m+360,e)


def plus(U,V):
    return tuple(i+j for i,j in zip(U,V))


def minrad(W):
    l,h,u,v=W
    return isqrt(max(0,l,-h)**2+max(0,u,-v)**2)


def cluster(bounds,minimum):
    # Joint prices at L, M, N and the next left neighbour in each row.
    main=[(-3-j,2-j) for j in range(3)]
    side=[(x-2,y) for x,y in main]
    outer=[]
    for k in range(4):
        omit=set(main+side[:k])
        outer.append(sum(price(r,cut,F(0)) for row in bounds
                         for T,r in row.items() if T not in omit))
    worst=[0]*4
    count=0
    for i,j,h in product(range(198,284,4),repeat=3):
        # Three turns in [49,71] degrees with bin width 1 degree.
        box=(a,b,0,0)
        for z,e in [(i,2),(i+j,4),(i+j+h,6)]:
            box=plus(box,arc(z,e))
        x,X,y,Y=box
        assert y>0
        need=minimum**2-max(x*x,X*X)
        if need>Y*Y:
            continue
        box=x,X,max(y,isqrt(max(0,need))),Y
        count+=1
        sums=[0]*4
        for t in range(2):
            cur=box if t==0 else plus(box,arc(i+j+h-240,6+22))
            for n in range(3):
                if n:
                    cur=plus(cur,arc(0,33*n))
                for W,T in [(cur,main[n]),(plus(cur,arc(240,33*n+22)),side[n])]:
                    r=max(minrad(W),bounds[t].get(T,cut))
                    amount=price(r,cut,F(0))
                    for k in range(n+1,4):
                        sums[k]+=amount
        worst=[max(u,v) for u,v in zip(sums,worst)]
    assert count>0
    print('left boxes',count,'remaining core',outer,'six sites',worst)
    return max(u+v for u,v in zip(outer,worst))


def pair(minimum=1590000):
    bounds=[single_view(t,gap) for t in range(2)]
    # Only X to the first left site is tested beyond 1.22.
    assert (-3,2) in bounds[0]
    bounds[0][-3,2]=max(minimum,bounds[0][-3,2])
    core=cluster(bounds,minimum)
    far=2*exterior(0)
    cross=2*phi(F('2.98'))
    loss=5+F(core,S)+far+cross
    print('double',minimum,core,ceil(S*far),ceil(S*cross),ceil(S*loss))
    assert loss<F('6.76')


def checks():
    assert 7*F('1.02')**6<13*L
    assert U/F('.98')**6<F('1.20')
    m=12*(156*F('1.20')**2+84*F('1.20'))
    t=F('.00003')
    assert F(1,3)+m*t/2<F('.40')
    assert 4*a*a-b*b>1673000**2
    assert (b-a)**2+2*b*b*(S-cl[33])//S+1<154000**2
    assert max(i*i+j*j-2*i*j*cl[292]//S for i,j in product((a,b),repeat=2))<gap**2
    assert F('3.34')+F('.00001')<F('3.38212')
    assert F('6.76')+F('.00001')<2*F('3.38212')
    print('constants PASS')


if __name__=='__main__':
    checks()
    leaf(0)
    leaf(1)
    ear(72,F('.34'))
    pair()
