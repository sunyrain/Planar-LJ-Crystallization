"""Direction cones for prescribed independent position errors.
Read source/noise.tex. Every accepting test is an integer inequality.
"""
import sys
from fractions import Fraction as F
from math import isqrt
from stationary import Q,centres,BASE
from exact import A0,A1,floor,ceil
from observables import P,trig

if not __debug__:
    raise SystemExit("Enable Python assertions.")

def options(p,delta,cmin=114,cmax=130,*,general=False):
    """At each particle return mandatory and optional terms.
    A term is (x,y,D,s,c) with direction (x,y)/D and upper bounds
    s/P and c/P for |sin(change)| and 1-cos(change).
    """
    n=len(p)//2
    low=floor(max(0,A0*cmin*Q/100-2*delta)**2)
    high=ceil((A1*cmax*Q/100+2*delta)**2)
    out=[([],[]) for _ in range(n)]
    assert general or 2*delta < A0*cmin*Q/100
    k=(2*delta)**2
    for i in range(n):
        for j in range(i):
            x,y=p[i]-p[j],p[i+n]-p[j+n]
            d=x*x+y*y
            assert d>k and (general or d>k*100)
            if d>high:continue
            a,b=x*(x*x-3*y*y),y*(3*x*x-y*y)
            D=d**3
            t=k*(18*d*d-48*d*k+32*k*k)
            if d>k*100:
                assert 0<=t<D
                sd=isqrt((P**2*t*(2*D-t))//(D*D))+1
                cd=(P*t+D-1)//D
            else:
                # The input utility allows arbitrary larger angular errors.
                assert general
                sd,cd=P,2*P
            vector=a*a-b*b,2*a*b,D,sd,cd
            out[i][int(d>=low)].append(vector)
            out[j][int(d>=low)].append(vector)
    assert general or all(req for req,_ in out)
    return out

def lower(axis,opts):
    """Lower bound in units of 1/P, minimizing over optional neighbours."""
    a,b=axis
    sz=isqrt(P*P*(a*a+b*b))+1
    def value(v):
        x,y,d,s,c=v
        z=a*x+b*y
        return max(-sz,(P*z-max(0,z)*c-abs(a*y-b*x)*s)//d)
    req,opt=opts
    z=sum(map(value,req))
    k=len(req)
    m=z//k if k else 0
    for r in sorted(map(value,opt)):
        k+=1
        z+=r
        m=min(m,z//k)
    return m

def parts(p,delta,flip,wl=50,wh=150):
    n=len(p)//2
    s=sum(p[:n])
    dx=[n*x-s for x in p[:n]]
    a=floor(A0*Q*n*wl/100)
    b=ceil(A1*Q*n*wh/100)
    parts=[]
    for sign in (-1,1):
        cuts=[(sign*x-2*n*delta,sign*x+2*n*delta) for x in dx]
        levels=sorted({a,b}|{r for c in cuts for r in c if a<=r<=b})
        levels+= [F(u+v,2)for u,v in zip(levels,levels[1:])]
        masks=set()
        for r in levels:
            masks.add(tuple(2 if r<l else 0 if r>h else 1 for l,h in cuts))
        parts.append((sign==1 and flip,masks))
    return parts

def axis(p,opts,flip):
    n=len(p)//2
    s=sum(p[:n])
    def field(v,rev):
        req=v[0]
        if not req:
            return (0,0)
        a,b=map(sum,zip(*[(P*x//d,P*y//d) for x,y,d,*_ in req]))
        z=-1 if rev else 1
        return z*(a//len(req)),z*(b//len(req))
    vectors=[field(l,x*n>s and flip) for x,l in zip(p[:n],opts)
             if abs(n*x-s)>A0*Q*n]
    if vectors:
        u,v=map(sum,zip(*vectors))
        if u or v:
            return u,v
    return (1,0)

def valid(uv,parts,opts,k):
    assert 0<k<30
    u,v=uv
    c,s,err=trig(k*500000)
    a=floor((s-err)*P)
    b=ceil((c+err)*P)
    assert a>0 and b>0
    for rev,masks in parts:
        for sign in (-1,1):
            x,y=a*u-sign*b*v,a*v+sign*b*u
            norm=(-x,-y) if rev else (x,y)
            cost=[lower(norm,o) for o in opts]
            for mask in masks:
                if sum(z if t==2 else min(z,0) if t else 0
                       for z,t in zip(cost,mask))<=0:return False
    return True

def run(p,flip,d,k):
    delta=ceil((A1*F(d,100)+F(11,100000))*Q)
    opts=options(p,delta)
    ps=parts(p,delta,flip)
    uv=axis(p,opts,flip)
    assert valid(uv,ps,opts,k)
    return opts

def order_bounds(opts,h=6):
    n=len(opts)
    assert h>=1
    m=0
    for o in opts:
        if not o[0]:
            continue
        u,v=map(sum,zip(*[(P*x//z,P*y//z)for x,y,z,*_ in o[0]]))
        if u or v:
            r=isqrt(u*u+v*v)+1
            m+=max(0,lower((u,v),o)//r)
    m2=0
    # Directions have covering radius at most 1/(2h) radians.
    for j in range(-h,h+1):
        a,b=h,j
        for k in range(4):
            r=isqrt(P*P*(a*a+b*b))
            m2=max(m2,ceil(F(-P*sum(lower((a,b),o) for o in opts),r)))
            a,b=-b,a
    return F(m,n*P), F(m2,n*P)*F(8*h*h,8*h*h-1)

def table():
    result=['N,start,percent,angle_lower,angle_upper,L_lower,G_upper']
    for (n,t),p in centres():
        if t!='tilt_30' and (n,t)!=(37,'offset_30'):
            continue
        flip=n>=50 or t=='offset_30'
        angles=((3,5,8,10) if not flip else (5,8,10,13) if n==37 else
                (7,10,12,14) if n==50 else (4,7,9,11))
        for d,k in enumerate(angles,1):
            opts=run(p,flip,d,k)
            row=[n,t,d,30-k if flip else 0,30 if flip else k]
            if n==397:
                l,g=order_bounds(opts)
                l0,g0=(('0.9578','0.1221'),('0.9287','0.2405'),
                       ('0.8866','0.3556'),('0.8298','0.4672'))[d-1]
                assert l>F(l0) and g<F(g0)
                row.extend([l0,g0])
            else:
                row.extend(['',''])
            result.append(','.join(map(str,row)))
    assert len(result)==61
    return '\n'.join(result)+'\n'

if __name__=='__main__':
    data=table()
    path=BASE/'data/noise.csv'
    if sys.argv[1:]==['--write-new']:
        with path.open('x') as f:
            f.write(data)
    else:
        assert len(sys.argv)==1 and data==path.read_text()
    print('PASS position-error bounds, all 60 cases')
