"""Validated convex neighbourhoods and certified orbits for a second coordinate list."""
import csv
import json
import sys
from math import isqrt,lcm
from fractions import Fraction as F
from pathlib import Path

from threadpoolctl import threadpool_limits
from exact import bounds
from stationary import BASE,Q,M,EG,TAGS,SIZES,assemble,propose_factor,check_factor,centres,records

if not __debug__:
    raise SystemExit('Enable Python assertions.')

H=10**6
K=10**8
KEYS=[(110,'random_a'),(169,'random_b'),(217,'random_b')]+[
    (n,'random_'+s) for n in (271,331,397) for s in 'ab']

def extras():
    data=json.loads((BASE/'data/additional.json').read_bytes())
    assert [(n,t) for n,t,_ in data]==KEYS
    for n,t,p in data:
        assert len(p)==2*n and all(type(x) is int and abs(x)<=32*Q for x in p)
        yield (n,t),p

def read_second():
    inp={}
    with (BASE/'data/second.csv').open() as f:
        for r in csv.DictReader(f):
            pts=inp.setdefault((int(r['N']),r['start']),[])
            assert int(r['atom'])==len(pts)
            pts.append((F(r['x']),F(r['y'])))
    assert set(inp)=={(n,t) for n in SIZES for t in TAGS}
    for (n,t),pts in inp.items():
        assert len(pts)==n
    return {k:[u for col in zip(*pts) for u in col] for k,pts in inp.items()}

def align(p,raw):
    # Exact translation/rotation minimization for fixed labels.
    n=len(p)//2
    d=lcm(*(v.denominator for v in raw))
    q=[int(v*d) for v in raw]
    ax,bx=sum(p[:n]),sum(p[n:])
    ay,by=sum(q[:n]),sum(q[n:])
    x,y=[n*u-ax for u in p[:n]],[n*u-bx for u in p[n:]]
    u,v=[n*z-ay for z in q[:n]],[n*z-by for z in q[n:]]
    a=sum(i*k+j*l for i,j,k,l in zip(x,y,u,v))
    b=sum(i*l-j*k for i,j,k,l in zip(x,y,u,v))
    e=sum(i*i+j*j for i,j in zip(x,y))*d*d+sum(k*k+l*l for k,l in zip(u,v))*Q*Q
    num=e-2*Q*d*isqrt(a*a+b*b)
    assert 0<=num*10**10<121*(n*Q*d)**2
    # Check also the exact energy of this input, independently of the reported statistic.
    value=0
    U=d**6
    for i in range(n):
        for j in range(i):
            r=(q[i]-q[j])**2+(q[i+n]-q[j+n])**2
            assert r*100>81*d*d
            g=r**3
            value+=EG*U*(U-2*g)//(g*g)
    return F(value,EG),F(value+n*(n-1)//2,EG)

def envelope(p,a,delta,sign=-1):
    """Compute an outward bound W on changes of the Hessian. Return A+sign*W.
    The floor on each matrix component is separately allowed in check_factor.
    """
    n=len(p)//2
    b=[row[:] for row in a]
    assert delta>0 and Q%H==0
    c0=K*H**16*14*12
    c1=K*H**10*8*12
    c2=K*H**17*224*12
    c3=K*H**11*80*12
    for i in range(n):
        for j in range(i):
            x,y=p[i]-p[j],p[i+n]-p[j+n]
            u=isqrt(x*x+y*y)//(Q//H)
            l,h=u-delta,u+1+delta
            assert l>9*H//10
            q=1+max(c0//l**16-c1//h**10,c1//l**10-c0//h**16)
            d=1+max(c2//l**17-c3//h**11,c3//l**11-c2//h**17)
            assert q>0 and d>0
            # delta/H times [ q/K * (3r+2delta/H) I + d/K * zz^t ].
            c=sign*M*delta
            f=H*K*Q*Q
            z=(3*(u+1)+2*delta)*q*(Q*Q//H)
            xx=c*(z+d*x*x)//f
            xy=c*d*x*y//f
            yy=c*(z+d*y*y)//f
            for r,s,e in ((0,0,xx),(0,n,xy),(n,0,xy),(n,n,yy)):
                b[i+r][i+s]+=e
                b[j+r][j+s]+=e
                b[i+r][j+s]-=e
                b[j+r][i+s]-=e
    return b

def stable(key,p,index,fresh=False):
    n,t=key
    e,g2,a=assemble(p)
    assert g2*10**30<EG**2
    if fresh:
        assert check_factor(a,*propose_factor(a),divisor=40)[0]==0
    R,delta=(300,425) if t=='tilt_30' else (120,170)
    assert 2*R*R<delta**2
    test=[]
    for sign in ((-1,1) if index else (-1,)):
        v=envelope(p,a,delta,sign)
        k,gap=check_factor(v,*propose_factor(v),divisor=100,extra=4*n)
        assert k==index
        test.append(gap*10000//M)
    if t=='tilt_30':
        assert index==0 and min(test)>1000
    print(('repeat' if fresh else 'primary'),key,index,min(test),flush=True)
    return F(e,EG)-F(1,10**23),F(e+n*(n-1)//2,EG)+F(1,10**23)

def run():
    with (BASE/'data/index.csv').open() as f:
        idx={(int(r['N']),r['start']):int(r['index']) for r in csv.DictReader(f)}
    first=dict(centres())
    second=read_second()
    added=dict(extras())
    assert first.keys()==idx.keys()
    old=records()
    result=['N,start,delta_lo,delta_hi,second_lo,second_hi,index,orbit']
    certified={}
    for key,p in first.items():
        certified[key]=stable(key,p,idx[key])
    for n,t in second:
        key=n,t
        new=key in added
        p=added.get(key,first[key])
        raw2=align(p,second[key])
        raw1=align(first[key],old[key])
        dlo,dhi=raw2[0]-raw1[1],raw2[1]-raw1[0]
        if new:
            assert dlo>F('.4') or dhi<F('-.4')
            a,b=stable(key,p,0,True)
            assert idx[key]==0
            for key2,(l,h) in certified.items():
                if key2[0]==n:
                    assert h<a or b<l
            certified[(n,t+'_new')]=a,b
            z=(a-certified[key][1],b-certified[key][0])
            d='different'
        else:
            assert -F(1,10**7)<dlo<=dhi<F(1,10**7)
            a,b=certified[key]
            z=(F(0),F(0))
            d='same'
        assert raw2[1]-a<F(1,10**7) and b-raw2[0]<F(1,10**7)
        if new:
            assert abs(z[0])>F('0.4') and abs(z[1])>F('0.4')
            assert a>min(l for (size,name),(l,h) in certified.items() if size==n and name in TAGS)
        row=[n,t,*bounds(*z,12),*bounds(a,b,20),idx[key],d]
        result.append(','.join(map(str,row)))
    assert len(certified)==223
    assert F('0.0099')*F('0.000119')**2/2>F('7e-11')
    assert F('0.099')*F('0.000299')**2/2>F('4.4e-9')
    return '\n'.join(result)+'\n'

if __name__=='__main__':
    with threadpool_limits(1):
        out=run()
    path=BASE/'data/second-orbits.csv'
    if sys.argv[1:]==['--write-new']:
        with path.open('x') as f:
            f.write(out)
    else:
        assert len(sys.argv)==1 and out==path.read_text()
    print('PASS Hessian enclosures and paired classifications')
