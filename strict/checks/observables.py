"""Enclose energies, sixfold fields and angles using integer bounds.
All decimal coordinates in the records are interpreted as rationals.
"""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from math import atan2, degrees, factorial, isqrt, lcm
from pathlib import Path
import csv
import sys

from exact import A0,A1,ceil,decimal,bounds,floor,machin,check_scales,square_256
from stationary import BASE,EG,Q,SIZES,TAGS,RINGS,centres,records

P = 10**19
OLDLO = F('0.99019363629989')
OLDHI = F('0.99019363629991')
EPS = F(3,10**14)  # radius of the exact stationary point from the rational centre
CUTS = (114,120,130)
ANGLE_UNIT = 10**6

def sqrt_range(n):
    t = isqrt(n*P*P)
    return F(t,P),F(t+1,P)

def subtract(x,y):
    return x[0]-y[1],x[1]-y[0]

def divide_pair(x,y):
    assert 0<y[0]<=y[1]
    vals = [u/v for u in x for v in y]
    return min(vals),max(vals)

def least(boxes):
    return tuple(map(min,zip(*boxes)))

def points_between(lo,hi,q):
    # All pair distances, including perturbations of size <= 2 eps.
    return floor((lo*q)**2),ceil((hi*q)**2)

def raw_data():
    fields,stats = defaultdict(list),{}
    for name in ('positions','clusters'):
        with (BASE.parent/f'experiments/{name}.csv').open() as f:
            for r in csv.DictReader(f):
                key = int(r['N']),r['start']
                if name=='positions':
                    fields[key].append((F(r['psi_real']),F(r['psi_imag'])))
                else:
                    assert key not in stats
                    stats[key] = r
    assert set(fields)==set(stats)=={(n,t) for n in SIZES for t in TAGS}
    return fields,stats

def measure(p,q,eps,cuts,gradient):
    """Integer sums of rounded-down bond contributions. Each vector component
    of a field has rounding error < 2/P before spatial perturbations.
    """
    n = len(p)//2
    acc = {c:[[0,0,0] for _ in range(n)] for c in cuts}
    bands = {c:points_between(A0*c/100-2*eps,OLDHI*c/100+2*eps,q) for c in cuts}
    maxd = bands[max(cuts)][1]
    g,e = [0]*(2*n),0
    U = q**6
    gf = 12*q*U*EG
    for i in range(n):
        for j in range(i):
            x,y = p[i]-p[j],p[i+n]-p[j+n]
            d = x*x+y*y
            assert 10000*d>91**2*q*q
            d3 = d*d*d
            d6 = d3*d3
            e += EG*U*(U-2*d3)//d6
            if gradient:
                f = gf*(d3-U)
                h = d6*d
                u,v = (f*x)//h,(f*y)//h
                g[i] += u
                g[i+n] += v
                g[j] -= u
                g[j+n] -= v
            if d<=maxd:
                a,b = x*(x*x-3*y*y),y*(3*x*x-y*y)
                re,im = (P*(a*a-b*b))//d3,(2*P*a*b)//d3
                for c,(lo,hi) in bands.items():
                    assert d<=lo or d>=hi,(n,i,j,c)
                    if d<=lo:
                        for k in (i,j):
                            u,v,m = acc[c][k]
                            acc[c][k] = [u+re,v+im,m+1]
    es = (F(e,EG),F(e+n*(n-1)//2,EG))
    if eps:
        es = (es[0]-F(1,10**23),es[1]+F(1,10**23))
    fields = {c:[(x//(k or 1),y//(k or 1)) for x,y,k in rows] for c,rows in acc.items()}
    return es,F(max(map(abs,g)),EG),fields

def means(psi,eps):
    n = len(psi)
    u,v = map(sum,zip(*psi))
    z = isqrt(u*u+v*v)
    w = sum(isqrt(x*x+y*y) for x,y in psi)
    err = F(4,P)+14*eps
    return [(max(0,F(k,n*P)-err),min(1,F(k,n*P)+err)) for k in (z,w)]

@lru_cache(None)
def trig(k):
    # cos and sin enclosures via Taylor of order 40; argument in [0,pi].
    a,b = machin()
    x = k*a/(30*ANGLE_UNIT)
    assert 0<x<b<4
    err = b-a+F(4**41,factorial(41))
    assert err<F(1,10**22)
    def val(r):
        return sum((-1)**(i//2)*x**i/factorial(i) for i in range(r,41,2))
    return val(0),val(1),err

def angle(pts,q,psi,eps):
    n = len(psi)
    sx = sum(pts[:n])
    sides = {-1:[],1:[]}
    for x,z in zip(pts[:n],psi):
        a = F(n*x-sx,n*q)
        assert abs(a)<A0-2*eps or abs(a)>OLDHI+2*eps
        if abs(a)>OLDHI:
            sides[1 if a>0 else -1].append(z)
    def agg(side):
        x,y = map(sum,zip(*side))
        assert x*x+y*y>(P*len(side))**2//4
        return x,y
    a,b = agg(sides[-1])
    c,d = agg(sides[1])
    x,y = a*c+b*d,abs(a*d-b*c)
    assert x or y
    # Only a proposal. Determinants below certify the complete angular box.
    k = round(ANGLE_UNIT*degrees(atan2(y,x))/6)
    lower,upper = max(k-2,0),min(k+2,30*ANGLE_UNIT)
    assert 0<=lower<upper<=30*ANGLE_UNIT
    for j,sign in ((lower,-1),(upper,1)):
        if j==0 or j==30*ANGLE_UNIT:
            continue
        co,si,err = trig(j)
        # Boundary separated even after allowing 14 eps+3/P in each mean.
        slack = err*(abs(x)+y)+n*n*P*P*(14*eps+F(3,P))*4
        assert sign*(x*si-y*co)>slack
    return lower,upper,len(sides[-1]),len(sides[1])

def check_raw():
    old,stats = raw_data()
    raw = records()
    en = {}
    worst = 0
    for key,p in raw.items():
        n,tag = key
        q = lcm(*(x.denominator for x in p))
        coords = [floor(x*q) for x in p]
        assert all(x*q==y for x,y in zip(p,coords))
        e,g,psi = measure(coords,q,0,CUTS,True)
        en[key] = e
        assert g-F(n,EG)>F(1,10**9)
        if tag=='ring':
            continue
        row = stats[key]
        assert len(old[key])==n
        assert all(abs(F(row['energy'])-v)<F(2,10**10) for v in e)
        assert abs(F(row['max_force'])-g)+F(n,EG)<F(1,10**10)
        for z,v in zip(old[key],psi[120]):
            err = sum((a-F(b,P))**2 for a,b in zip(z,v))
            worst = max(worst,err)
            assert err<F(25,10**30),(key,z,v)
        for c,s in zip(CUTS,('global6_short','global6','global6_long')):
            glob,local = means(psi[c],0)
            assert all(abs(F(row[s])-x)<F(1,10**13) for x in glob)
            if c==120:
                assert all(abs(F(row['local6'])-x)<F(1,10**13) for x in local)
        if tag=='tilt_30' or (n,tag)==(37,'offset_30'):
            lo,hi,_,_ = angle(coords,q,psi[120],0)
            angle_claim(n,tag,lo,hi)
    print("max squared field error (upper bound)",ceil(worst*10**32),"x 10^-32")
    return en

def angle_claim(n,t,lo,hi):
    if t=='offset_30':
        assert n==37 and 28680000<lo<hi<28700000
    elif n<50:
        assert 0<=lo<hi<100000
    else:
        assert 26579000<lo<hi<=30000000

def critical():
    out = ['N,start,E_lo,E_hi,global6_lo,global6_hi,local6_lo,local6_hi,angle_lo,angle_hi,n_left,n_right']
    en = {}
    for key,p in centres():
        n,t = key
        e,_,psi = measure(p,Q,EPS,(120,),False)
        en[key] = e
        glob,local = means(psi[120],EPS)
        row = [n,t,*bounds(*e,20),*bounds(*glob,10),*bounds(*local,10)]
        if t=='tilt_30' or (n,t)==(37,'offset_30'):
            lo,hi,nl,nr = angle(p,Q,psi[120],EPS)
            angle_claim(n,t,lo,hi)
            row += [decimal(lo,6),decimal(hi,6),nl,nr]
            if n==397:
                assert F('0.9741')<local[0]<=local[1]<F('0.9742')
                assert F('0.0013')<glob[0]<=glob[1]<F('0.0014')
        else:
            row += ['']*4
        out.append(','.join(map(str,row)))
    return en,'\n'.join(out)+'\n'

def compare(en):
    out = ['N,tilt_minus_aligned_per_sqrtN_lo,hi,tilt_minus_archive_per_sqrtN_lo,hi,archive_minus_ring_lo,hi']
    for n in SIZES:
        tilt = en[n,'tilt_30']
        original = least([en[n,t] for t in TAGS])
        aligned = least([en[n,t] for t in ('aligned_0','aligned_30')])
        a = divide_pair(subtract(tilt,aligned),sqrt_range(n))
        b = divide_pair(subtract(tilt,original),sqrt_range(n))
        assert b[0]>0 and (a[1]<0 if n==19 else a[0]>0)
        if n>=50:
            assert a[0]>F('0.3268')
        if n==397:
            assert F('1.2329')<a[0]<=a[1]<F('1.2330')
            assert F('1.3015')<b[0]<=b[1]<F('1.3016')
        row = [n,*bounds(*a,8),*bounds(*b,8)]
        if n in RINGS:
            g = subtract(original,en[n,'ring'])
            assert g[0]>F('1.61')
            row += bounds(*g,8)
        else:
            row += ['','']
        out.append(','.join(map(str,row)))
    return '\n'.join(out)+'\n'

def produce():
    check_scales()
    square_256()
    cr,obs = critical()
    print('checked critical enclosures',flush=True)
    raw = check_raw()
    print('checked decimal-coordinate enclosures',flush=True)
    for key in raw:
        assert all(abs(x)<F(1,10**7) for x in subtract(raw[key],cr[key]))
    return {'critical.csv':obs,'comparison.csv':compare(cr),'decimal-comparison.csv':compare(raw)}

if __name__=='__main__':
    for name,txt in produce().items():
        path = BASE/'data'/name
        if sys.argv[1:]==['--write-new']:
            with path.open('x') as f:
                f.write(txt)
        else:
            assert len(sys.argv)==1 and txt==path.read_text(),name
        print('PASS',name)
