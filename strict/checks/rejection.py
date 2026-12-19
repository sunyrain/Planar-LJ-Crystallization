"""Negative controls on independent finite checks. Works in memory, bypassing file hashes."""
from copy import deepcopy
from fractions import Fraction as F
import json
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit('Enable assertions.')
ROOT=Path(__file__).resolve().parents[1]

def reject(f,*args):
    try:
        f(*args)
    except (AssertionError, ValueError):
        return 1
    raise AssertionError('Corruption accepted by '+f.__name__)

def finite():
    import numpy as np
    from stationary import centres,assemble,propose_factor,check_factor,Q,EG,M
    from descent import align
    from orbits import match
    (n,t),p=next(centres())
    assert n==19 and t=='hex'
    q=[F(v,Q) for v in p]
    e,g2,a=assemble(p)
    b,s=propose_factor(a)
    assert check_factor(a,b,s)[0]==0
    assert match(p,p) and g2*10**30<EG**2
    align(p,q)
    k=0
    bad=b.copy()
    bad[0,0]=2**32
    k+=reject(check_factor,a,bad,s)
    bad=b.copy()
    bad[:,0]=0
    k+=reject(check_factor,a,bad,s)
    altered=s.copy()
    altered[0]=-1
    k+=reject(check_factor,a,b,altered)
    altered=s.copy()
    altered[0]=0
    k+=reject(check_factor,a,b,altered)
    bad=deepcopy(a)
    bad[2][2]+=100*M
    k+=reject(check_factor,bad,b,s)
    k+=reject(check_factor,a,b.astype(float),s)
    k+=reject(check_factor,a,b,s.astype(np.int32))
    dupe=p[:]
    dupe[0],dupe[n]=p[1],p[n+1]
    k+=reject(assemble,dupe)
    tilt=p[:]
    tilt[1]+=Q//1000
    assert assemble(tilt)[1]*10**30>=EG**2
    k+=1
    k+=reject(align,tilt,q)
    twice=[2*v for v in p]
    k+=reject(match,p,twice)
    print('PASS',k,'negative controls for gradients, a collision, inertia and matching')

def theory():
    import riesz_audit as a
    for bits in (224,320):
        raw=json.loads((ROOT/f'data/riesz{bits}.json').read_bytes())
        a.check_finite(raw)
        assert a.replay(raw)==201
        k=0
        def alter(path,value):
            d=deepcopy(raw)
            sub=d
            for name in path[:-1]:
                sub=sub[name]
            sub[path[-1]]=value
            return d
        for path,val in [
            (['lattice','Z12'],'7'),(['free'],'0.25'),(['gamma'],'0.0021'),
            (['finite','coefficients',0,2],'0'),(['finite','coefficients',1],['0']*22),
            (['operators','contraction'],'0'),(['operators','target'],'0.0001'),
            (['finite','plus'],'1')]:
            k+=reject(a.check_finite,alter(path,val))
        for path,val in [
            (['fourier_origin'],'0.39'),(['near_sine'],'2'),(['full_sine'],'0.04'),
            (['tails',0,'from_s'],'14.51'),(['tails',1,'half',0],'0'),
            (['profiles',0,'side'],0),(['profiles',1,'order'],0),
            (['profiles',0,'left'],'0'),(['profiles',-1,'right'],'14.4'),
            (['profiles',0,'cover',0,'a'],'1/999'),
            (['profiles',0,'cover',0,'lower'],'0'),(['profiles',-1,'lowest'],'-1'),
            (['profiles',-1,'leaves'],0),(['profiles',4,'cover'],[]),
            (['profiles'],raw['profiles'][:-1])]:
            k+=reject(a.replay,alter(path,val))
        print('PASS',k,'repulsion certificate negative controls at',bits,'bits')

if __name__=='__main__':
    if sys.argv[1:]==['--finite']:
        finite()
    elif sys.argv[1:]==['--theory']:
        theory()
    else:
        raise SystemExit('Select --finite or --theory.')
