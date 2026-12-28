"""Cross-check One-Layer Returns by independent angular sums and periodic lifts."""
from collections import Counter
from itertools import accumulate, product
from math import atan2, cos, pi, sqrt
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("This check uses assertions")
source = run_path(str(Path(__file__).with_name('verify_columns.py')))
path, T = source['path'], source['T']


def angles(a, k, w, v):
    t = w-v-k
    rr = [1]*w + [0]*(a-t) + [-1]*t + [-2]*v
    i = [0] + [j for j in range(1,len(rr)) if rr[j-1]!=rr[j]]
    clock = [j+rr[0]-d for j,d in enumerate(rr)]
    refs = {clock[j] for j in i} | {clock[-1],clock[-1]/2}
    alpha = atan2(k*sqrt(3),2*a+k)
    delta = [abs(d*pi/3-alpha) for d in rr]
    assert max(delta) < pi+1e-12
    def proj(s):
        total = 0
        for x,b in zip(delta,clock):
            c = cos(min(pi,x+.047+.0505*abs(b-s)))
            total += c-.02*abs(c)
        return total
    best = max(map(proj,refs))
    if len(rr)==2:
        best = max(best,1.954 if rr[0]==rr[1] else 1.59)
    if rr==[1,0,-1,-2]:
        best = max(best,1.226)
    exact = path(a,k,w,v)/T
    # Independent floating consistency test, not used for outward rounding.
    assert exact<=best+1e-11 and best-exact<1e-6, (a,k,w,v,exact,best)


def angular_tests():
    count = 0
    for a in range(43):
        for k in range(-42,43):
            if not 1<a*a+a*k+k*k<=3600:
                continue
            if a==0:
                pairs = [(k,0)] if k>=2 else []
            elif k<=-a:
                pairs = [(0,0),(0,1)] if k==-a else [(0,-a-k)]
            else:
                pairs = [(k+v+t,v) for v in (0,1) for t in range(v,a) if k+v+t>=0]
            for w,v in pairs:
                angles(a,k,w,v)
                count += 1
    print('direct floating checks of integer projections',count)


E = [(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]


def walk(b,h,a,k,w,t,v):
    q = h+k
    assert w-t-v==k
    # Direction changes use the two exceptional fans only on the outer legs.
    left = b[-1]>h+1
    right = b[a+1]>q
    steps = [1]*w + [0]*(a-t) + [-1]*t + [-2]*v
    i, n = 0, h
    for j, d in enumerate(steps):
        if j:
            last = steps[j-1]
            assert 0<=last-d<=1
            outside = (last==1 and left) or (d==-2 and right)
            ray = range(d-1,last-3,-1) if outside else range(d+1,last+3)
            for r in ray:
                x, y = E[r%6]
                assert n+y>=b[i+x], (b,h,a,k,w,t,v,i,n,r)
        di,dn = E[d%6]
        i, n = i+di, n+dn
        assert n>=b[i]
    assert (i,n)==(a,q)
    if steps==[1,0,-1,-2]:
        assert not left and not right


def interval(b,a,stats):
    B = max(b[j] for j in range(a+1))
    C = max(b[j]+j for j in range(a+1))-a
    H = C-b[a]
    U, Z = B-b[0], B-b[a]
    assert H in (0,1) and 2*H<=Z<=a+H
    assert sum(max(0,b[j]-b[j-1]) for j in range(1,1+a-Z+H))>=U
    for k in range(-a-2,4):
        if a*a+a*k+k*k<=1:
            continue
        if k>=0:
            box = {(j,l) for j in range(a+1) for l in range(max(k,1)+1)}
        elif k<=-a-1:
            box = {(a-l,j+k+l) for j in range(-a-k+1) for l in range(a+1)}
        else:
            box = {(a-j-l,k+l) for j in range(max(1,a+k)+1) for l in range(1-k)}
        occupied, gap = max(b[0],b[a]-k), max(b[i]-l for i,l in box)
        assert gap>=occupied
        surplus = gap-occupied
        if k>-a:
            formula = B if k>=0 else max(b[i]+min(i,-k) for i in range(a+1))
            assert gap==formula
        if k<-a:
            assert gap==C-k
            stats[a,k,'missing'] += surplus
        if k==-a:
            stats[a,k,'axis'] += surplus
        for h in range(occupied,gap):
            if k>-a:
                w = max(B-h,k,0)
                v = max(0,C-h-k)
                t = w-v-k
                assert 0<=t<a and v<=t
            elif k==-a:
                v = max(0,C-h-k)
                w,t = 0,a-v
                stats[a,k,'detour'] += v
            else:
                w,t,v = 0,a,-a-k
            walk(b,h,a,k,w,t,v)
            stats['pairs'] += 1

def repeats():
    types = Counter()
    tested = 0
    for n in range(1,6):
        for ds in product(range(-2,3), repeat=n):
            K = sum(ds)
            if K%2 or n+K<=0 or any(d==-2 and ds[(i+1)%n]>0 for i,d in enumerate(ds)):
                continue
            points = [0]+list(accumulate(ds))
            height = {i:points[i%n]+K*(i//n) for i in range(-n-1,n+8)}
            if any(max(height[j]+j for j in range(i-n,i+1))>height[i]+i+1
                   for i in range(n)):
                continue
            y = sum(max(-d,0) for d in ds)
            S = ds.count(-2)
            stats = Counter()
            for offset in range(n):
                b = {i:height[i+offset] for i in range(-1,8)}
                for a in range(1,7):
                    interval(b,a,stats)
            for a in range(1,7):
                assert stats[a,-a,'axis']<=y+a*S
                assert stats[a,-a,'detour']<=a*S
                for j in (1,2):
                    assert stats[a,-a-j,'missing']<=a*S
            types['negative' if K<0 else 'positive' if K>0 else 'horizontal'] += 1
            tested += stats['pairs']
    print('short lifts',sum(types.values()),dict(sorted(types.items())))
    print('individual blocked chords in short lifts',tested)


def crosscheck():
    count = 0
    for a in range(1,70):
        inv = source['inventory'](a)
        for (u,z,h),s in inv.items():
            if a>5 and (29*u+31*z+13*h+17*a)%83:
                continue
            assert source['direct'](a,u,z,h)==s, (a,u,z,h,s)
            count += 1
    print('direct record sums',count)


if __name__=='__main__':
    repeats()
    crosscheck()
    angular_tests()
    print('all cross-checks passed')
