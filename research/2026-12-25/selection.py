"""Exact checks for the grid-selection proof. Python 3.9+, run with assertions.
The sparse triangle multipliers are verified directly. No optimizer is needed.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
import json
from pathlib import Path
from verify import parameters, S, tail

SMALL, A0, A1 = F('2.8'), F('28.38'), F('28.646')
DIR = [(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
ZERO = (0,0)


def norm(p):
    i,j = p
    return i*i+i*j+j*j


def add(p,q):
    return (p[0]+q[0],p[1]+q[1])


def sub(p,q):
    return (p[0]-q[0],p[1]-q[1])


def twice(p):
    return add(p,p)


def color(p,k):
    i,j = p
    return (i-j)%3 if k==3 else (i%2,j%2)


def orbit(p):
    i,j = p
    return tuple(sorted([abs(i),abs(j),abs(i+j)])[:2])


def weight(a,m):
    r = F(a,m**3) if m else F(0)
    return r*(2-r)


def triangle_dual():
    # The two digits of each key element are the coordinates of an orbit
    # representative. Repetition in a row means repetition after averaging.
    points = {p for p in product(range(-18,19),repeat=2) if 3<=norm(p)<81}
    count = Counter(orbit(p) for p in points)
    assert len(count)==30 and max(j for i,j in count)<10
    rows = set()
    for p in points:
        for j,v in enumerate(DIR):
            tri = (p,add(p,v),add(p,DIR[(j+1)%6]))
            assert all(norm(sub(x,y))==1 for x,y in combinations(tri,2))
            rows.add(tuple(sorted(orbit(x) for x in tri if x in points)))
    assert len(rows)==57
    cert = json.loads(Path(__file__).with_name("triangles.json").read_text("ascii"))
    limits = {}
    for a in (31,40,56):
        loads = Counter()
        total = 0
        for key,amt in cert[str(a)].items():
            row = tuple(sorted(tuple(map(int,t)) for t in key.split()))
            assert row in rows and isinstance(amt,int) and amt>0
            total += amt
            for u in row:
                loads[u] += amt
        for u,m in count.items():
            assert F(loads[u],10**9) >= m*weight(a,norm(u))/a
        limits[a] = F(total,10**9)+tail(6,9)*2
    for l,r in [(31,40),(40,56)]:
        b = (limits[r]-limits[l])/(r-l)
        a = limits[l]-l*b
        candidates = [l,r]
        if b and l < -a/(2*b) < r:
            candidates.append(-a/(2*b))
        bound = max(x*(a+b*x) for x in candidates)
        assert bound < (F('6.73569') if l==31 else F('6.69560'))
        print('Triangle dual', l,r,'star upper (rounded for display)',float(bound))


def shifts(k):
    # A uniformly random anchor class followed by a uniform rotation.
    zero = color(ZERO,k)
    reps = {color(p,k):p for p in (ZERO,DIR[0],DIR[1],add(DIR[0],DIR[1]))}
    # Explicitly anchor a triangle or a 60 degree rhombus at each class.
    tables = []
    for anchor in reps.values():
        for i,u in enumerate(DIR):
            v = DIR[(i+1)%6]
            positions = [ZERO,u,v]+([add(u,v)] if k==4 else [])
            tables.append({color(add(anchor,x),k):x for x in positions})
    assert len(tables)==6*k and all(len(t)==k for t in tables)
    for a,b in combinations(reps,2):
        counts = Counter(sub(t[a],t[b]) for t in tables)
        assert len(counts)==(3 if k==3 else 4)
        for p,m in counts.items():
            assert color(add(sub(reps[b],reps[a]),p),k)==zero
            assert (k==3 and norm(p)==1 and m==6) or (
                k==4 and (norm(p),m) in [(1,10),(3,2)])
    return {b:Counter(sub(t[zero],t[b]) for t in tables) for b in reps if b!=zero}


def checks_shifts():
    # The gain divided by a is affine. The required lower bound divided
    # by a is convex on each interval, including the scaled shell credits.
    for k,interval in [(3,(SMALL,A0,A1)),(4,(56,87))]:
        laws = shifts(k)
        total = 0
        for i in range(1,33):
            for j in range(i+1):
                p = i,j
                m = norm(p)
                if m<=1 or m>=1024 or color(p,k)==color(ZERO,k):
                    continue
                total += 1
                law = laws[color(p,k)]
                ns = Counter()
                for d,mult in law.items():
                    ns[norm(add(p,d))] += mult
                for a in interval:
                    gain = sum(t*weight(a,n) for n,t in ns.items())/(6*k)-weight(a,m)
                    if k==4 and m==3:
                        assert ns[0]*12==6*k
                        assert gain > F('0.97')
                        gain -= F(7,8)
                    if k==3 and a<=A0:
                        assert gain > F(1,10000*m**4)
                    if k==3 and a>=A0:
                        cost = {4:-F(1,200),7:F(3,25),13:F(1,100),16:F(19,1200)}.get(m,0)
                        gain -= cost*a/A1
                    assert gain > F(1,10000*m**4), (k,p,a,gain)
        print('Index',k,'representatives with 1 < n < 1024:',total)
    # The analytic continuation of this estimate beyond the cutoff uses |t|<=1/8.
    assert F(7,2*32)+F(3,32**2) < F(1,8)
    assert 2-4*F(1,8)-9*F(1,8)**2-4*F(1,8)**3 > 0
    assert 87*F(8,7)**6 < 1024**2


def tail_cover(cut,occupied,excluded=()):
    # Greedily remove a clique containing the innermost remaining point.
    allowed = {p for p in product(range(-20,21),repeat=2)
               if cut<=norm(p)<100 and norm(p) not in excluded
               and all(norm(sub(p,q))>1 for q in occupied)}
    total = 58*tail(6,10)
    def weight_bound(p):
        return F(58,norm(p)**3)
    while allowed:
        p = min(allowed,key=lambda x:(norm(x),x))
        other = max(({add(p,v),add(p,DIR[(i+1)%6])} & allowed
                     for i,v in enumerate(DIR)),key=lambda row:sum(map(weight_bound,row)))
        block = {p}|other
        assert all(norm(sub(x,y))==1 for x,y in combinations(block,2))
        assert all(norm(x)>=norm(p) for x in block)
        total += weight_bound(p)
        allowed -= block
    return total


def checks_light():
    assert weight(A0,4)>F('0.690') and weight(A1,4)<F('0.695')
    assert weight(A1,3)>F('0.996') and weight(A1,9)<F('0.078')
    assert weight(A0,9)>F('0.076')
    for d in range(3):
        t = max(tail_cover(9,occ,(13,)) for occ in combinations(list(map(twice,DIR)),d))
        assert t < [F('0.824'),F('0.754'),F('0.684')][d]
        assert d*F('0.695')+t < F('2.10')
    for d in range(4):
        u = max(tail_cover(9,occ) for occ in combinations(list(map(twice,DIR)),d))
        assert u < [F('0.858'),F('0.804'),F('0.750'),F('0.696')][d]
        assert d*F('0.695')+u < F('2.79')
        print('Light site', d,'shell-4 neighbours, remote upper (rounded)',float(u))
    assert 2*F('2.79')-F('0.690') < F('4.90')
    assert 2*(F('0.996')+F('0.076'))>F('2.14') and 5*F('0.996')>F('4.90')


def constants():
    lo,hi,_,_= parameters()
    assert A0<27*F(lo,S)<27*F(hi,S)<A1
    assert F(hi,S)/F('0.48')**6<87
    # Z_6 > 6.36 already from shells of radius less than 5.
    z = sum(F(1,norm(p)**3) for p in product(range(-8,9),repeat=2) if 0<norm(p)<25)
    assert z>F('6.36') and F(lo,S)*z>F('6.74')
    assert F(hi,S)*F('6.38')<7
    assert SMALL*(SMALL-2)-2*SMALL*F('0.38')>F('0.10')
    print('Scale, bulk, collision and peeling constants checked.')


if __name__=='__main__':
    constants()
    triangle_dual()
    checks_shifts()
    checks_light()
    print("Grid selection arithmetic passed.")
