"""Audit the small-cluster count restoration by direct lattice enumeration."""
from collections import Counter
from itertools import combinations,product
from selection import DIR, ZERO, norm, add, sub, F, weight, A0, A1


def translated(pts):
    origin = min(pts)
    return tuple(sorted(sub(p,origin) for p in pts))


def outside(pts):
    return {add(p,u) for p in pts for u in DIR}.difference(pts)


def hull(pts):
    a,b = zip(*pts)
    c = [x+y for x,y in pts]
    return {(i,j) for i in range(min(a),max(a)+1) for j in range(min(b),max(b)+1)
            if min(c)<=i+j<=max(c)}


def small():
    # All connected sets up to translation only. Rotations remain distinct.
    animals = {(ZERO,)}
    total = 0
    closed = 0
    for s in range(1,9):
        next_size = set()
        for T in animals:
            ring = outside(T)
            if s<8:
                for p in ring:
                    next_size.add(translated(T+(p,)))
            total += 1
            deg = Counter(add(x,u) for x in T for u in DIR)
            if max(deg[p] for p in ring)>=3:
                continue
            closed += 1
            assert set(T)==hull(T)
            if s<2:
                continue
            candidates = [p for p in ring if deg[p]>=2]
            assert candidates
            extra = {p:sum(norm(sub(p,x))==3 for x in T) for p in candidates}
            if s>=8:
                assert max(extra.values())>=2
            if s>=6:
                farther = {p:sum(norm(sub(p,x))==4 for x in T) for p in candidates}
                gain = []
                for p,q in combinations(candidates,2):
                    d = norm(sub(p,q))
                    gain.append((4+(d==1))*F('0.996')+(extra[p]+extra[q]+(d==3))*F('0.076')
                                +(farther[p]+farther[q]+(d==4))*F('0.032'))
                assert max(gain)>=(F('4.340') if s==7 else F('4.98'))
        print("Connected size",s,"up to translation",len(animals))
        animals = next_size
    print("Checked",total,"connected sets,",closed,"without a three-neighbour vacancy")


def table():
    assert min(weight(a,3) for a in (A0,A1))>F('0.996')
    assert min(weight(a,9) for a in (A0,A1))>F('0.076')
    assert max(weight(a,4) for a in (A0,A1))<F('0.695')
    assert max(weight(a,9) for a in (A0,A1))<F('0.078')
    assert min(weight(a,12) for a in (A0,A1))>F('0.032')
    for d in (1,2):
        for s in range(8):
            if d==1 and not s:
                continue
            pairs = d*s+(d==2)
            expensive = min(2 if d==1 else 5,pairs)
            cost = expensive*F('0.695')+(pairs-expensive)*F('0.078')
            if d==1:
                lower = F('0.996')*(1 if s==1 else 2)
            elif s<2:
                lower = F('0.996')*(1 if not s else 3)
            else:
                lower = F('3.984') if s<=5 else F('4.340')
            assert lower-cost >= d*F('0.01') > d*F('6.38')/10000
    print("Insertion margins verified for every small count.")


if __name__=="__main__":
    small()
    table()
