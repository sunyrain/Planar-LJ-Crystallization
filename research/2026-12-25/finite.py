"""Direct finite test of (17) using explicit one-translate competitors.
No averaging, deletion, LP weights, local budgets or asymptotic estimates.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import lcm


def d2(x,y):
    i,j = x[0]-y[0],x[1]-y[1]
    return (i+j)**2-i*j


def samples(pts):
    if not pts:
        yield ()
        return
    p = pts[0]
    yield from samples(pts[1:])
    for rest in samples([q for q in pts[1:] if d2(p,q)!=1]):
        yield (p,)+rest


def run():
    T = [(0,0),(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1),(1,1),(2,-1)]
    domain = list(product(range(5),repeat=2))
    # An Eisenstein norm is divisible by 3 or by 4 exactly on the
    # corresponding selected sublattice.
    for k,lo,hi in [(3,F("2.8"),F("28.646")),(4,F(56),F(87))]:
        norms = {d2(x,y) for x,y in combinations(domain,2)}
        norms |= {k*d2(x,y) for x,y in combinations(T,2)}
        for a in (lo,hi):
            gain = {n:1-(a/n**3-1)**2 for n in norms}
            extra = {n:F(int(n%k!=0),10000*n**4) for n in norms}
            scale = lcm(*(x.denominator for x in list(gain.values())+list(extra.values())))
            raw = {n:int(x*scale) for n,x in gain.items()}
            costs = {n:raw[n]+int(scale*extra[n]) for n in norms}
            trial = [sum(raw[k*d2(x,y)] for x,y in combinations(T[:t],2)) for t in range(10)]
            count = mixed = 0
            for S in samples(domain):
                ds = [d2(x,y) for x,y in combinations(S,2)]
                count += 1
                if any(n%k for n in ds):
                    mixed += 1
                    assert sum(costs[n] for n in ds) <= trial[len(S)], (k,a,S)
            assert count==13322
            print("Index",k,"a",a,"checked",mixed,"mixed sets of",count)
    print("Direct five-by-five tests passed.")


if __name__=='__main__':
    run()
