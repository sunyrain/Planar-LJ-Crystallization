"""Independent local consistency checks for the selection argument.
Only test computations. The geometric arguments are in Triangular-Grids.tex.
"""
from collections import Counter
from itertools import combinations, product
from selection import DIR, ZERO, twice, add, sub, norm, weight, F, color, A1


def discharging():
    # Enumerate patches within two steps of a four-neighbour central vertex.
    # Treat a ring neighbour with >=2 opposite pairs as fully prepaid.
    # All remaining degree <=3 neighbours are treated as light, unless prepaid.
    # The only case needing the outer ring has all four neighbours unpaid.
    outer = sorted({add(u,v) for u in DIR for v in DIR}-{ZERO,*DIR})
    assert len(outer)==12
    total = tight = 0
    for near in combinations(DIR,4):
        if sum(sub(ZERO,u) in near for u in near)!=2:
            continue
        base = {ZERO,*near}
        for mask in range(1<<len(outer)):
            pts = base | {p for j,p in enumerate(outer) if (mask>>j)&1}
            light = set()
            cost = 0  # in sixths
            for v in near:
                adj = [add(v,u) in pts for u in DIR]
                degree = sum(adj)
                pairs = sum(adj[k] and adj[k+3] for k in range(3))
                if pairs>=2:
                    continue
                if degree==4:
                    cost += 3
                else:
                    assert degree<=3
                    light.add(v)
                    # A light site with degree <=2 has a shell-13 credit after peeling.
                    cost += 4 if pairs or degree<=2 else 6
            if any(norm(sub(u,v))==1 for u,v in combinations(light,2)):
                continue
            total += 1
            tight += cost==19
            assert cost<=19
    assert total and tight
    print("Local valence masks retained",total,"at 19/6",tight)
    shell3 = {p for p in product(range(-3,4),repeat=2) if norm(p)==3}
    shell4 = set(map(twice,DIR))
    paths = Counter(add(x,y) for x in shell3 for y in shell4 if norm(add(x,y))>1)
    assert {norm(p) for p in paths}=={7,13}
    assert max(paths[p] for p in paths if norm(p)==13)==1
    print("Short extension multiplicities checked.")


def independent_sets(sites):
    def aux(points):
        if not points:
            yield ()
            return
        p = points[-1]
        yield from aux(points[:-1])
        for rest in aux([q for q in points[:-1] if norm(sub(p,q))>1]):
            yield rest+(p,)
    return aux(sites)


def projection_test():
    # Generate the tables directly from translated cells. Average the energy
    # after duplicate removal, with integer scaling to keep the test short.
    sites = list(product(range(4),repeat=2))
    samples = list(independent_sets(sites))
    assert len(samples)==524
    for k,a in [(3,A1),(4,F(56)),(4,F(87))]:
        anchors = list({color(p,k):p for p in sites}.values())
        maps = []
        for z in anchors:
            for i,d in enumerate(DIR):
                e = DIR[(i+1)%6]
                offsets = [ZERO,d,e]+([add(d,e)] if k==4 else [])
                tab = {color(add(z,p),k):p for p in offsets}
                maps.append({x:sub(x,tab[color(x,k)]) for x in sites})
        w = {n:weight(a,n) for n in range(1,130)}
        tight = 0
        for pts in samples:
            ns = Counter(norm(sub(x,y)) for x,y in combinations(pts,2))
            out = Counter()
            dup = 0
            for table in maps:
                image = {table[x] for x in pts}
                assert len({color(p,k) for p in image})<=1
                dup += len(pts)-len(image)
                out.update(norm(sub(x,y)) for x,y in combinations(image,2))
            assert dup*12 == (ns[3]*len(maps) if k==4 else 0)
            gain = sum(w[m]*v for m,v in out.items())/len(maps)-sum(w[m]*v for m,v in ns.items())
            bound = (F(-1,200)*ns[4]+F(3,25)*ns[7]+F(1,100)*ns[13]+F(19,1200)*ns[16]
                     if k==3 else 0)
            if gain==bound:
                tight += 1
                assert len({color(p,k) for p in pts})<=1
            assert gain>=bound
        print("Projection",k,a,"samples",len(samples),"one-class equalities",tight)


if __name__=="__main__":
    discharging()
    projection_test()
    print("Local checks passed.")
